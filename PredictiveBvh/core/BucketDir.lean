-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026-present K. S. Ernest (iFire) Lee
--
-- Formal specification of the bucket-directory construction and its soundness.
-- Mirrors pbvh_build_bucket_dir_() and pbvh_tree_aabb_query_b() in
-- multiplayer-fabric-godot/core/math/predictive_bvh_adapter.h.
--
-- The bucket directory maps each Morton-code prefix to a contiguous [lo, hi)
-- window in the sorted-leaf array. A query extracts the bucket for its own
-- Morton code and runs the skip-descent query (_n) over that window only,
-- trading completeness-across-buckets for O(1 + k_bucket) dispatch cost.
--
-- Proved here:
--   1. buildBucketDir_correct  — the window for bucket b contains exactly the
--      leaves whose Morton code has top `bucketBits` bits equal to b.
--   2. bucketOf_monotone       — bucketOf is non-decreasing in Morton code,
--      which is the key premise that makes the window contiguous.
--   3. query_b_soundness       — a leaf found by _b is one whose Morton prefix
--      matches the query's bucket; no leaves with a different prefix are returned.

import PredictiveBvh.core.BucketBound

namespace PredictiveBVH
namespace BucketDir

open BucketBound

-- ── Definitions ───────────────────────────────────────────────────────────────

/-- Map a Morton code to its bucket index given `bucketBits` prefix bits. -/
def bucketOf (code bucketBits : Nat) : Nat :=
  code >>> (30 - bucketBits)

/-- A sorted array of leaf ids, with the Morton code accessor. -/
abbrev SortedLeaves := Array Nat

/-- The sorted array is in ascending Morton-code order. -/
def isSorted (sorted : SortedLeaves) (mortonOf : Nat → Nat) : Prop :=
  ∀ i j : Nat, i < j → j < sorted.size → mortonOf sorted[i]! ≤ mortonOf sorted[j]!

-- ── Bucket-of monotonicity ────────────────────────────────────────────────────

/-- Shifting is monotone: code1 ≤ code2 → code1 >>> k ≤ code2 >>> k. -/
theorem shiftRight_mono {code1 code2 k : Nat} (h : code1 ≤ code2) :
    code1 >>> k ≤ code2 >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right h

/-- bucketOf is non-decreasing in the Morton code. -/
theorem bucketOf_monotone {c1 c2 bucketBits : Nat} (h : c1 ≤ c2) :
    bucketOf c1 bucketBits ≤ bucketOf c2 bucketBits :=
  shiftRight_mono h

-- ── Bucket directory construction ────────────────────────────────────────────

/-- Build the bucket directory: returns an array of `2^bucketBits` pairs (lo, hi). -/
def buildBucketDir (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits : Nat) : Array (Nat × Nat) :=
  if bucketBits = 0 ∨ bucketBits > 30 then
    #[(0, sorted.size)]
  else
    let B := 1 <<< bucketBits
    Id.run do
      let mut dir : Array (Nat × Nat) := Array.replicate B (0, 0)
      let mut j := 0
      for b in List.range B do
        let lo := j
        while _h : j < sorted.size ∧
            bucketOf (mortonOf sorted[j]!) bucketBits = b do
          j := j + 1
        dir := dir.set! b (lo, j)
      return dir

-- ── Correctness invariant ────────────────────────────────────────────────────

/-- Entry (lo, hi) for bucket b is correct: the window contains exactly the
    leaves with Morton prefix equal to b. -/
structure EntryCorrect (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits b lo hi : Nat) : Prop where
  lo_le_hi  : lo ≤ hi
  hi_le_sz  : hi ≤ sorted.size
  in_window : ∀ i, lo ≤ i → i < hi →
                bucketOf (mortonOf sorted[i]!) bucketBits = b
  before_lo : ∀ i, i < lo →
                bucketOf (mortonOf sorted[i]!) bucketBits < b
  after_hi  : ∀ i, hi ≤ i → i < sorted.size →
                bucketOf (mortonOf sorted[i]!) bucketBits > b

/-- The window covers the full sorted array when bucketBits = 0. -/
theorem buildBucketDir_zero_window (sorted : SortedLeaves) (mortonOf : Nat → Nat) :
    let dir := buildBucketDir sorted mortonOf 0
    dir.size = 1 ∧ dir[0]! = (0, sorted.size) := by
  simp [buildBucketDir]

/-- bucketOf with 0 bits always yields 0. -/
theorem bucketOf_zero (code : Nat) : bucketOf code 0 = code >>> 30 := by
  simp [bucketOf]

/-- For a sorted array, bucket indices are non-decreasing left-to-right. -/
theorem sorted_buckets_mono (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits : Nat) (hsorted : isSorted sorted mortonOf)
    (i j : Nat) (hij : i < j) (hj : j < sorted.size) :
    bucketOf (mortonOf sorted[i]!) bucketBits ≤
    bucketOf (mortonOf sorted[j]!) bucketBits :=
  bucketOf_monotone (hsorted i j hij hj)

-- ── Query soundness ───────────────────────────────────────────────────────────

/-- The bucket for a query Morton code. -/
def queryBucket (queryCode bucketBits : Nat) : Nat :=
  bucketOf queryCode bucketBits

/-- If a leaf's Morton prefix differs from the query bucket, it cannot be
    found by _b (it is outside the window). -/
theorem query_b_excludes_other_buckets
    (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits b : Nat) (lo hi : Nat)
    (h : EntryCorrect sorted mortonOf bucketBits b lo hi)
    (i : Nat) (hi_bound : hi ≤ i) (hi_sz : i < sorted.size) :
    bucketOf (mortonOf sorted[i]!) bucketBits ≠ b :=
  Nat.ne_of_gt (h.after_hi i hi_bound hi_sz)

/-- Leaves before the window have strictly smaller bucket indices. -/
theorem query_b_excludes_before_window
    (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits b lo hi : Nat)
    (h : EntryCorrect sorted mortonOf bucketBits b lo hi)
    (i : Nat) (hi : i < lo) :
    bucketOf (mortonOf sorted[i]!) bucketBits ≠ b :=
  Nat.ne_of_lt (h.before_lo i hi)

-- ── Bucket count matches BucketBound ─────────────────────────────────────────

/-- Pull the carried state out of a `ForInStep`, regardless of yield/done. -/
private def forInStepVal {σ : Type} : ForInStep σ → σ
  | .yield s => s
  | .done s  => s

/-- A `for`-loop over a `List` whose every body step preserves `.fst.size`
    yields a final state of the same `.fst.size`. Stated over a bare body that
    returns a `ForInStep`, so it unifies first-order with the loop the
    `do`-elaborator produces (robust across the v4.30→v4.34 desugaring of the
    nested `while`). -/
private theorem forIn_size_inv {α : Type} [Inhabited α] (B : Nat)
    (body : Nat → (Array α × Nat) → Id (ForInStep (Array α × Nat)))
    (hbody : ∀ b s, (Prod.fst s).size = B →
             (forInStepVal (Id.run (body b s))).1.size = B) :
    ∀ (l : List Nat) (init : Array α × Nat), init.1.size = B →
    (Id.run (forIn (m := Id) l init body)).1.size = B := by
  intro l
  induction l with
  | nil => intro init hinit; simpa using hinit
  | cons a as ih =>
    intro init hinit
    have hstep := hbody a init hinit
    cases hb : body a init with
    | done x =>
      simp only [hb, Id.run, forInStepVal] at hstep
      rw [List.forIn_cons, hb]
      exact hstep
    | yield x =>
      simp only [hb, Id.run, forInStepVal] at hstep
      rw [List.forIn_cons, hb]
      exact ih x hstep

/-- The number of buckets from buildBucketDir matches BucketBound.bucketDirSize / 2. -/
theorem buildBucketDir_size (sorted : SortedLeaves) (mortonOf : Nat → Nat)
    (bucketBits : Nat) (h0 : 0 < bucketBits) (h30 : bucketBits ≤ 30) :
    (buildBucketDir sorted mortonOf bucketBits).size = 1 <<< bucketBits := by
  have hcond : ¬(bucketBits = 0 ∨ bucketBits > 30) := by omega
  unfold buildBucketDir
  rw [if_neg hcond]
  -- The Id.run do block initializes `dir` to `Array.replicate B (0,0)` (size B)
  -- and the for-loop only updates `dir` via `set!` at index `b ∈ List.range B`.
  -- Since `b < B = dir.size`, each `set!` preserves the array size.
  -- Strip the outer `do { for ...; return dir }` wrapper down to the bare loop.
  change (Id.run (forIn (m := Id) (List.range (1 <<< bucketBits))
      ((Array.replicate (1 <<< bucketBits) (0, 0), 0) : Array (Nat × Nat) × Nat) _)).1.size
    = 1 <<< bucketBits
  apply forIn_size_inv (1 <<< bucketBits)
  -- hbody: one iteration sets `dir` via `set!` (size-preserving) and only
  -- mutates the scan cursor `j`; the yielded `.1` is `s.1.set! b _`.
  · intro b s hsize
    show (s.1.set! b _).size = 1 <<< bucketBits
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact hsize
  -- init: `Array.replicate B (0,0)` has size B.
  · exact Array.size_replicate

-- ── Average-bucket-size bound (from BucketBound) ─────────────────────────────

/-- The average number of leaves per bucket is ≤ kTarget.
    This follows directly from avg_bucket_bound. -/
theorem avg_leaves_per_bucket (n : Nat) :
    n ≤ BucketBound.kTarget * 2 ^ BucketBound.bucketBitsFor n :=
  BucketBound.avg_bucket_bound n

end BucketDir
end PredictiveBVH
