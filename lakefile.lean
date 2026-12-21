-- SPDX-License-Identifier: MIT
-- Copyright (c) 2026-present K. S. Ernest (iFire) Lee

import Lake
open System Lake DSL

package «contract-spatial-oracle» where

lean_lib Shared where
  roots := #[`Shared]
  globs := #[.one `Shared]

-- ReBAC authorization core. Formulas reference Relativistic; known core->core
-- leak tracked in PredictiveBvh/ports/sibling-repos.txt (TODO invert via a port).
require «lean-rebac-core» from git
  "https://github.com/V-Sekai-archive/entities-lean-rebac.git" @ "main"

-- AmoLean E-graph optimizer + flat ECS-style E-node/E-class storage,
-- provided by the trust-lean package (Lean v4.34.1) via its AmoLean lib.
require «TrustLean» from git
  "https://github.com/V-Sekai-fire/trust-lean.git" @ "main"

-- The predictive spatial-oracle hexagon (ghost expansion + SAH + broadphase).
lean_lib PredictiveBvh where
  roots := #[`PredictiveBvh]
  globs := #[.one `PredictiveBvh]

-- Research-tier optimal-partition proofs (NOT on the CI production gate).
lean_lib Research where
  roots := #[`Research]
  globs := #[.one `Research]

-- AmoLean C code generator: writes predictive_bvh.h, consumed by the
-- multiplayer_fabric C++ module. Lives in the predictive-bvh adapters layer.
@[default_target]
lean_exe «bvh-codegen» where
  root := `PredictiveBvh.adapters.CodeGen
  supportInterpreter := true
