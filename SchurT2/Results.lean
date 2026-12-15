/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.SymbolicWf

/-!
# Public Compared Theorem Exports for `SchurT2`

Exports the compared theorems matching `Challenge.lean` under their canonical names
(`main`, `symbolic_tail`, `restricts`, `smallValue`; together with `cell_D`, `lower_holds`,
and `dir_model` already exported in `SchurT2`).
-/

@[expose] public section

namespace SchurT2

/-- Master chain theorem: `encF ()` and every `encD u` are well-formed, and unsatisfiability
of `encF ()` together with `encD u` for `7 ≤ u < 31` implies `S(3; 4, 7, u) = 20u - 1`
for every `u ≥ 7`. -/
theorem main : ChainStatement (encF ()) encD 31 :=
  main_holds

/-- Symbolic tail theorem: for every `U ≥ 31`, `encF ()` is well-formed and unsatisfiability
of `encF ()` implies `S(3; 4, 7, U) = 20U - 1`. -/
theorem symbolic_tail (U : Nat) (hU : 31 ≤ U) :
    WellFormed (encF ()) ∧ (¬ Satisfiable (encF ()) → SchurValue 4 7 U (20 * U - 1)) :=
  ⟨wf_F, fun hF => schurValue_of_none U (by omega) (none_of_unsat_F U hU hF)⟩

/-- Interval restriction monotonicity: a good colouring of `[1, N']` restricts to `[1, N]`
whenever `N ≤ N'`. -/
theorem restricts : Restricts :=
  restricts_holds

/-- Calibration theorem: `S(3; 3, 3, 2) = 5` (classical 2-colour Schur number `S(2) = 5`). -/
theorem smallValue : SmallValue :=
  smallValue_holds

end SchurT2
