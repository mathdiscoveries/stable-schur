/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2

/-!
# Hypothesis-Satisfiability Witnesses and Definition Calibration Suite for `SchurT2`

Provides:
1. One hypothesis-satisfiability witness (`∃ ..., True`) matching the exact unfolded binder
   order of each of the seven binder-bearing compared theorems in `Challenge.lean`
   (`symbolic_tail`, `cell_D`, `lower_holds`, `dir_model`, `restricts`, `control_sat`,
   `block_sat`; `main` and `smallValue` carry zero top-level binders), plus concrete witnesses
   for `lower_holds`, `restricts`, `control_sat`, and `block_sat` that discharge every
   top-level hypothesis and conclude the theorem's claim (`block_sat` on both disjuncts of
   its range guard).
2. Affirmative (`_aff`) and negative (`_neg`) calibration tests covering all 36 parametric
   public definitions exposed in `Challenge.lean`.

Pure core Lean 4, zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace SchurT2Sanity

open SchurT2

/-! ## Helper witness: constant colour 0 is good on `[1, 1]` for `(4, 7, u)` (`u ≥ 2`) -/

private theorem good_one_color0 (u : Nat) : Good (params 4 7 u) 1 (fun _ => 0) := by
  intro i hsol
  obtain ⟨xs, hlen, hmem, h1, h2, h3⟩ := hsol
  by_cases h0 : i.val = 0
  · have hk : params 4 7 u i = 4 := by simp [params, h0]
    rw [hk] at hlen
    have hge : 1 * xs.length ≤ total xs :=
      total_ge 1 xs (fun x hx => (hmem x hx).1)
    omega
  · have hne : (0 : Fin 3) ≠ i := fun e => h0 (congrArg Fin.val e).symm
    exact hne h3

/-! ## 1. Hypothesis-satisfiability witnesses for all 7 binder-bearing compared theorems -/

theorem symbolic_tail_nonvacuous :
    ∃ (U : Nat), ∃ (_ : 31 ≤ U), True :=
  ⟨31, Nat.le_refl 31, trivial⟩

theorem cell_D_nonvacuous :
    ∃ (u : Nat), ∃ (_ : 7 ≤ u), True :=
  ⟨7, Nat.le_refl 7, trivial⟩

theorem lower_holds_nonvacuous :
    ∃ (u : Nat), ∃ (_ : 7 ≤ u), ∃ (_ : Fin 3), True :=
  ⟨7, Nat.le_refl 7, 0, trivial⟩

theorem dir_model_nonvacuous :
    ∃ (N u : Nat), ∃ (_ : 2 ≤ u), ∃ (χ : Nat → Fin 3),
      ∃ (_ : Good (params 4 7 u) N χ), True :=
  ⟨1, 2, Nat.le_refl 2, fun _ => 0, good_one_color0 2, trivial⟩

theorem restricts_nonvacuous :
    ∃ (k : Fin 3 → Nat), ∃ (N N' : Nat), ∃ (χ : Nat → Fin 3),
      ∃ (_ : N ≤ N'), ∃ (_ : Good k N' χ), ∃ (_ : Fin 3), True :=
  ⟨params 4 7 7, 1, 1, fun _ => 0, Nat.le_refl 1, good_one_color0 7, 0, trivial⟩

theorem control_sat_nonvacuous :
    ∃ (B : Nat), ∃ (J : Nat), ∃ (_ : 1 ≤ B), ∃ (_ : 1 ≤ J), True :=
  ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, trivial⟩

/-- `block_sat` hypotheses hold at `(s, t, B, J) = (4, 4, 1, 1)`, where `M = 11`. -/
theorem block_sat_nonvacuous :
    ∃ (s : Nat), ∃ (t : Nat), ∃ (B : Nat), ∃ (J : Nat), ∃ (_ : 4 ≤ s), ∃ (_ : s ≤ t),
      ∃ (_ : 1 ≤ B), ∃ (_ : 1 ≤ J),
      ∃ (_ : (B : Int) ≤ ((s * t - t - 1 : Nat) : Int) - 1 ∨
        (J : Int) * ((B : Int) - ((s * t - t - 1 : Nat) : Int)) ≤
          ((s * t - t - 1 : Nat) : Int) - 2), True :=
  ⟨4, 4, 1, 1, Nat.le_refl 4, Nat.le_refl 4, Nat.le_refl 1, Nat.le_refl 1,
    Or.inl (by decide), trivial⟩

/-- `control_sat` at `(B, J) = (1, 1)`, concluding its satisfiability claim. -/
theorem control_sat_witness :
    ∃ (B J : Nat), ∃ (_ : 1 ≤ B), ∃ (_ : 1 ≤ J), Satisfiable (symClauses 4 7 B J (-2)) :=
  ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, control_sat 1 1 (Nat.le_refl 1) (Nat.le_refl 1)⟩

/-- `block_sat` at `(s, t, B, J) = (4, 4, 1, 1)`, where `M = 11` and the first disjunct
`B ≤ M - 1` holds. -/
theorem block_sat_nonvacuous_small :
    ∃ (s t B J : Nat), ∃ (_ : 4 ≤ s), ∃ (_ : s ≤ t), ∃ (_ : 1 ≤ B), ∃ (_ : 1 ≤ J),
      ∃ (_ : (B : Int) ≤ ((s * t - t - 1 : Nat) : Int) - 1 ∨
        (J : Int) * ((B : Int) - ((s * t - t - 1 : Nat) : Int)) ≤
          ((s * t - t - 1 : Nat) : Int) - 2),
      Satisfiable (symClauses s t B J (-1)) :=
  ⟨4, 4, 1, 1, Nat.le_refl 4, Nat.le_refl 4, Nat.le_refl 1, Nat.le_refl 1, Or.inl (by decide),
    block_sat 4 4 1 1 (Nat.le_refl 4) (Nat.le_refl 4) (Nat.le_refl 1) (Nat.le_refl 1)
      (Or.inl (by decide))⟩

/-- `block_sat` at `(s, t, B, J) = (4, 7, 21, 1)`, where `M = 20`, `B ≥ M` and only the
second disjunct `J(B - M) ≤ M - 2` holds, so the guarded layer at `c = M` is live. -/
theorem block_sat_nonvacuous_live :
    ∃ (s t B J : Nat), ∃ (_ : 4 ≤ s), ∃ (_ : s ≤ t), ∃ (_ : 1 ≤ B), ∃ (_ : 1 ≤ J),
      ∃ (_ : ¬ ((B : Int) ≤ ((s * t - t - 1 : Nat) : Int) - 1)),
      ∃ (_ : (J : Int) * ((B : Int) - ((s * t - t - 1 : Nat) : Int)) ≤
          ((s * t - t - 1 : Nat) : Int) - 2),
      Satisfiable (symClauses s t B J (-1)) :=
  ⟨4, 7, 21, 1, by decide, by decide, by decide, Nat.le_refl 1, by decide, by decide,
    block_sat 4 7 21 1 (by decide) (by decide) (by decide) (Nat.le_refl 1)
      (Or.inr (by decide))⟩

/-- `lower_holds` at `u = 7`, concluding its explicit lower-bound goodness claim. -/
theorem lower_holds_witness :
    ∃ (u : Nat), ∃ (_ : 7 ≤ u), Good (params 4 7 u) (20 * u - 2) (colOf (lowF u)) :=
  ⟨7, Nat.le_refl 7, lower_holds 7 (Nat.le_refl 7)⟩

/-- `restricts` at `(k, N, N', χ) = (params 4 7 7, 1, 1, fun _ => 0)`, concluding its interval
restriction claim. -/
theorem restricts_witness :
    ∃ (k : Fin 3 → Nat), ∃ (N N' : Nat), ∃ (χ : Nat → Fin 3),
      ∃ (_ : N ≤ N'), ∃ (_ : Good k N' χ), Good k N χ :=
  ⟨params 4 7 7, 1, 1, fun _ => 0, Nat.le_refl 1, good_one_color0 7,
    restricts (params 4 7 7) 1 1 (fun _ => 0) (Nat.le_refl 1) (good_one_color0 7)⟩

/-! ## 2. Affirmative and negative calibration tests for all 36 exposed definitions -/

theorem total_aff : total [2, 3, 5] = 10 := rfl
theorem total_neg : total [2, 3] ≠ 6 := by decide

theorem hasSolution_aff : HasSolution (fun _ => 0) 2 0 3 := by
  refine ⟨[1, 1], rfl, ?_, by decide, by decide, rfl⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨by decide, by decide, rfl⟩

theorem hasSolution_neg : ¬ HasSolution (fun _ => 0) 2 1 3 := by
  rintro ⟨_, _, _, _, _, h3⟩
  dsimp only at h3
  exact absurd h3 (by decide)

theorem params_aff : params 4 7 9 0 = 4 ∧ params 4 7 9 1 = 7 ∧ params 4 7 9 2 = 9 := by
  decide

theorem params_neg : params 4 7 9 1 ≠ 4 := by decide

theorem good_aff : Good (params 4 7 7) 1 (fun _ => 0) :=
  good_one_color0 7

theorem good_neg : ¬ Good (params 3 3 2) 2 (fun _ => 0) :=
  fun hg => hg 0 hasSolution_aff

theorem schurValue_aff : SchurValue 3 3 2 5 :=
  smallValue

theorem schurValue_neg : ¬ SchurValue 3 3 2 0 := by
  intro h
  have := h.1
  omega

theorem colOf_aff : colOf (fun n => n) 4 = 1 := by decide
theorem colOf_neg : colOf (fun n => n) 4 ≠ 0 := by decide

theorem lowF_aff : lowF 7 1 = 0 ∧ lowF 7 3 = 1 ∧ lowF 7 20 = 2 := by decide
theorem lowF_neg : lowF 7 3 ≠ 0 := by decide

theorem wellFormed_aff : WellFormed [[1, -2]] := by
  intro c hc l hl
  simp only [List.mem_singleton] at hc
  subst hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> decide

theorem wellFormed_neg : ¬ WellFormed [[0]] :=
  fun h => h [0] (by simp) 0 (by simp) rfl

theorem satisfiable_aff : Satisfiable [[1]] := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact ⟨1, by simp, rfl⟩

theorem satisfiable_neg : ¬ Satisfiable [[1], [-1]] := by
  rintro ⟨a, ha⟩
  obtain ⟨l1, hl1, hv1⟩ := ha [1] (by simp)
  obtain ⟨l2, hl2, hv2⟩ := ha [-1] (by simp)
  simp only [List.mem_singleton] at hl1 hl2
  subst hl1 hl2
  simp at hv1 hv2
  rw [hv1] at hv2
  exact Bool.noConfusion hv2

theorem chainStatement_aff : ChainStatement (encF ()) encD 31 :=
  main

theorem chainStatement_neg : ¬ ChainStatement [[0]] encD 31 :=
  fun h => wellFormed_neg h.1

theorem cellStatement_aff : CellStatement (encD 7) 7 :=
  cell_D 7 (by decide)

theorem cellStatement_neg : ¬ CellStatement [[1]] 6 := by
  intro h
  have := h.1
  omega

theorem irange_aff : irange (-1) 1 = [-1, 0, 1] := rfl
theorem irange_neg : irange 2 1 ≠ [2] := by decide

theorem nrange_aff : nrange 2 4 = [2, 3, 4] := rfl
theorem nrange_neg : nrange 4 2 ≠ [4] := by decide

theorem exLo_aff : exLo 30 0 = 1 ∧ exLo 30 1 = -30 := by decide
theorem exLo_neg : exLo 30 0 ≠ -30 := by decide

theorem exHi_aff : exHi 20 30 (-1) 20 = -1 ∧ exHi 20 30 (-1) 0 = 30 := by decide
theorem exHi_neg : exHi 20 30 (-1) 20 ≠ 30 := by decide

theorem exOff_aff : exOff 30 0 = 0 ∧ exOff 30 1 = 30 := by decide
theorem exOff_neg : exOff 30 1 ≠ 0 := by decide

theorem exIndex_aff : exIndex 30 0 1 = 0 := by decide
theorem exIndex_neg : exIndex 30 0 1 ≠ 1 := by decide

theorem exN_aff : exN 20 30 (-1) = 1219 := by decide
theorem exN_neg : exN 20 30 (-1) ≠ 1220 := by decide

theorem exPairs_aff : (0, 0, 1) ∈ exPairs 1 2 (-1) 0 := by decide
theorem exPairs_neg : (0, 0, 0) ∉ exPairs 1 2 (-1) 0 := by decide

theorem symCol_aff : symCol 0 1 = 1 := by decide
theorem symCol_neg : symCol 0 1 ≠ 0 := by decide

theorem symR1_aff : symR1 10 = 31 := by decide
theorem symR1_neg : symR1 10 ≠ 30 := by decide

theorem symR2_aff : symR2 4 10 = 61 := by decide
theorem symR2_neg : symR2 4 10 ≠ 31 := by decide

theorem symPB_aff : symPB 4 7 10 = 121 := by decide
theorem symPB_neg : symPB 4 7 10 ≠ 61 := by decide

theorem symR_aff : symR 4 10 1 1 0 = 31 := by decide
theorem symR_neg : symR 4 10 1 1 0 ≠ 61 := by decide

theorem symP_aff : symP 4 7 3 10 1 0 0 = 121 := by decide
theorem symP_neg : symP 4 7 3 10 1 0 0 ≠ 120 := by decide

theorem symK1_aff : [1, 2, 3] ∈ symK1 1 := by decide
theorem symK1_neg : [1, 2, 3] ∉ symK1 0 := by decide

theorem symKR_aff : [-1, 4] ∈ symKR 2 1 [] 1 2 := by decide
theorem symKR_neg : symKR 2 1 [] 1 2 ≠ [] := by decide

theorem symKP_aff :
    [-symCol (exIndex 1 0 1) 3, symP 2 2 0 1 1 0 (exIndex 1 1 (-1))] ∈
      symKP 2 2 0 1 1 (-1) 1 1 := by
  unfold symKP
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem symKP_neg : symKP 2 2 0 1 1 (-1) 1 1 ≠ [] := by
  intro h
  have hm := symKP_aff
  rw [h] at hm
  simp at hm

theorem symClauses_aff : [1, 2, 3] ∈ symClauses 2 2 1 0 (-1) := by decide
theorem symClauses_neg : symClauses 2 2 1 0 (-1) ≠ [] := by decide

theorem dirCol_aff : dirCol 1 1 = 1 := by decide
theorem dirCol_neg : dirCol 1 1 ≠ 0 := by decide

theorem dirBase_aff : dirBase 1 [4, 7, 7] 1 = 4 := by decide
theorem dirBase_neg : dirBase 1 [4, 7, 7] 1 ≠ 3 := by decide

theorem dirR_aff : dirR 1 [4, 7, 7] 1 1 1 = 4 := by decide
theorem dirR_neg : dirR 1 [4, 7, 7] 1 1 1 ≠ 3 := by decide

theorem dirKR_aff : [-1, 4] ∈ dirKR 1 [4, 7, 7] 1 4 := by decide
theorem dirKR_neg : dirKR 1 [4, 7, 7] 1 4 ≠ [] := by decide

theorem dirClauses_aff : [1, 2, 3] ∈ dirClauses 1 [4, 7, 7] := by decide
theorem dirClauses_neg : [1, 2, 3] ∉ dirClauses 0 [4, 7, 7] := by decide

theorem encF_aff : [1, 2, 3] ∈ encF () := by
  rw [encF_eq]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold symK1
  rw [List.mem_flatMap]
  refine ⟨0, ?_, ?_⟩
  · rw [mem_irange]
    omega
  · simp [symCol]

theorem encF_neg : encF () ≠ [] := by
  intro h
  have hm := encF_aff
  rw [h] at hm
  simp at hm

theorem encD_aff : [1, 2, 3] ∈ encD 1 := by
  unfold encD dirClauses
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨1, ?_, ?_⟩
  · rw [mem_nrange]
    omega
  · simp [dirCol]

theorem encD_neg : encD 1 ≠ [] := by
  intro h
  have hm := encD_aff
  rw [h] at hm
  simp at hm

end SchurT2Sanity
