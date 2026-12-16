/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.SymGen
public import SchurT2.Lower

/-!
# Satisfiability of the Control Formulas `F_ctl(4, 7, B, J)`

For all `B, J ≥ 1` the control formula `symClauses 4 7 B J (-2)` over the lattice
`E(20, B, -2)` is satisfiable (`control_sat`). At `U = B + J + 7` the lattice point `(a, b)`
takes the value `aU + b ∈ [1, 20U - 2]`, and the Ahmed–Schaal colouring `colOf (lowF U)` of
`[1, 20U - 2]` (`lower_holds`) induces colours, reachability predicates (sums of `j`
members of one colour) and shifted-sum predicates (`(U - 1 - j) c + σ` with `σ` a sum of
`j` members of colour 3) obeying clauses K2–K7 (`sym_sat`).
-/

@[expose] public section

namespace SchurT2

/-- Value `aU + b` of lattice point `(a, b)` at `U`. -/
def lv (U a : Nat) (b : Int) : Int := (a : Int) * (U : Int) + b

theorem lv_add (U a1 a2 : Nat) (b1 b2 sh : Int) :
    lv U (a1 + a2) (b1 + b2 - sh) = lv U a1 b1 + lv U a2 b2 - sh := by
  unfold lv
  rw [Int.natCast_add, Int.add_mul]
  omega

theorem lv_add0 (U a1 a2 : Nat) (b1 b2 : Int) :
    lv U (a1 + a2) (b1 + b2) = lv U a1 b1 + lv U a2 b2 := by
  unfold lv
  rw [Int.natCast_add, Int.add_mul]
  omega

/-- Values of lattice points lie in `[1, MU + top]` once `U ≥ B + 1` and `U ≥ B - top`. -/
theorem lv_range (M U : Nat) (B top : Int) (a : Nat) (b : Int) (hM : 1 ≤ M)
    (hU1 : B + 1 ≤ (U : Int)) (hU2 : B - top ≤ (U : Int))
    (g : GMem M B top a b) :
    1 ≤ lv U a b ∧ lv U a b ≤ (M : Int) * (U : Int) + top := by
  obtain ⟨haM, hlo, hhi⟩ := g
  unfold lv
  have hMU : (1 : Int) * (U : Int) ≤ (M : Int) * (U : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.one_mul] at hMU
  by_cases h0 : a = 0
  · subst h0
    unfold exLo at hlo
    rw [ite_eq_left rfl] at hlo
    unfold exHi at hhi
    rw [ite_eq_right (by omega)] at hhi
    have e : ((0 : Nat) : Int) * (U : Int) = 0 := Int.zero_mul _
    rw [e]
    omega
  · unfold exLo at hlo
    rw [ite_eq_right h0] at hlo
    have haU : (1 : Int) * (U : Int) ≤ (a : Int) * (U : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.one_mul] at haU
    by_cases hA : a = M
    · subst hA
      unfold exHi at hhi
      rw [ite_eq_left rfl] at hhi
      omega
    · unfold exHi at hhi
      rw [ite_eq_right hA] at hhi
      have := row_mul (a : Int) (M : Int) (U : Int) (by omega) (by omega)
      omega

/-- Control satisfiability: for all `B ≥ 1` and `J ≥ 1`, the control formula
`F_ctl(4, 7, B, J)` over the lattice `E(20, B, -2)` is satisfiable, so an encoder or solver
reporting it unsatisfiable is faulty. -/
theorem control_sat (B J : Nat) (hB : 1 ≤ B) (hJ : 1 ≤ J) :
    Satisfiable (symClauses 4 7 B J (-2)) := by
  have hU7 : 7 ≤ B + J + 7 := by omega
  have hg := lower_holds (B + J + 7) hU7
  have hv : ∀ a b, GMem 20 B (-2) a b →
      1 ≤ lv (B + J + 7) a b ∧ lv (B + J + 7) a b ≤ 20 * ((B + J + 7 : Nat) : Int) - 2 := by
    intro a b g
    have := lv_range 20 (B + J + 7) B (-2) a b (by decide) (by omega) (by omega) g
    omega
  have hvN : ∀ a b, GMem 20 B (-2) a b → 1 ≤ (lv (B + J + 7) a b).toNat ∧
      (lv (B + J + 7) a b).toNat ≤ 20 * (B + J + 7) - 2 := by
    intro a b g
    have := hv a b g
    omega
  refine sym_sat 4 7 B J 20 (-2) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (fun a b => (colOf (lowF (B + J + 7)) (lv (B + J + 7) a b).toNat).val + 1)
    (fun i j a b => SumOf (colOf (lowF (B + J + 7))) (20 * (B + J + 7) - 2) (i - 1) j
      (lv (B + J + 7) a b).toNat)
    (fun c j a b => (colOf (lowF (B + J + 7)) c).val = 2 ∧
      ∃ σ, SumOf (colOf (lowF (B + J + 7))) (20 * (B + J + 7) - 2) 2 j σ ∧
        (lv (B + J + 7) a b).toNat = (B + J + 7 - 1 - j) * c + σ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b _
    have := (colOf (lowF (B + J + 7)) (lv (B + J + 7) a b).toNat).isLt
    omega
  · intro i hi a b g hc
    obtain ⟨v1, v2⟩ := hvN a b g
    exact sumOf_one _ _ _ _ v1 v2 (by omega)
  · intro i k hik j hj2 hjk a1 a2 b1 b2 g1 g2 g3 hr hc
    obtain ⟨w1, w2⟩ := hvN a2 b2 g2
    have st := sumOf_step _ _ _ _ _ _ hr w1 w2 (by omega)
    have ej : j - 1 + 1 = j := by omega
    have eg : (lv (B + J + 7) a1 b1).toNat + (lv (B + J + 7) a2 b2).toNat =
        (lv (B + J + 7) (a1 + a2) (b1 + b2)).toNat := by
      have := lv_add0 (B + J + 7) a1 a2 b1 b2
      have := hv a1 b1 g1
      have := hv a2 b2 g2
      omega
    rw [ej, eg] at st
    exact st
  · intro i k hik a b g hr hc
    obtain ⟨v1, v2⟩ := hvN a b g
    rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sumOf_good _ _ (params 4 7 (B + J + 7)) hg 0 _ hr v1 v2
        (show (colOf (lowF (B + J + 7)) _).val = 0 by omega)
    · exact sumOf_good _ _ (params 4 7 (B + J + 7)) hg 1 _ hr v1 v2
        (show (colOf (lowF (B + J + 7)) _).val = 1 by omega)
  · intro c hc1 hcB hcM hc3
    have e0 : (lv (B + J + 7) 0 c).toNat = c := by
      unfold lv
      have e : ((0 : Nat) : Int) * ((B + J + 7 : Nat) : Int) = 0 := Int.zero_mul _
      rw [e]
      omega
    rw [e0] at hc3
    refine ⟨by omega, 0, ⟨[], rfl, fun y hy => by simp at hy, rfl⟩, ?_⟩
    have hm : (B + J + 7 - 1) * c + c = (B + J + 7) * c := by
      have e : (B + J + 7) * c = (B + J + 7 - 1 + 1) * c := by
        rw [Nat.sub_add_cancel (by omega)]
      rw [e, Nat.add_mul, Nat.one_mul]
    have hcast : (((B + J + 7) * c : Nat) : Int) = (c : Int) * ((B + J + 7 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.mul_comm]
    rw [Nat.sub_zero, Nat.add_zero]
    unfold lv
    omega
  · intro c hc1 hcB hcM j hj1 hjJ a1 a2 b1 b2 g1 g2 g3 hx hy
    obtain ⟨hc3, σ, hσ, hxv⟩ := hx
    obtain ⟨w1, w2⟩ := hvN a2 b2 g2
    have st := sumOf_step _ _ 2 _ _ _ hσ w1 w2 (by omega)
    have ej : j - 1 + 1 = j := by omega
    rw [ej] at st
    refine ⟨hc3, σ + (lv (B + J + 7) a2 b2).toNat, st, ?_⟩
    have hm : (B + J + 7 - 1 - (j - 1)) * c = (B + J + 7 - 1 - j) * c + c := by
      rw [show B + J + 7 - 1 - (j - 1) = (B + J + 7 - 1 - j) + 1 by omega,
        Nat.add_mul, Nat.one_mul]
    have := lv_add (B + J + 7) a1 a2 b1 b2 c
    have := hv a1 b1 g1
    have := hv a2 b2 g2
    have := hv _ _ g3
    omega
  · intro c hc1 hcB hcM j hjJ a b g hx hc
    obtain ⟨hc3, σ, hσ, hxv⟩ := hx
    obtain ⟨v1, v2⟩ := hvN a b g
    have hr := sumOf_rep _ (20 * (B + J + 7) - 2) 2 j σ c hσ hc1 (by omega) hc3
      (B + J + 7 - 1 - j)
    have ej : j + (B + J + 7 - 1 - j) = B + J + 7 - 1 := by omega
    have ev' : σ + (B + J + 7 - 1 - j) * c = (lv (B + J + 7) a b).toNat := by omega
    rw [ej, ev'] at hr
    exact sumOf_good _ _ (params 4 7 (B + J + 7)) hg 2 _ hr v1 v2
      (show (colOf (lowF (B + J + 7)) _).val = 2 by omega)

end SchurT2
