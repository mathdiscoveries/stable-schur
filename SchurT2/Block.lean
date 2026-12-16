/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.SymGen
public import SchurT2.Lower

/-!
# Satisfiability of the Formulas `F_{s,t}(B, J)` Under the Range Guard

Fix `4 ≤ s ≤ t`, `q = (s - 1)(t - 1)` and `M = st - t - 1 = q + s - 2`. On the lattice
`E(M, B, -1)` read rows `0` and `M` through the weight `w(0, b) = b`, `w(M, b) = M + b + 1`,
which is additive on every sum whose summands lie in rows `0` and `M`. Points of rows `0`
and `M` with weight in `[1, M - 1]` take the block colour of their weight (colour 2 on
`[s - 1, q - 1]`, colour 1 on `[1, s - 2] ∪ [q, M - 1]`); every other point takes colour 3.
Reachability means a sum of `j` weights of one colour, and the guarded layer `P_c` is live
only at `c = M`, where it walks along row `M` from `b = -M` by steps of at most `B - M`. The
range guard `B ≤ M - 1 ∨ J(B - M) ≤ M - 2` stops the walk before it reaches `b = -1`
(`block_sat`, via `sym_sat`).
-/

@[expose] public section

namespace SchurT2

/-- Weight of a lattice point of row `0` or row `M`. -/
def bw (M a : Nat) (b : Int) : Int := if a = 0 then b else (M : Int) + b + 1

/-- Block colour of a weight: `2` on `[s - 1, q - 1]`, else `1`. -/
def bh (s q : Nat) (x : Int) : Nat :=
  if (s : Int) - 1 ≤ x ∧ x ≤ (q : Int) - 1 then 2 else 1

/-- Colour of lattice point `(a, b)`. -/
def bcol (s q M a : Nat) (b : Int) : Nat :=
  if (a = 0 ∨ a = M) ∧ 1 ≤ bw M a b ∧ bw M a b ≤ (M : Int) - 1 then bh s q (bw M a b)
  else 3

/-- Reachability: `(a, b)` lies in row `0` or `M` and its weight sums `j` weights of colour
`i` from `[1, M - 1]`. -/
def bR (s q M i j a : Nat) (b : Int) : Prop :=
  (a = 0 ∨ a = M) ∧ ∃ xs : List Nat, xs.length = j ∧
    (∀ x, x ∈ xs → 1 ≤ x ∧ x + 1 ≤ M ∧ bh s q (x : Int) = i) ∧
    (total xs : Int) = bw M a b

/-- Guarded layer: live only at `c = M`, on row `M` between `-M` and `-M + j(B - M)`. -/
def bP (M B c j a : Nat) (b : Int) : Prop :=
  c = M ∧ a = M ∧ -(M : Int) ≤ b ∧ b ≤ -(M : Int) + (j : Int) * ((B : Int) - (M : Int))

theorem bh_range (s q : Nat) (x : Int) : 1 ≤ bh s q x ∧ bh s q x ≤ 2 := by
  unfold bh
  split <;> omega

theorem bh_two (s q : Nat) (x : Int) (h : bh s q x = 2) :
    (s : Int) - 1 ≤ x ∧ x ≤ (q : Int) - 1 := by
  by_cases hc : (s : Int) - 1 ≤ x ∧ x ≤ (q : Int) - 1
  · exact hc
  · unfold bh at h
    rw [ite_eq_right hc] at h
    omega

theorem bh_one (s q : Nat) (x : Int) (h : bh s q x = 1) :
    ¬((s : Int) - 1 ≤ x ∧ x ≤ (q : Int) - 1) := by
  intro hc
  unfold bh at h
  rw [ite_eq_left hc] at h
  omega

theorem bcol_range (s q M a : Nat) (b : Int) : 1 ≤ bcol s q M a b ∧ bcol s q M a b ≤ 3 := by
  unfold bcol
  split
  · have := bh_range s q (bw M a b)
    omega
  · omega

theorem bcol_lt (s q M a : Nat) (b : Int) (i : Nat) (h : bcol s q M a b = i) (hi : i ≤ 2) :
    ((a = 0 ∨ a = M) ∧ 1 ≤ bw M a b ∧ bw M a b ≤ (M : Int) - 1) ∧ bh s q (bw M a b) = i := by
  unfold bcol at h
  by_cases hc : (a = 0 ∨ a = M) ∧ 1 ≤ bw M a b ∧ bw M a b ≤ (M : Int) - 1
  · rw [ite_eq_left hc] at h
    exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h
    omega

theorem bcol_three (s q M a : Nat) (b : Int) (h : bcol s q M a b = 3) :
    ¬((a = 0 ∨ a = M) ∧ 1 ≤ bw M a b ∧ bw M a b ≤ (M : Int) - 1) := by
  intro hc
  unfold bcol at h
  rw [ite_eq_left hc] at h
  have := bh_range s q (bw M a b)
  omega

theorem bw_add (M a1 a2 : Nat) (b1 b2 : Int) (hM : 1 ≤ M) (h1 : a1 = 0 ∨ a1 = M)
    (h2 : a2 = 0 ∨ a2 = M) (h12 : a1 + a2 ≤ M) :
    bw M (a1 + a2) (b1 + b2) = bw M a1 b1 + bw M a2 b2 := by
  revert hM h1 h2 h12
  unfold bw
  split <;> split <;> split <;> omega

theorem bw_zero (M : Nat) (b : Int) : bw M 0 b = b := by
  unfold bw
  exact ite_eq_left rfl

theorem bw_top (M : Nat) (b : Int) (hM : 1 ≤ M) : bw M M b = (M : Int) + b + 1 := by
  unfold bw
  exact ite_eq_right (by omega)

theorem gmem_zero (M B : Nat) (top b : Int) (hM : 1 ≤ M) (g : GMem M B top 0 b) :
    1 ≤ b ∧ b ≤ (B : Int) := by
  obtain ⟨_, hlo, hhi⟩ := g
  unfold exLo at hlo
  rw [ite_eq_left rfl] at hlo
  unfold exHi at hhi
  rw [ite_eq_right (by omega)] at hhi
  omega

theorem gmem_top (M B : Nat) (top b : Int) (hM : 1 ≤ M) (g : GMem M B top M b) :
    -(B : Int) ≤ b ∧ b ≤ top := by
  obtain ⟨_, hlo, hhi⟩ := g
  unfold exLo at hlo
  rw [ite_eq_right (by omega)] at hlo
  unfold exHi at hhi
  rw [ite_eq_left rfl] at hhi
  omega

/-- A list whose members are all at most `m` sums to at most `m` times its length. -/
theorem total_le (m : Nat) (xs : List Nat) (h : ∀ x, x ∈ xs → x ≤ m) :
    total xs ≤ m * xs.length := by
  induction xs with
  | nil => simp [total_nil]
  | cons x xs ih =>
    rw [total_cons, List.length_cons, Nat.mul_succ]
    have h1 : x ≤ m := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

/-- In a list of positive members, one member plus the length less one is at most the sum. -/
theorem total_mem (xs : List Nat) (x : Nat) (hx : x ∈ xs) (h : ∀ y, y ∈ xs → 1 ≤ y) :
    x + (xs.length - 1) ≤ total xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [total_cons, List.length_cons]
    have h1 := total_ge 1 ys (fun z hz => h z (by simp [hz]))
    rcases List.mem_cons.mp hx with hxy | hy
    · omega
    · have h2 := ih hy (fun z hz => h z (by simp [hz]))
      have h3 : 1 ≤ y := h y (by simp)
      have h4 := List.length_pos_of_mem hy
      omega

theorem block_m (s t : Nat) (hs : 2 ≤ s) (ht : 1 ≤ t) :
    s * t - t - 1 = (s - 1) * (t - 1) + s - 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  rw [show a + 2 - 1 = a + 1 by omega, show b + 1 - 1 = b by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem block_sq (s t : Nat) (hst : s ≤ t) (hs : 2 ≤ s) :
    (s - 2) * (s - 1) + (s - 1) ≤ (s - 1) * (t - 1) := by
  have e : (s - 2) * (s - 1) + (s - 1) = (s - 1) * (s - 1) := by
    rw [show (s - 2) * (s - 1) + (s - 1) = (s - 2 + 1) * (s - 1) by
      rw [Nat.add_mul, Nat.one_mul], show s - 2 + 1 = s - 1 by omega]
  rw [e]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Block-colouring satisfiability: for all `4 ≤ s ≤ t` and `B, J ≥ 1` with
`B ≤ M - 1` or `J(B - M) ≤ M - 2`, where `M = st - t - 1`, the formula `F_{s,t}(B, J)` over
the lattice `E(M, B, -1)` is satisfiable. -/
theorem block_sat (s t B J : Nat) (hs : 4 ≤ s) (hst : s ≤ t) (hB : 1 ≤ B) (hJ : 1 ≤ J)
    (hr : (B : Int) ≤ ((s * t - t - 1 : Nat) : Int) - 1 ∨
      (J : Int) * ((B : Int) - ((s * t - t - 1 : Nat) : Int)) ≤
        ((s * t - t - 1 : Nat) : Int) - 2) :
    Satisfiable (symClauses s t B J (-1)) := by
  have _ := hJ
  obtain ⟨M, hMst⟩ : ∃ M, s * t - t - 1 = M := ⟨_, rfl⟩
  rw [hMst] at hr
  have hMq : M = (s - 1) * (t - 1) + s - 2 := by
    rw [← hMst]
    exact block_m s t (by omega) (by omega)
  have hsq := block_sq s t hst (by omega)
  generalize hq : (s - 1) * (t - 1) = q at hMq hsq
  refine sym_sat s t B J M (-1) hMst (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun a b => bcol s q M a b) (fun i j a b => bR s q M i j a b)
    (fun c j a b => bP M B c j a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b _
    exact bcol_range s q M a b
  · intro i hi a b _ hc
    obtain ⟨⟨hrow, hw1, hw2⟩, hbh⟩ := bcol_lt s q M a b i hc (by omega)
    refine ⟨hrow, [(bw M a b).toNat], rfl, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      refine ⟨by omega, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact hbh
    · rw [total_cons, total_nil]
      omega
  · intro i k hik j hj2 hjk a1 a2 b1 b2 _ _ g3 hR hc
    obtain ⟨hrow1, xs, hlen, hmem, htot⟩ := hR
    obtain ⟨⟨hrow2, hw1, hw2⟩, hbh⟩ := bcol_lt s q M a2 b2 i hc (by omega)
    have hle : a1 + a2 ≤ M := g3.1
    have ha := bw_add M a1 a2 b1 b2 (by omega) hrow1 hrow2 hle
    refine ⟨by omega, (bw M a2 b2).toNat :: xs, by rw [List.length_cons, hlen]; omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx0 | hx1
      · rw [hx0]
        refine ⟨by omega, by omega, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        exact hbh
      · exact hmem x hx1
    · rw [total_cons, Int.natCast_add, ha, Int.toNat_of_nonneg (by omega)]
      omega
  · intro i k hik a b _ hR hc
    obtain ⟨_, xs, hlen, hmem, htot⟩ := hR
    rcases hik with ⟨hi, hk⟩ | ⟨hi, hk⟩
    · rw [hk] at hlen
      rw [hi] at hc hmem
      obtain ⟨⟨_, hw1, hw2⟩, hbh⟩ := bcol_lt s q M a b 1 hc (by omega)
      have hn := bh_one _ _ _ hbh
      by_cases hbig : ∃ x, x ∈ xs ∧ q ≤ x
      · obtain ⟨x, hx, hqx⟩ := hbig
        have := total_mem xs x hx (fun y hy => (hmem y hy).1)
        omega
      · have hsm : ∀ x, x ∈ xs → x ≤ s - 2 := by
          intro x hx
          obtain ⟨_, _, h3⟩ := hmem x hx
          have := bh_one _ _ _ h3
          have : ¬q ≤ x := fun h => hbig ⟨x, hx, h⟩
          omega
        have hu := total_le (s - 2) xs hsm
        have hl := total_ge 1 xs (fun y hy => (hmem y hy).1)
        rw [hlen] at hu hl
        omega
    · rw [hk] at hlen
      rw [hi] at hc hmem
      obtain ⟨⟨_, hw1, hw2⟩, hbh⟩ := bcol_lt s q M a b 2 hc (by omega)
      have h2 := bh_two _ _ _ hbh
      have hl := total_ge (s - 1) xs (fun y hy => by
        have := bh_two _ _ _ (hmem y hy).2.2
        omega)
      rw [hlen, hq] at hl
      omega
  · intro c hc1 hcB hcM hc3
    have hn := bcol_three s q M 0 c hc3
    rw [bw_zero] at hn
    have e0 : ((0 : Nat) : Int) * ((B : Int) - (M : Int)) = 0 := Int.zero_mul _
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [e0]
    omega
  · intro c hc1 hcB hcM j hj1 hjJ a1 a2 b1 b2 _ g2 g3 hx hy
    obtain ⟨hcm, ha1, hb1, hb2⟩ := hx
    have ha2 : a2 = 0 := by
      have := g3.1
      omega
    subst ha2
    have gz := gmem_zero M B (-1) b2 (by omega) g2
    have hn := bcol_three s q M 0 b2 hy
    rw [bw_zero] at hn
    have ej : (j : Int) * ((B : Int) - (M : Int)) =
        ((j - 1 : Nat) : Int) * ((B : Int) - (M : Int)) + ((B : Int) - (M : Int)) := by
      rw [show (j : Int) = ((j - 1 : Nat) : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    refine ⟨hcm, by omega, by omega, ?_⟩
    rw [ej]
    omega
  · intro c hc1 hcB hcM j hjJ a b g hx hc
    obtain ⟨hcm, ham, hb1, hb2⟩ := hx
    rw [ham] at g hc
    have gm := gmem_top M B (-1) b (by omega) g
    have hn := bcol_three s q M M b hc
    rw [bw_top M b (by omega)] at hn
    have hmul : (j : Int) * ((B : Int) - (M : Int)) ≤ (J : Int) * ((B : Int) - (M : Int)) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

end SchurT2
