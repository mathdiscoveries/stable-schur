/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Direct

/-!
# Direct SAT Encoding Well-Formedness and Universal Cell Theorem

Pure core Lean 4 proof that every literal of `dirClauses N [4, 7, u]` is nonzero
(`dir_wf`, `wf_D`), yielding `CellStatement (encD u) u` (`cell_D`) for every `u ≥ 7`.
-/

@[expose] public section

namespace SchurT2

theorem dirCol_pos (x i : Nat) (hx : 1 ≤ x) (hi : 1 ≤ i) :
    0 < dirCol x i := by
  unfold dirCol
  omega

/-- Auxiliary reachability variables are positive whenever `J ≥ 0` and `x ≥ 1`. -/
theorem dirR_pos (N : Nat) (ks : List Nat) (i : Nat) (J x : Int)
    (hb : 3 * (N : Int) + 1 ≤ dirBase N ks i) (hJ : 0 ≤ J)
    (hx : 1 ≤ x) : 0 < dirR N ks i J x := by
  unfold dirR
  have h : 0 ≤ J * (N : Int) := Int.mul_nonneg hJ (by omega)
  have e : (J - 1) * (N : Int) = J * (N : Int) - (N : Int) := by
    rw [Int.sub_mul, Int.one_mul]
  rw [e]
  omega

theorem k1_wf (N : Nat) :
    ∀ c, c ∈ (nrange 1 N).flatMap (fun (x : Nat) =>
      [[dirCol x 1, dirCol x 2, dirCol x 3], [-dirCol x 1, -dirCol x 2],
        [-dirCol x 1, -dirCol x 3], [-dirCol x 2, -dirCol x 3]]) →
      ∀ l, l ∈ c → l ≠ 0 := by
  intro c hc l hl
  rw [List.mem_flatMap] at hc
  obtain ⟨x, hx, hc⟩ := hc
  rw [mem_nrange] at hx
  have p1 : 0 < dirCol x 1 := by unfold dirCol; omega
  have p2 : 0 < dirCol x 2 := by unfold dirCol; omega
  have p3 : 0 < dirCol x 3 := by unfold dirCol; omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with e | e | e | e <;> subst e <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
    omega

theorem kr_wf (N : Nat) (ks : List Nat) (i k : Nat) (hi : 1 ≤ i)
    (hb : 3 * (N : Int) + 1 ≤ dirBase N ks i) (hk : 1 ≤ k ∨ N = 0) :
    ∀ c, c ∈ dirKR N ks i k → ∀ l, l ∈ c → l ≠ 0 := by
  intro c hm l hl
  unfold dirKR at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_map] at h
    obtain ⟨x, hx, e⟩ := h
    subst e
    rw [mem_nrange] at hx
    have p := dirCol_pos x i hx.1 hi
    have q := dirR_pos N ks i 1 x hb (by omega) (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨y, hy, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨a, ha, e⟩ := h
    subst e
    rw [mem_nrange] at hj hy ha
    have p := dirCol_pos a i ha.1 hi
    have q1 := dirR_pos N ks i ((j : Int) - 1) y hb (by omega) (by omega)
    have q2 := dirR_pos N ks i j ((y : Int) + a) hb (by omega) (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_map] at h
    obtain ⟨x, hx, e⟩ := h
    subst e
    rw [mem_nrange] at hx
    have p := dirCol_pos x i hx.1 hi
    have q := dirR_pos N ks i ((k : Int) - 1) x hb (by omega) (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega

/-- The direct formula `dirClauses N [4, 7, u]` is well-formed when `u ≥ 1` or `N = 0`. -/
theorem dir_wf (N u : Nat) (hu : 1 ≤ u ∨ N = 0) :
    WellFormed (dirClauses N [4, 7, u]) := by
  intro c hc
  unfold dirClauses at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · exact k1_wf N c hc
  · have e : nrange 1 ([4, 7, u] : List Nat).length = [1, 2, 3] := rfl
    rw [e] at hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hc
    have b1 : dirBase N [4, 7, u] 1 = 3 * (N : Int) + 1 := by
      simp [dirBase]
    have b2 : dirBase N [4, 7, u] 2 = 6 * (N : Int) + 1 := by
      simp [dirBase] <;> omega
    have b3 : dirBase N [4, 7, u] 3 = 12 * (N : Int) + 1 := by
      simp [dirBase] <;> omega
    rcases hc with hc | hc | hc
    · exact kr_wf N [4, 7, u] 1 4 (by omega) (by omega) (by omega) c hc
    · exact kr_wf N [4, 7, u] 2 7 (by omega) (by omega) (by omega) c hc
    · exact kr_wf N [4, 7, u] 3 u (by omega) (by omega) hu c hc

/-- `encD u` is well-formed for every `u`. -/
theorem wf_D (u : Nat) : WellFormed (encD u) :=
  dir_wf (20 * u - 1) u (by omega)

/-- Universal cell reduction: for every `u ≥ 7`, `encD u` is well-formed and unsatisfiability
of `encD u` implies `S(3; 4, 7, u) = 20u - 1`. -/
theorem cell_D (u : Nat) (hu : 7 ≤ u) : CellStatement (encD u) u :=
  ⟨hu, wf_D u, value_of_unsat_D u hu⟩

end SchurT2
