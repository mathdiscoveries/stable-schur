/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Symbolic
public import SchurT2.DirectWf

/-!
# Symbolic SAT Encoding Well-Formedness and Master Chain Theorem

Pure core Lean 4 proof that every literal of `encF ()` is nonzero (`wf_F`), assembling the
master chain implication `main_holds : ChainStatement (encF ()) encD 31` from
`Symbolic.lean` (`u ≥ 31`), `Direct.lean` (`7 ≤ u < 31`), and `Lower.lean` (lower bound).
-/

@[expose] public section

namespace SchurT2

theorem symCol_pos (e i : Int) (he : 0 ≤ e) (hi : 1 ≤ i) :
    0 < symCol e i := by
  unfold symCol
  omega

theorem symR_pos (i j e : Int) (hi : i = 1 ∨ i = 2) (hj : 1 ≤ j)
    (he : 0 ≤ e) : 0 < symR 4 1219 i j e := by
  rcases hi with h | h
  · subst h
    rw [symR_one]
    omega
  · subst h
    rw [symR_two]
    omega

theorem symP_pos (c : Nat) (j e : Int) (hc : 1 ≤ c) (hj : 0 ≤ j)
    (he : 0 ≤ e) : 0 < symP 4 7 3 1219 c j e := by
  rw [symP_eq]
  omega

theorem symK1_wf : ∀ c, c ∈ symK1 1219 → ∀ l, l ∈ c → l ≠ 0 := by
  intro c hc l hl
  unfold symK1 at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨e, he, hc⟩ := hc
  rw [mem_irange] at he
  have p1 := symCol_pos e 1 he.1 (by omega)
  have p2 := symCol_pos e 2 he.1 (by omega)
  have p3 := symCol_pos e 3 he.1 (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with h | h | h | h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;> omega

theorem symKR_wf (i : Int) (k : Nat) (hi : i = 1 ∨ i = 2) (hk : 2 ≤ k) :
    ∀ c, c ∈ symKR 4 1219 (exPairs 20 30 (-1) 0) i k →
      ∀ l, l ∈ c → l ≠ 0 := by
  have hi1 : 1 ≤ i := by omega
  intro c hm l hl
  unfold symKR at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    have p1 := symCol_pos e i he.1 hi1
    have p2 := symR_pos i 1 e hi (Int.le_refl 1) he.1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨e, f, g⟩, hp, h⟩ := h
    subst h
    obtain ⟨e0, -, f0, -, g0, -, -⟩ := pair_sym 31 (by omega) 0 e f g hp
    have p1 := symR_pos i ((j : Int) - 1) e hi (by omega) e0
    have p2 := symCol_pos f i f0 hi1
    have p3 := symR_pos i (j : Int) g hi (by omega) g0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    have p1 := symR_pos i ((k : Int) - 1) e hi (by omega) he.1
    have p2 := symCol_pos e i he.1 hi1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega

theorem symKP_wf (c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ 20) :
    ∀ cl, cl ∈ symKP 4 7 3 20 30 (-1) 1219 c → ∀ l, l ∈ cl → l ≠ 0 := by
  intro cl hm l hl
  unfold symKP at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_singleton] at h
    subst h
    obtain ⟨e0, i0, -, -, -⟩ := mem_index 0 c ⟨by omega,
      by unfold exLo; rw [ite_eq_left rfl]; omega,
      by unfold exHi; rw [ite_eq_right (by decide)]; omega⟩
    obtain ⟨e1, i1, -, -, -⟩ := mem_index c (-(c : Int)) ⟨hc,
      by unfold exLo; rw [ite_eq_right (by omega)]; omega,
      by unfold exHi; split <;> omega⟩
    rw [i0, i1] at hl
    have p1 := symCol_pos e0 3 (by omega) (by omega)
    have p2 := symP_pos c 0 e1 hc1 (Int.le_refl 0) (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨x, y, z⟩, hp, h⟩ := h
    subst h
    obtain ⟨x0, -, y0, -, z0, -, -⟩ := pair_sym 31 (by omega) c x y z hp
    have p1 := symP_pos c ((j : Int) - 1) x hc1 (by omega) x0
    have p2 := symCol_pos y 3 y0 (by omega)
    have p3 := symP_pos c (j : Int) z hc1 (by omega) z0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨x, hx, h⟩ := h
    subst h
    rw [mem_irange] at hx
    have p1 := symP_pos c (j : Int) x hc1 (by omega) hx.1
    have p2 := symCol_pos x 3 hx.1 (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega

/-- Every literal of `encF ()` is nonzero. -/
theorem wf_F : WellFormed (encF ()) := by
  intro c hc
  rw [encF_eq] at hc
  rw [List.mem_append, List.mem_append, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact symK1_wf c hc
  · exact symKR_wf 1 4 (Or.inl rfl) (by omega) c hc
  · exact symKR_wf 2 7 (Or.inr rfl) (by omega) c hc
  · rw [List.mem_flatMap] at hc
    obtain ⟨c', hc', hc⟩ := hc
    rw [mem_nrange] at hc'
    exact symKP_wf c' hc'.1 hc'.2 c hc

/-- Master chain implication: `encF ()` and every `encD u` are well-formed, and
unsatisfiability of `encF ()` together with `encD u` (`7 ≤ u < 31`) implies `Conjecture47`. -/
theorem main_holds : ChainStatement (encF ()) encD 31 := by
  refine ⟨wf_F, wf_D, ?_⟩
  intro hF hD
  apply conjecture_of_none
  intro u hu
  by_cases h : u < 31
  · exact none_of_unsat_D u (by omega) (hD u hu h)
  · exact none_of_unsat_F u (by omega) hF

end SchurT2
