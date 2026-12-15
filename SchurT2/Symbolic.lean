/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchurT2.Enc
public import SchurT2.Lower
public import SchurT2.Direct

/-!
# Symbolic SAT Encoding Soundness for `S(3; 4, 7, u)` (`u ≥ 31`)

Pure core Lean 4 proof that for every `U ≥ 31`, any good 3-colouring of `[1, 20U - 1]` for
parameters `(4, 7, U)` induces a satisfying assignment of the single fixed symbolic formula
`encF ()` (`F(4, 7, 30, 3)`).

The 1,219 symbolic expressions `E(20, 30, -1)` are indexed `0..1218`: row 0 holds `b ∈ [1, 30]`,
rows `1..19` hold `b ∈ [-30, 30]`, and row 20 holds `b ∈ [-30, -1]`. Expression `e` evaluates
to `memA e * U + memB e ∈ [1, 20U - 1]` whenever `U ≥ 31`.
-/

@[expose] public section

namespace SchurT2

/-! ## Expressions of `E(20, 30, -1)` -/

/-- `(a, b)` belongs to the symbolic expression set `E(20, 30, -1)`. -/
def SymMem (a : Nat) (b : Int) : Prop :=
  a ≤ 20 ∧ exLo 30 a ≤ b ∧ b ≤ exHi 20 30 (-1) a

/-- Row coefficient `a` of expression index `e`. -/
def memA (e : Nat) : Nat := if e < 30 then 0 else (e - 30) / 61 + 1

/-- Constant offset `b` of expression index `e`. -/
def memB (e : Nat) : Int :=
  if e < 30 then (e : Int) + 1 else (((e - 30) % 61 : Nat) : Int) - 30

/-- Integer value `memA e * U + memB e` represented by expression `e` at parameter `U`. -/
def memVal (U e : Nat) : Int := (memA e : Int) * (U : Int) + memB e

/-- Natural-number evaluation of an integer-indexed expression `e` at `U`. -/
def ev (U : Nat) (e : Int) : Nat := (memVal U e.toNat).toNat

theorem mem_irange (lo hi x : Int) :
    x ∈ irange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold irange
  rw [List.mem_map]
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := h
    rw [List.mem_range] at hk
    omega
  · intro h
    exact ⟨(x - lo).toNat, by rw [List.mem_range]; omega, by omega⟩

/-- Bijection between `SymMem a b` and expression indices `e ≤ 1218`. -/
theorem mem_index (a : Nat) (b : Int) (h : SymMem a b) :
    ∃ e : Nat, exIndex 30 a b = (e : Int) ∧ e ≤ 1218 ∧ memA e = a ∧
      memB e = b := by
  obtain ⟨ha, hlo, hhi⟩ := h
  unfold exLo at hlo
  unfold exHi at hhi
  unfold exIndex exOff exLo
  by_cases h0 : a = 0
  · subst h0
    rw [ite_eq_left rfl] at hlo
    rw [ite_eq_right (by decide)] at hhi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨(b - 1).toNat, by omega, by omega, ?_, ?_⟩
    · unfold memA
      rw [ite_eq_left (by omega)]
    · unfold memB
      rw [ite_eq_left (by omega)]
      omega
  · rw [ite_eq_right h0] at hlo
    rw [ite_eq_right h0, ite_eq_right h0]
    have hb : b ≤ 30 ∧ (a = 20 → b ≤ -1) := by
      by_cases h20 : a = 20
      · rw [ite_eq_left h20] at hhi
        omega
      · rw [ite_eq_right h20] at hhi
        omega
    refine ⟨(30 + ((a : Int) - 1) * (2 * 30 + 1) + b - -30).toNat,
      by omega, by omega, ?_, ?_⟩
    · unfold memA
      rw [ite_eq_right (by omega)]
      omega
    · unfold memB
      rw [ite_eq_right (by omega)]
      omega

theorem memA_le (e : Nat) (he : e ≤ 1218) : memA e ≤ 20 := by
  unfold memA
  split <;> omega

/-- For `U ≥ 31`, every expression `e ≤ 1218` evaluates inside `[1, 20U - 1]`. -/
theorem memVal_range (U e : Nat) (hU : 31 ≤ U) (he : e ≤ 1218) :
    1 ≤ memVal U e ∧ memVal U e ≤ 20 * (U : Int) - 1 := by
  unfold memVal memA memB
  by_cases h : e < 30
  · rw [ite_eq_left h, ite_eq_left h]
    omega
  · rw [ite_eq_right h, ite_eq_right h]
    have h1 : U ≤ ((e - 30) / 61 + 1) * U :=
      Nat.le_mul_of_pos_left U (by omega)
    have h2 : (e - 30) / 61 + 1 ≤ 19 →
        ((e - 30) / 61 + 1) * U ≤ 19 * U :=
      fun h => Nat.mul_le_mul_right U h
    have h3 : (e - 30) / 61 + 1 = 20 →
        ((e - 30) / 61 + 1) * U = 20 * U :=
      fun h => by rw [h]
    have hc : (((e - 30) / 61 + 1 : Nat) : Int) * (U : Int) =
        ((((e - 30) / 61 + 1) * U : Nat) : Int) :=
      (Int.natCast_mul _ _).symm
    rw [hc]
    omega

theorem ev_spec (U : Nat) (e : Int) (hU : 31 ≤ U) (h0 : 0 ≤ e)
    (h1 : e ≤ 1218) :
    1 ≤ ev U e ∧ ev U e ≤ 20 * U - 1 ∧
      (ev U e : Int) = memVal U e.toNat := by
  have := memVal_range U e.toNat hU (by omega)
  unfold ev
  omega

/-- Symbolic expressions add coefficient-wise. -/
theorem memVal_add (U e1 e2 e3 a1 a2 : Nat) (b1 b2 sh : Int)
    (h1 : memA e1 = a1) (h1' : memB e1 = b1)
    (h2 : memA e2 = a2) (h2' : memB e2 = b2)
    (h3 : memA e3 = a1 + a2) (h3' : memB e3 = b1 + b2 - sh) :
    memVal U e3 = memVal U e1 + memVal U e2 - sh := by
  unfold memVal
  rw [h1, h1', h2, h2', h3, h3', Int.natCast_add, Int.add_mul]
  omega

theorem mem_exPairs (sh : Int) (p : Int × Int × Int)
    (hp : p ∈ exPairs 20 30 (-1) sh) :
    ∃ a1 a2 : Nat, ∃ b1 b2 : Int, SymMem a1 b1 ∧ SymMem a2 b2 ∧
      SymMem (a1 + a2) (b1 + b2 - sh) ∧
      p = (exIndex 30 a1 b1, exIndex 30 a2 b2,
        exIndex 30 (a1 + a2) (b1 + b2 - sh)) := by
  unfold exPairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨a1, ha1, hp⟩ := hp
  rw [List.mem_flatMap] at hp
  obtain ⟨a2, ha2, hp⟩ := hp
  rw [List.mem_flatMap] at hp
  obtain ⟨b1, hb1, hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨b2, hb2, hp⟩ := hp
  rw [List.mem_range] at ha1 ha2
  rw [mem_irange] at hb1 hb2
  obtain ⟨hl, hh⟩ := hb2
  rw [Int.max_le] at hl
  rw [Int.le_min] at hh
  refine ⟨a1, a2, b1, b2, ⟨by omega, hb1.1, hb1.2⟩,
    ⟨by omega, hl.1, hh.1⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  subst hp
  unfold exIndex
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))

/-- Every triple `(x, y, z)` produced by `exPairs 20 30 (-1) sh` indexes expressions in
`[0, 1218]` satisfying `ev U z = ev U x + ev U y - sh`. -/
theorem pair_sym (U : Nat) (hU : 31 ≤ U) (sh x y z : Int)
    (h : (x, y, z) ∈ exPairs 20 30 (-1) sh) :
    0 ≤ x ∧ x ≤ 1218 ∧ 0 ≤ y ∧ y ≤ 1218 ∧ 0 ≤ z ∧ z ≤ 1218 ∧
      (ev U z : Int) = ev U x + ev U y - sh := by
  obtain ⟨a1, a2, b1, b2, m1, m2, m3, hp⟩ := mem_exPairs sh _ h
  obtain ⟨e1, i1, l1, A1, B1⟩ := mem_index a1 b1 m1
  obtain ⟨e2, i2, l2, A2, B2⟩ := mem_index a2 b2 m2
  obtain ⟨e3, i3, l3, A3, B3⟩ := mem_index (a1 + a2) (b1 + b2 - sh) m3
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hx, hy, hz⟩ := hp
  rw [i1] at hx
  rw [i2] at hy
  rw [i3] at hz
  subst hx hy hz
  have hadd := memVal_add U e1 e2 e3 a1 a2 b1 b2 sh A1 B1 A2 B2 A3 B3
  have s1 := ev_spec U e1 hU (by omega) (by omega)
  have s2 := ev_spec U e2 hU (by omega) (by omega)
  have s3 := ev_spec U e3 hU (by omega) (by omega)
  have t1 : (e1 : Int).toNat = e1 := by omega
  have t2 : (e2 : Int).toNat = e2 := by omega
  have t3 : (e3 : Int).toNat = e3 := by omega
  rw [t1] at s1
  rw [t2] at s2
  rw [t3] at s3
  omega

/-! ## Symbolic truth assignment -/

/-- Semantic meaning of `P_c[j][e]`: constant `c` has colour 2 (colour 3 in 1-based numbering)
and `memVal U e` equals `(U - 1 - j) * c + σ` for a sum `σ` of `j` elements of colour 2. -/
def PTrue (χ : Nat → Fin 3) (U c j e : Nat) : Prop :=
  (χ c).val = 2 ∧ ∃ σ, SumOf χ (20 * U - 1) 2 j σ ∧
    (memVal U e).toNat = (U - 1 - j) * c + σ

/-- Truth predicate on variable indices of `F(4, 7, 30, 3)` induced by `χ` at `U`. -/
def symTrue (χ : Nat → Fin 3) (U v : Nat) : Prop :=
  if v ≤ 3657 then (χ (memVal U ((v - 1) / 3)).toNat).val = (v - 1) % 3
  else if v ≤ 7314 then
    SumOf χ (20 * U - 1) 0 ((v - 3658) / 1219 + 1)
      (memVal U ((v - 3658) % 1219)).toNat
  else if v ≤ 14628 then
    SumOf χ (20 * U - 1) 1 ((v - 7315) / 1219 + 1)
      (memVal U ((v - 7315) % 1219)).toNat
  else
    PTrue χ U ((v - 14629) / 1219 / 4 + 1) ((v - 14629) / 1219 % 4)
      ((v - 14629) % 1219)

theorem col_sym (χ : Nat → Fin 3) (U : Nat) (e i : Int) (he0 : 0 ≤ e)
    (he1 : e ≤ 1218) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    0 < symCol e i ∧
      (symTrue χ U (symCol e i).natAbs ↔
        ((χ (ev U e)).val : Int) + 1 = i) := by
  have hv : (symCol e i).natAbs = 3 * e.toNat + i.toNat := by
    unfold symCol
    omega
  refine ⟨by unfold symCol; omega, ?_⟩
  rw [hv]
  unfold symTrue
  rw [ite_eq_left (by omega)]
  have e1 : (3 * e.toNat + i.toNat - 1) / 3 = e.toNat := by omega
  have e2 : (3 * e.toNat + i.toNat - 1) % 3 = i.toNat - 1 := by omega
  rw [e1, e2]
  unfold ev
  constructor
  · intro h
    omega
  · intro h
    omega

theorem symR_one (j e : Int) :
    symR 4 1219 1 j e = 3658 + (j - 1) * 1219 + e := by
  unfold symR symR1
  rw [ite_eq_left rfl]
  omega

theorem symR_two (j e : Int) :
    symR 4 1219 2 j e = 7315 + (j - 1) * 1219 + e := by
  unfold symR symR2 symR1
  rw [ite_eq_right (by decide)]
  omega

/-- Semantic equivalence for `R_i[j][e]` (`i ∈ {1, 2}`). -/
theorem r_sym (χ : Nat → Fin 3) (U : Nat) (i j e : Int) (cn : Nat)
    (hi : (i = 1 ∧ cn = 0 ∧ j ≤ 3) ∨ (i = 2 ∧ cn = 1 ∧ j ≤ 6))
    (hj1 : 1 ≤ j) (he0 : 0 ≤ e) (he1 : e ≤ 1218) :
    0 < symR 4 1219 i j e ∧
      (symTrue χ U (symR 4 1219 i j e).natAbs ↔
        SumOf χ (20 * U - 1) cn j.toNat (ev U e)) := by
  rcases hi with ⟨hi, hc, hj⟩ | ⟨hi, hc, hj⟩
  · subst hi hc
    rw [symR_one]
    have hv : (3658 + (j - 1) * 1219 + e).natAbs =
        3658 + (j.toNat - 1) * 1219 + e.toNat := by omega
    refine ⟨by omega, ?_⟩
    rw [hv]
    unfold symTrue
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have e1 : (3658 + (j.toNat - 1) * 1219 + e.toNat - 3658) / 1219 + 1 =
        j.toNat := by omega
    have e2 : (3658 + (j.toNat - 1) * 1219 + e.toNat - 3658) % 1219 =
        e.toNat := by omega
    rw [e1, e2]
    exact Iff.rfl
  · subst hi hc
    rw [symR_two]
    have hv : (7315 + (j - 1) * 1219 + e).natAbs =
        7315 + (j.toNat - 1) * 1219 + e.toNat := by omega
    refine ⟨by omega, ?_⟩
    rw [hv]
    unfold symTrue
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have e1 : (7315 + (j.toNat - 1) * 1219 + e.toNat - 7315) / 1219 + 1 =
        j.toNat := by omega
    have e2 : (7315 + (j.toNat - 1) * 1219 + e.toNat - 7315) % 1219 =
        e.toNat := by omega
    rw [e1, e2]
    exact Iff.rfl

theorem symP_eq (c : Nat) (j e : Int) :
    symP 4 7 3 1219 c j e = 14629 + (((c : Int) - 1) * 4 + j) * 1219 + e := by
  unfold symP symPB symR2 symR1
  omega

/-- Semantic equivalence for `P_c[j][e]` (`c ∈ [1, 20]`, `j ∈ [0, 3]`). -/
theorem p_sym (χ : Nat → Fin 3) (U c : Nat) (j e : Int) (hc1 : 1 ≤ c)
    (hc : c ≤ 20) (hj0 : 0 ≤ j) (hj : j ≤ 3) (he0 : 0 ≤ e)
    (he1 : e ≤ 1218) :
    0 < symP 4 7 3 1219 c j e ∧
      (symTrue χ U (symP 4 7 3 1219 c j e).natAbs ↔
        PTrue χ U c j.toNat e.toNat) := by
  rw [symP_eq]
  have hv : (14629 + (((c : Int) - 1) * 4 + j) * 1219 + e).natAbs =
      14629 + ((c - 1) * 4 + j.toNat) * 1219 + e.toNat := by omega
  refine ⟨by omega, ?_⟩
  rw [hv]
  unfold symTrue
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e1 : (14629 + ((c - 1) * 4 + j.toNat) * 1219 + e.toNat - 14629) /
      1219 / 4 + 1 = c := by omega
  have e2 : (14629 + ((c - 1) * 4 + j.toNat) * 1219 + e.toNat - 14629) /
      1219 % 4 = j.toNat := by omega
  have e3 : (14629 + ((c - 1) * 4 + j.toNat) * 1219 + e.toNat - 14629) %
      1219 = e.toNat := by omega
  rw [e1, e2, e3]

/-! ## Repeated-summand helper -/

theorem sumOf_rep (χ : Nat → Fin 3) (N c j σ a : Nat)
    (h : SumOf χ N c j σ) (h1 : 1 ≤ a) (hN : a ≤ N) (hc : (χ a).val = c)
    (m : Nat) : SumOf χ N c (j + m) (σ + m * a) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have st := sumOf_step χ N c _ _ a ih h1 hN hc
    have e1 : j + m + 1 = j + (m + 1) := by omega
    have e2 : σ + m * a + a = σ + (m + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [e1, e2] at st
    exact st

theorem colv (χ : Nat → Fin 3) (U : Nat) (e i : Int) (cn : Nat)
    (he0 : 0 ≤ e) (he1 : e ≤ 1218) (hi : i = (cn : Int) + 1)
    (hcn : cn ≤ 2) :
    0 < symCol e i ∧
      (symTrue χ U (symCol e i).natAbs ↔ (χ (ev U e)).val = cn) := by
  obtain ⟨p, t⟩ := col_sym χ U e i he0 he1 (by omega) (by omega)
  exact ⟨p, t.trans ⟨fun h => by omega, fun h => by omega⟩⟩

/-! ## Clauses of `F(4, 7, 30, 3)` -/

theorem k1_sym (χ : Nat → Fin 3) (U : Nat) :
    ∀ c, c ∈ symK1 1219 → Holds (symTrue χ U) c := by
  intro c hc
  unfold symK1 at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨e, he, hc⟩ := hc
  rw [mem_irange] at he
  obtain ⟨p1, t1⟩ := colv χ U e 1 0 he.1 (by omega) (by omega) (by omega)
  obtain ⟨p2, t2⟩ := colv χ U e 2 1 he.1 (by omega) (by omega) (by omega)
  obtain ⟨p3, t3⟩ := colv χ U e 3 2 he.1 (by omega) (by omega) (by omega)
  have hv := (χ (ev U e)).isLt
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with h | h | h | h <;> subst h
  · by_cases a : (χ (ev U e)).val = 0
    · exact holds_pos _ _ _ p1 (t1.mpr a)
    · by_cases b : (χ (ev U e)).val = 1
      · exact holds_tail _ _ _ (holds_pos _ _ _ p2 (t2.mpr b))
      · exact holds_tail _ _ _ (holds_tail _ _ _
          (holds_pos _ _ _ p3 (t3.mpr (by omega))))
  · by_cases a : (χ (ev U e)).val = 0
    · exact holds_tail _ _ _ (holds_neg _ _ _ p2 (fun ht => by
        have := t2.mp ht
        omega))
    · exact holds_neg _ _ _ p1 (fun ht => a (t1.mp ht))
  · by_cases a : (χ (ev U e)).val = 0
    · exact holds_tail _ _ _ (holds_neg _ _ _ p3 (fun ht => by
        have := t3.mp ht
        omega))
    · exact holds_neg _ _ _ p1 (fun ht => a (t1.mp ht))
  · by_cases a : (χ (ev U e)).val = 1
    · exact holds_tail _ _ _ (holds_neg _ _ _ p3 (fun ht => by
        have := t3.mp ht
        omega))
    · exact holds_neg _ _ _ p2 (fun ht => a (t2.mp ht))

theorem kr_sym (χ : Nat → Fin 3) (U : Nat) (hU : 31 ≤ U) (i : Int)
    (k cn : Nat) (hk : 2 ≤ k)
    (hc : ∀ e : Int, 0 ≤ e → e ≤ 1218 → 0 < symCol e i ∧
      (symTrue χ U (symCol e i).natAbs ↔ (χ (ev U e)).val = cn))
    (hr : ∀ j e : Int, 1 ≤ j → j ≤ (k : Int) - 1 → 0 ≤ e → e ≤ 1218 →
      0 < symR 4 1219 i j e ∧
        (symTrue χ U (symR 4 1219 i j e).natAbs ↔
          SumOf χ (20 * U - 1) cn j.toNat (ev U e)))
    (hg : ∀ x : Nat, 1 ≤ x → x ≤ 20 * U - 1 →
      SumOf χ (20 * U - 1) cn (k - 1) x → (χ x).val = cn → False) :
    ∀ c, c ∈ symKR 4 1219 (exPairs 20 30 (-1) 0) i k →
      Holds (symTrue χ U) c := by
  intro c hm
  unfold symKR at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    obtain ⟨hcp, hcT⟩ := hc e he.1 (by omega)
    obtain ⟨hrp, hrT⟩ := hr 1 e (Int.le_refl 1) (by omega) he.1 (by omega)
    obtain ⟨s1, s2, -⟩ := ev_spec U e hU he.1 (by omega)
    by_cases hx : (χ (ev U e)).val = cn
    · exact holds_tail _ _ _ (holds_pos _ _ _ hrp
        (hrT.mpr (sumOf_one χ _ cn _ s1 s2 hx)))
    · exact holds_neg _ _ _ hcp (fun ht => hx (hcT.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨e, f, g⟩, hp, h⟩ := h
    subst h
    obtain ⟨e0, e1, f0, f1, g0, g1, hs⟩ := pair_sym U hU 0 e f g hp
    obtain ⟨pe, te⟩ := hr ((j : Int) - 1) e (by omega) (by omega) e0 e1
    obtain ⟨pf, tf⟩ := hc f f0 f1
    obtain ⟨pg, tg⟩ := hr (j : Int) g (by omega) (by omega) g0 g1
    obtain ⟨sf1, sf2, -⟩ := ev_spec U f hU f0 f1
    have hj1 : ((j : Int) - 1).toNat = j - 1 := by omega
    have hj2 : (j : Int).toNat = j := by omega
    rw [hj1] at te
    rw [hj2] at tg
    by_cases A : SumOf χ (20 * U - 1) cn (j - 1) (ev U e)
    · by_cases B : (χ (ev U f)).val = cn
      · have st := sumOf_step χ _ cn _ _ _ A sf1 sf2 B
        have ej : j - 1 + 1 = j := by omega
        have eg : ev U e + ev U f = ev U g := by omega
        rw [ej, eg] at st
        exact holds_tail _ _ _ (holds_tail _ _ _
          (holds_pos _ _ _ pg (tg.mpr st)))
      · exact holds_tail _ _ _ (holds_neg _ _ _ pf (fun ht => B (tf.mp ht)))
    · exact holds_neg _ _ _ pe (fun ht => A (te.mp ht))
  · rw [List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    rw [mem_irange] at he
    obtain ⟨hcp, hcT⟩ := hc e he.1 (by omega)
    obtain ⟨hrp, hrT⟩ :=
      hr ((k : Int) - 1) e (by omega) (Int.le_refl _) he.1 (by omega)
    obtain ⟨s1, s2, -⟩ := ev_spec U e hU he.1 (by omega)
    have hk1 : ((k : Int) - 1).toNat = k - 1 := by omega
    rw [hk1] at hrT
    by_cases A : SumOf χ (20 * U - 1) cn (k - 1) (ev U e)
    · exact holds_tail _ _ _ (holds_neg _ _ _ hcp
        (fun ht => hg _ s1 s2 A (hcT.mp ht)))
    · exact holds_neg _ _ _ hrp (fun ht => A (hrT.mp ht))

theorem kp_sym (χ : Nat → Fin 3) (U : Nat) (hU : 31 ≤ U)
    (hg : Good (params 4 7 U) (20 * U - 1) χ) (c : Nat) (hc1 : 1 ≤ c)
    (hc : c ≤ 20) :
    ∀ cl, cl ∈ symKP 4 7 3 20 30 (-1) 1219 c → Holds (symTrue χ U) cl := by
  intro cl hm
  unfold symKP at hm
  rw [List.mem_append, List.mem_append] at hm
  rcases hm with (h | h) | h
  · rw [List.mem_singleton] at h
    subst h
    obtain ⟨e0, i0, l0, A0, B0⟩ := mem_index 0 c ⟨by omega,
      by unfold exLo; rw [ite_eq_left rfl]; omega,
      by unfold exHi; rw [ite_eq_right (by decide)]; omega⟩
    obtain ⟨e1, i1, l1, A1, B1⟩ := mem_index c (-(c : Int)) ⟨hc,
      by unfold exLo; rw [ite_eq_right (by omega)]; omega,
      by unfold exHi; split <;> omega⟩
    rw [i0, i1]
    obtain ⟨pc, tc⟩ := colv χ U e0 3 2 (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨pp, tp⟩ := p_sym χ U c 0 e1 hc1 hc (Int.le_refl 0) (by omega)
      (by omega) (by omega)
    have t0 : (e0 : Int).toNat = e0 := by omega
    have t1 : (e1 : Int).toNat = e1 := by omega
    have v0 : ev U e0 = c := by
      unfold ev memVal
      rw [t0, A0, B0]
      omega
    rw [v0] at tc
    rw [t1] at tp
    by_cases A : (χ c).val = 2
    · apply holds_tail
      apply holds_pos _ _ _ pp
      apply tp.mpr
      refine ⟨A, 0, ⟨[], rfl, fun y hy => by simp at hy, rfl⟩, ?_⟩
      have hm : (U - 1) * c + c = U * c := by
        have e : U * c = (U - 1 + 1) * c := by rw [Nat.sub_add_cancel (by omega)]
        rw [e, Nat.add_mul, Nat.one_mul]
      have hcast : ((U * c : Nat) : Int) = (c : Int) * (U : Int) := by
        rw [Int.natCast_mul, Int.mul_comm]
      have h0 : (0 : Int).toNat = 0 := rfl
      rw [h0, Nat.sub_zero, Nat.add_zero]
      unfold memVal
      rw [A1, B1]
      omega
    · exact holds_neg _ _ _ pc (fun ht => A (tc.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨⟨x, y, z⟩, hp, h⟩ := h
    subst h
    obtain ⟨x0, x1, y0, y1, z0, z1, hs⟩ := pair_sym U hU c x y z hp
    obtain ⟨px, tx⟩ := p_sym χ U c ((j : Int) - 1) x hc1 hc (by omega)
      (by omega) x0 x1
    obtain ⟨py, ty⟩ := colv χ U y 3 2 y0 y1 (by omega) (by omega)
    obtain ⟨pz, tz⟩ := p_sym χ U c (j : Int) z hc1 hc (by omega) (by omega)
      z0 z1
    obtain ⟨sy1, sy2, -⟩ := ev_spec U y hU y0 y1
    have hj1 : ((j : Int) - 1).toNat = j - 1 := by omega
    have hj2 : (j : Int).toNat = j := by omega
    rw [hj1] at tx
    rw [hj2] at tz
    by_cases A : PTrue χ U c (j - 1) x.toNat
    · by_cases B : (χ (ev U y)).val = 2
      · obtain ⟨hc3, σ, hσ, hx⟩ := A
        have hx' : ev U x = (U - 1 - (j - 1)) * c + σ := hx
        have st := sumOf_step χ _ 2 _ _ _ hσ sy1 sy2 B
        have ej : j - 1 + 1 = j := by omega
        rw [ej] at st
        have hm : (U - 1 - (j - 1)) * c = (U - 1 - j) * c + c := by
          rw [show U - 1 - (j - 1) = (U - 1 - j) + 1 by omega, Nat.add_mul,
            Nat.one_mul]
        have hz : ev U z = (U - 1 - j) * c + (σ + ev U y) := by omega
        exact holds_tail _ _ _ (holds_tail _ _ _
          (holds_pos _ _ _ pz (tz.mpr ⟨hc3, σ + ev U y, st, hz⟩)))
      · exact holds_tail _ _ _ (holds_neg _ _ _ py (fun ht => B (ty.mp ht)))
    · exact holds_neg _ _ _ px (fun ht => A (tx.mp ht))
  · rw [List.mem_flatMap] at h
    obtain ⟨j, hj, h⟩ := h
    rw [mem_nrange] at hj
    rw [List.mem_map] at h
    obtain ⟨x, hx, h⟩ := h
    subst h
    rw [mem_irange] at hx
    obtain ⟨px, tx⟩ := p_sym χ U c (j : Int) x hc1 hc (by omega) (by omega)
      hx.1 (by omega)
    obtain ⟨pc, tc⟩ := colv χ U x 3 2 hx.1 (by omega) (by omega) (by omega)
    obtain ⟨s1, s2, -⟩ := ev_spec U x hU hx.1 (by omega)
    have hj2 : (j : Int).toNat = j := by omega
    rw [hj2] at tx
    by_cases A : PTrue χ U c j x.toNat
    · by_cases B : (χ (ev U x)).val = 2
      · exfalso
        obtain ⟨hc3, σ, hσ, hxv⟩ := A
        have hxv' : ev U x = (U - 1 - j) * c + σ := hxv
        have hr := sumOf_rep χ (20 * U - 1) 2 j σ c hσ hc1 (by omega) hc3
          (U - 1 - j)
        have ej : j + (U - 1 - j) = U - 1 := by omega
        have ev' : σ + (U - 1 - j) * c = ev U x := by omega
        rw [ej, ev'] at hr
        exact sumOf_good χ _ (params 4 7 U) hg 2 _ hr s1 s2 B
      · exact holds_tail _ _ _ (holds_neg _ _ _ pc (fun ht => B (tc.mp ht)))
    · exact holds_neg _ _ _ px (fun ht => A (tx.mp ht))

/-! ## Symbolic model theorem -/

/-- Unfolded clause structure of `encF ()` (`F(4, 7, 30, 3)` with 1,219 expressions). -/
theorem encF_eq : encF () =
    symK1 1219 ++ symKR 4 1219 (exPairs 20 30 (-1) 0) 1 4 ++
      symKR 4 1219 (exPairs 20 30 (-1) 0) 2 7 ++
      (nrange 1 20).flatMap
        (fun (c : Nat) => symKP 4 7 3 20 30 (-1) 1219 c) := by
  rfl

/-- For every `U ≥ 31`, any good 3-colouring of `[1, 20U - 1]` satisfies `encF ()`. -/
theorem model_of_good_F (U : Nat) (hU : 31 ≤ U) (χ : Nat → Fin 3)
    (hg : Good (params 4 7 U) (20 * U - 1) χ) : Satisfiable (encF ()) := by
  rw [encF_eq]
  apply sat_of_holds _ (symTrue χ U)
  intro c hc
  rw [List.mem_append, List.mem_append, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact k1_sym χ U c hc
  · exact kr_sym χ U hU 1 4 0 (by omega)
      (fun e a b => colv χ U e 1 0 a b (by omega) (by omega))
      (fun j e a b d f => r_sym χ U 1 j e 0 (Or.inl ⟨rfl, rfl, by omega⟩)
        a d f)
      (fun x a b s hx => sumOf_good χ _ (params 4 7 U) hg 0 x s a b hx)
      c hc
  · exact kr_sym χ U hU 2 7 1 (by omega)
      (fun e a b => colv χ U e 2 1 a b (by omega) (by omega))
      (fun j e a b d f => r_sym χ U 2 j e 1 (Or.inr ⟨rfl, rfl, by omega⟩)
        a d f)
      (fun x a b s hx => sumOf_good χ _ (params 4 7 U) hg 1 x s a b hx)
      c hc
  · rw [List.mem_flatMap] at hc
    obtain ⟨c', hc', hc⟩ := hc
    rw [mem_nrange] at hc'
    exact kp_sym χ U hU hg c' hc'.1 hc'.2 c hc

/-- If `encF ()` is unsatisfiable, no `[1, 20U - 1]` with `U ≥ 31` has a good colouring. -/
theorem none_of_unsat_F (U : Nat) (hU : 31 ≤ U)
    (h : ¬ Satisfiable (encF ())) :
    ¬ ∃ χ, Good (params 4 7 U) (20 * U - 1) χ :=
  fun ⟨χ, hg⟩ => h (model_of_good_F U hU χ hg)

end SchurT2
