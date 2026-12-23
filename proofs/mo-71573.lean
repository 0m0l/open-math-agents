import OMAStatements.S_mo_71573
import Mathlib

namespace OMA.MO71573

open OMA.S_mo_71573

open OMA.S_mo_71573

theorem ktri (K : OrderedField) (a b : K.F) : K.lt a b ∨ a = b ∨ K.lt b a := by
  cases h : K.cmp a b with
  | lt => exact Or.inl ((K.cmp_lt a b).mp h)
  | eq => exact Or.inr (Or.inl ((K.cmp_eq a b).mp h))
  | gt => exact Or.inr (Or.inr ((K.cmp_gt a b).mp h))

noncomputable def kinv (K : OrderedField) (a : K.F) : K.F :=
  open Classical in if a = K.zero then K.zero else K.inv a

noncomputable instance instFieldK (K : OrderedField) : Field K.F :=
  @Field.ofMinimalAxioms K.F ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨kinv K⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add
    (fun a => (K.add_comm (K.neg a) a).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul
    (fun a (ha : a ≠ K.zero) => by
      show K.mul a (kinv K a) = K.one
      unfold kinv
      rw [if_neg ha]
      exact K.mul_inv a ha)
    (by
      show kinv K K.zero = K.zero
      unfold kinv
      rw [if_pos rfl])
    K.left_distrib ⟨K.zero, K.one, K.zero_ne_one⟩

noncomputable instance instLinK (K : OrderedField) : LinearOrder K.F where
  le a b := K.lt a b ∨ a = b
  lt a b := K.lt a b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · rcases hbc with h' | rfl
      · exact Or.inl (K.lt_trans a b c h h')
      · exact Or.inl h
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact K.lt_irrefl a (K.lt_trans a b a h h')
      · exact K.lt_irrefl _ h
    · rintro ⟨h | rfl, hn⟩
      · exact h
      · exact absurd (Or.inr rfl) hn
  le_antisymm a b hab hba := by
    rcases hab with h | rfl
    · rcases hba with h' | h'
      · exact absurd (K.lt_trans a b a h h') (K.lt_irrefl a)
      · exact h'.symm
    · rfl
  le_total a b := by
    rcases ktri K a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

instance instOAM (K : OrderedField) : IsOrderedAddMonoid K.F where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · have h1 : K.lt (K.add c a) (K.add c b) := K.add_lt_add_left a b c h
      rw [K.add_comm c a, K.add_comm c b] at h1
      exact Or.inl h1
    · exact Or.inr rfl

instance instZLO (K : OrderedField) : ZeroLEOneClass K.F where
  zero_le_one := by
    rcases ktri K K.zero K.one with h | h | h
    · exact Or.inl h
    · exact absurd h K.zero_ne_one
    · have h1 := K.add_lt_add_left K.one K.zero (K.neg K.one) h
      have e1 : K.add (K.neg K.one) K.one = K.zero := by
        rw [K.add_comm]
        exact K.add_neg K.one
      have e2 : K.add (K.neg K.one) K.zero = K.neg K.one := by
        rw [K.add_comm]
        exact K.zero_add _
      rw [e1, e2] at h1
      have h2 := K.mul_pos _ _ h1 h1
      have e3 : K.mul (K.neg K.one) (K.neg K.one) = K.one := by
        show (-1 : K.F) * (-1) = 1
        ring
      rw [e3] at h2
      exact absurd (K.lt_trans _ _ _ h h2) (K.lt_irrefl _)

instance instSOR (K : OrderedField) : IsStrictOrderedRing K.F :=
  IsStrictOrderedRing.of_mul_pos K.mul_pos

theorem sos_nonneg (K : OrderedField) :
    ∀ s : K.F, SumOfSquares K.zero K.add K.mul s → 0 ≤ s := by
  intro s h
  induction h with
  | zero => exact le_refl (0 : K.F)
  | add_sq s x _ ih => exact add_nonneg ih (mul_self_nonneg x)

theorem real_K (K : OrderedField) : IsFormallyReal K.zero K.one K.add K.neg K.mul := by
  intro h
  have h1 : (0 : K.F) ≤ -1 := sos_nonneg K _ h
  linarith

theorem qe_ext (K : OrderedField) (d : K.F) (x y : QuadExt K d) (h1 : x.1 = y.1)
    (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

def qj (K : OrderedField) (d : K.F) : QuadExt K d := (K.zero, K.one)

theorem qj1 (K : OrderedField) (d : K.F) : (qj K d).1 = 0 := rfl
theorem qj2 (K : OrderedField) (d : K.F) : (qj K d).2 = 1 := rfl
theorem add1 (K : OrderedField) (d : K.F) (x y : QuadExt K d) :
    (qeAdd K d x y).1 = x.1 + y.1 := rfl
theorem add2 (K : OrderedField) (d : K.F) (x y : QuadExt K d) :
    (qeAdd K d x y).2 = x.2 + y.2 := rfl
theorem mul1 (K : OrderedField) (d : K.F) (x y : QuadExt K d) :
    (qeMul K d x y).1 = x.1 * y.1 + x.2 * y.2 * d := rfl
theorem mul2 (K : OrderedField) (d : K.F) (x y : QuadExt K d) :
    (qeMul K d x y).2 = x.1 * y.2 + x.2 * y.1 := rfl
theorem neg1 (K : OrderedField) (d : K.F) (x : QuadExt K d) : (qeNeg K d x).1 = -x.1 := rfl
theorem neg2 (K : OrderedField) (d : K.F) (x : QuadExt K d) : (qeNeg K d x).2 = -x.2 := rfl
theorem zero1 (K : OrderedField) (d : K.F) : (qeZero K d).1 = 0 := rfl
theorem zero2 (K : OrderedField) (d : K.F) : (qeZero K d).2 = 0 := rfl
theorem one1 (K : OrderedField) (d : K.F) : (qeOne K d).1 = 1 := rfl
theorem one2 (K : OrderedField) (d : K.F) : (qeOne K d).2 = 0 := rfl
theorem emb1 (K : OrderedField) (d a : K.F) : (qeEmbed K d a).1 = a := rfl
theorem emb2 (K : OrderedField) (d a : K.F) : (qeEmbed K d a).2 = 0 := rfl
theorem conj1 (K : OrderedField) (d : K.F) (x : QuadExt K d) : (qeConj K d x).1 = x.1 := rfl
theorem conj2 (K : OrderedField) (d : K.F) (x : QuadExt K d) : (qeConj K d x).2 = -x.2 := rfl

theorem quad_field (K : OrderedField) (d : K.F) (hd : IsNonSquare K d) : IsQuadField K d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine qe_ext K d _ _ ?_ ?_
    · simp only [add1]
      ring
    · simp only [add2]
      ring
  · intro x y
    refine qe_ext K d _ _ ?_ ?_
    · simp only [add1]
      ring
    · simp only [add2]
      ring
  · intro x
    refine qe_ext K d _ _ ?_ ?_
    · simp only [add1, zero1]
      ring
    · simp only [add2, zero2]
      ring
  · intro x
    refine qe_ext K d _ _ ?_ ?_
    · simp only [add1, neg1, zero1]
      ring
    · simp only [add2, neg2, zero2]
      ring
  · intro x y z
    refine qe_ext K d _ _ ?_ ?_
    · simp only [mul1, mul2]
      ring
    · simp only [mul1, mul2]
      ring
  · intro x y
    refine qe_ext K d _ _ ?_ ?_
    · simp only [mul1]
      ring
    · simp only [mul2]
      ring
  · intro x
    refine qe_ext K d _ _ ?_ ?_
    · simp only [mul1, one1, one2]
      ring
    · simp only [mul2, one1, one2]
      ring
  · intro x y z
    refine qe_ext K d _ _ ?_ ?_
    · simp only [mul1, add1, add2]
      ring
    · simp only [mul2, add1, add2]
      ring
  · intro h
    have h1 : (qeZero K d).1 = (qeOne K d).1 := congrArg Prod.fst h
    rw [zero1, one1] at h1
    exact zero_ne_one h1
  · intro x hx
    have hN : x.1 * x.1 - x.2 * x.2 * d ≠ 0 := by
      intro hN
      by_cases h2 : x.2 = 0
      · have h1 : x.1 = 0 := by
          have h3 : x.1 * x.1 = 0 := by
            rw [h2] at hN
            linear_combination hN
          exact mul_self_eq_zero.mp h3
        exact hx (qe_ext K d _ _ h1 h2)
      · apply hd (x.1 / x.2)
        show x.1 / x.2 * (x.1 / x.2) = d
        field_simp
        linear_combination hN
    have key : ∀ a b N : K.F, N ≠ 0 → a * a - b * b * d = N →
        a * (a / N) + b * (-b / N) * d = 1 ∧ a * (-b / N) + b * (a / N) = 0 := by
      intro a b N hN0 hNe
      constructor
      · have h3 : a * (a / N) + b * (-b / N) * d = (a * a - b * b * d) / N := by ring
        rw [h3, hNe]
        exact div_self hN0
      · ring
    exact ⟨(x.1 / (x.1 * x.1 - x.2 * x.2 * d), -x.2 / (x.1 * x.1 - x.2 * x.2 * d)),
      qe_ext K d _ _ (key x.1 x.2 _ hN rfl).1 (key x.1 x.2 _ hN rfl).2⟩

theorem conj_aut (K : OrderedField) (d : K.F) : IsQuadKAut K d (qeConj K d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine qe_ext K d _ _ rfl ?_
    simp only [conj2, one2]
    ring
  · intro x y
    refine qe_ext K d _ _ rfl ?_
    simp only [conj2, add2]
    ring
  · intro x y
    refine qe_ext K d _ _ ?_ ?_
    · simp only [conj1, conj2, mul1]
      ring
    · simp only [conj1, conj2, mul2]
      ring
  · intro a
    refine qe_ext K d _ _ rfl ?_
    simp only [conj2, emb2]
    ring

theorem conj_conj (K : OrderedField) (d : K.F) (x : QuadExt K d) :
    qeConj K d (qeConj K d x) = x := by
  refine qe_ext K d _ _ rfl ?_
  simp only [conj2]
  ring

theorem conj_ne (K : OrderedField) (d : K.F) : ∃ x : QuadExt K d, qeConj K d x ≠ x := by
  refine ⟨qj K d, ?_⟩
  intro h
  have h2 : (-1 : K.F) = 1 := congrArg Prod.snd h
  linarith

theorem conj_fix (K : OrderedField) (d : K.F) (x : QuadExt K d) :
    qeConj K d x = x ↔ x.2 = K.zero := by
  constructor
  · intro h
    have h2 : -x.2 = x.2 := congrArg Prod.snd h
    show x.2 = 0
    linarith
  · intro h
    have h' : x.2 = 0 := h
    refine qe_ext K d _ _ rfl ?_
    rw [conj2, h']
    ring

theorem aut_class (K : OrderedField) (d : K.F) (hd : IsNonSquare K d)
    (σ : QuadExt K d → QuadExt K d) (hσ : IsQuadKAut K d σ) :
    (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x) := by
  obtain ⟨_, hadd, hmul, hemb⟩ := hσ
  have hj : qeMul K d (qj K d) (qj K d) = qeEmbed K d d := by
    refine qe_ext K d _ _ ?_ ?_
    · simp only [mul1, qj1, qj2, emb1]
      ring
    · simp only [mul2, qj1, qj2, emb2]
      ring
  have key : ∀ x : QuadExt K d, σ x =
      qeAdd K d (qeEmbed K d x.1) (qeMul K d (qeEmbed K d x.2) (σ (qj K d))) := by
    intro x
    have hx : x = qeAdd K d (qeEmbed K d x.1) (qeMul K d (qeEmbed K d x.2) (qj K d)) := by
      refine qe_ext K d _ _ ?_ ?_
      · simp only [add1, emb1, mul1, emb2, qj1, qj2]
        ring
      · simp only [add2, emb2, mul2, emb1, qj1, qj2]
        ring
    calc σ x = σ (qeAdd K d (qeEmbed K d x.1) (qeMul K d (qeEmbed K d x.2) (qj K d))) :=
          congrArg σ hx
      _ = _ := by rw [hadd, hmul, hemb, hemb]
  have hs := hmul (qj K d) (qj K d)
  rw [hj, hemb] at hs
  generalize σ (qj K d) = w at hs key
  have e1 : d = w.1 * w.1 + w.2 * w.2 * d := congrArg Prod.fst hs
  have e2 : (0 : K.F) = w.1 * w.2 + w.2 * w.1 := congrArg Prod.snd hs
  have hpq : w.1 * w.2 = 0 := by linarith
  have hd0 : d ≠ 0 := by
    intro h0
    apply hd 0
    show (0 : K.F) * 0 = d
    rw [h0]
    ring
  rcases mul_eq_zero.mp hpq with hp | hq
  · have h3 : (w.2 * w.2 - 1) * d = 0 := by
      linear_combination (-1 : K.F) * e1 - w.1 * hp
    have h4 : w.2 * w.2 - 1 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h hd0
    have h5 : (w.2 - 1) * (w.2 + 1) = 0 := by
      linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · left
      intro x
      rw [key x]
      refine qe_ext K d _ _ ?_ ?_
      · simp only [add1, emb1, mul1, emb2]
        linear_combination x.2 * hp
      · simp only [add2, emb2, mul2, emb1]
        linear_combination x.2 * h6
    · right
      intro x
      rw [key x]
      refine qe_ext K d _ _ ?_ ?_
      · simp only [add1, emb1, mul1, emb2, conj1]
        linear_combination x.2 * hp
      · simp only [add2, emb2, mul2, emb1, conj2]
        linear_combination x.2 * h6
  · exfalso
    apply hd w.1
    show w.1 * w.1 = d
    linear_combination (-1 : K.F) * e1 - w.2 * d * hq

theorem nonsq_of_neg (K : OrderedField) (d : K.F) (h : K.lt d K.zero) : IsNonSquare K d := by
  intro a ha
  have h1 : a * a = d := ha
  have h2 : d < 0 := h
  linarith [mul_self_nonneg a]

theorem neg_sq_lt (K : OrderedField) (u : K.F) :
    K.lt (K.neg (K.add (K.mul u u) K.one)) K.zero := by
  show -(u * u + 1) < (0 : K.F)
  linarith [mul_self_nonneg u]

theorem not_real (K : OrderedField) (d u : K.F)
    (hd : K.add (K.add (K.mul u u) K.one) d = K.zero) :
    ¬ IsFormallyReal (qeZero K d) (qeOne K d) (qeAdd K d) (qeNeg K d) (qeMul K d) := by
  intro h
  apply h
  have hd' : u * u + 1 + d = 0 := hd
  have e : qeNeg K d (qeOne K d) = qeAdd K d (qeAdd K d (qeZero K d)
      (qeMul K d (qeEmbed K d u) (qeEmbed K d u))) (qeMul K d (qj K d) (qj K d)) := by
    refine qe_ext K d _ _ ?_ ?_
    · simp only [neg1, one1, add1, zero1, mul1, emb1, emb2, qj1, qj2]
      linear_combination (-1 : K.F) * hd'
    · simp only [neg2, one2, add2, zero2, mul2, emb1, emb2, qj1, qj2]
      ring
  rw [e]
  exact SumOfSquares.add_sq _ _ (SumOfSquares.add_sq _ _ SumOfSquares.zero)

theorem qe_sos_nonneg (K : OrderedField) (d : K.F) (hd : K.lt K.zero d) :
    ∀ s : QuadExt K d, SumOfSquares (qeZero K d) (qeAdd K d) (qeMul K d) s →
      (0 : K.F) ≤ s.1 := by
  intro s h
  have hd' : (0 : K.F) < d := hd
  induction h with
  | zero => exact le_refl (0 : K.F)
  | add_sq s x _ ih =>
    rw [add1, mul1]
    exact add_nonneg ih (add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _) hd'.le))

theorem qe_real (K : OrderedField) (d : K.F) (hd : K.lt K.zero d) :
    IsFormallyReal (qeZero K d) (qeOne K d) (qeAdd K d) (qeNeg K d) (qeMul K d) := by
  intro h
  have h1 : (0 : K.F) ≤ -1 := qe_sos_nonneg K d hd _ h
  linarith

theorem f_fact1 (F : OrderedField) (x y : F.F) :
    F.add (F.mul y y) (F.add (F.mul x x) F.one) ≠ F.zero := by
  intro h
  have h' : y * y + (x * x + 1) = 0 := h
  linarith [mul_self_nonneg x, mul_self_nonneg y]

theorem f_fact2 (F : OrderedField) (x : F.F) (hx : F.lt x F.zero) (y : F.F) : F.mul y y ≠ x :=
  nonsq_of_neg F x hx y

theorem f_fact3 (F : OrderedField) (y : F.F) : F.mul y y = F.zero ↔ y = F.zero := by
  show y * y = 0 ↔ y = 0
  exact mul_self_eq_zero

theorem f_fact4 (F : OrderedField) (s : F.F) (hs : F.lt F.zero s) :
    s ≠ F.neg s ∧ (∀ y : F.F, F.mul y y = F.mul s s ↔ y = s ∨ y = F.neg s) := by
  have hs' : (0 : F.F) < s := hs
  constructor
  · intro h
    have h' : s = -s := h
    linarith
  · intro y
    show y * y = s * s ↔ y = s ∨ y = -s
    exact mul_self_eq_mul_self_iff

def ofField (α : Type) [Field α] [LinearOrder α] [IsStrictOrderedRing α] : OrderedField where
  F := α
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b
  inv a := a⁻¹
  lt a b := a < b
  cmp a b := compare a b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv _ ha := mul_inv_cancel₀ ha
  lt_irrefl := lt_irrefl
  lt_trans _ _ _ := lt_trans
  add_lt_add_left _ _ c h := (add_lt_add_iff_left c).mpr h
  mul_pos _ _ := mul_pos
  cmp_lt _ _ := compare_lt_iff_lt
  cmp_eq _ _ := compare_eq_iff_eq
  cmp_gt _ _ := compare_gt_iff_gt

theorem hl_C_lt (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b : R)
    (h : a < b) :
    (toLex (HahnSeries.C a) : Lex (HahnSeries ℤ R)) < toLex (HahnSeries.C b) := by
  rw [HahnSeries.lt_iff]
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    rw [ofLex_toLex, ofLex_toLex, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne hj.ne, HahnSeries.coeff_single_of_ne hj.ne]
  · rw [ofLex_toLex, ofLex_toLex, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    exact h

theorem hl_t_pos (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (0 : Lex (HahnSeries ℤ R)) < toLex (HahnSeries.single 1 1) := by
  rw [← HahnSeries.leadingCoeff_pos_iff, ofLex_toLex, HahnSeries.leadingCoeff_of_single]
  exact zero_lt_one

theorem hl_t_nonsq (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : Lex (HahnSeries ℤ R)) : a * a ≠ toLex (HahnSeries.single 1 1) := by
  intro h
  have h1 : ofLex a * ofLex a = HahnSeries.single (1 : ℤ) (1 : R) := congrArg ofLex h
  have ha : ofLex a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact HahnSeries.single_ne_zero one_ne_zero h1.symm
  have h2 := HahnSeries.order_mul ha ha
  rw [h1, HahnSeries.order_single one_ne_zero] at h2
  omega

theorem hl_step (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R)
    (q : Lex (HahnSeries ℤ R)) (n : ℤ) (hn : n < 0) (hq : (ofLex q).coeff (n - 1) = 0) :
    (ofLex (toLex (HahnSeries.C c) +
      toLex (HahnSeries.single (1 : ℤ) (1 : R)) * q)).coeff n = 0 := by
  have h3 : (HahnSeries.single (1 : ℤ) (1 : R) * ofLex q).coeff ((n - 1) + 1) =
      1 * (ofLex q).coeff (n - 1) :=
    HahnSeries.coeff_single_mul_add
  rw [sub_add_cancel, hq, mul_zero] at h3
  rw [ofLex_add, ofLex_mul, ofLex_toLex, ofLex_toLex, HahnSeries.coeff_add,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne, zero_add]
  exact h3

theorem hl_root (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R)
    (q : Lex (HahnSeries ℤ R)) (hq : (ofLex q).coeff (-1) = 0)
    (h : toLex (HahnSeries.C c) + toLex (HahnSeries.single (1 : ℤ) (1 : R)) * q = 0) :
    c = 0 ∧ q = 0 := by
  have h3 : (HahnSeries.single (1 : ℤ) (1 : R) * ofLex q).coeff ((-1) + 1) =
      1 * (ofLex q).coeff (-1) :=
    HahnSeries.coeff_single_mul_add
  rw [hq, mul_zero, neg_add_cancel] at h3
  have h0 : (ofLex (toLex (HahnSeries.C c) +
      toLex (HahnSeries.single (1 : ℤ) (1 : R)) * q)).coeff 0 = 0 := by
    rw [h]
    exact HahnSeries.coeff_zero
  rw [ofLex_add, ofLex_mul, ofLex_toLex, ofLex_toLex, HahnSeries.coeff_add,
    HahnSeries.C_apply, HahnSeries.coeff_single_same, h3, add_zero] at h0
  refine ⟨h0, ?_⟩
  rw [h0, map_zero, toLex_zero, zero_add] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 (hl_t_pos R).ne'
  · exact h1

abbrev HL (F : OrderedField) : Type := Lex (HahnSeries ℤ F.F)

noncomputable def iota (F : OrderedField) : F.F → (ofField (HL F)).F :=
  fun a => (toLex (HahnSeries.C a : HahnSeries ℤ F.F) : HL F)

noncomputable def tt (F : OrderedField) : (ofField (HL F)).F :=
  (toLex (HahnSeries.single (1 : ℤ) (1 : F.F)) : HL F)

theorem pe_coeff (F : OrderedField) : ∀ (p : List F.F) (n : ℤ), n < 0 →
    (ofLex (polyEvalAt F (ofField (HL F)) (iota F) (tt F) p : HL F)).coeff n = 0 := by
  intro p
  induction p with
  | nil =>
    intro n _
    exact HahnSeries.coeff_zero
  | cons c cs ih =>
    intro n hn
    exact hl_step F.F c (polyEvalAt F (ofField (HL F)) (iota F) (tt F) cs) n hn
      (ih (n - 1) (by omega))

theorem transc (F : OrderedField) : IsTranscendental F (ofField (HL F)) (iota F) (tt F) := by
  intro p
  induction p with
  | nil =>
    intro _
    exact trivial
  | cons c cs ih =>
    intro h
    have h2 := hl_root F.F c (polyEvalAt F (ofField (HL F)) (iota F) (tt F) cs)
      (pe_coeff F cs (-1) (by omega)) h
    exact And.intro h2.1 (ih h2.2)

theorem emb (F : OrderedField) : IsOrderedFieldEmbedding F (ofField (HL F)) (iota F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (toLex (HahnSeries.C (0 : F.F)) : HL F) = 0
    rw [map_zero, toLex_zero]
  · show (toLex (HahnSeries.C (1 : F.F)) : HL F) = 1
    rw [map_one, toLex_one]
  · intro a b
    show (toLex (HahnSeries.C (a + b)) : HL F) = toLex (HahnSeries.C a) + toLex (HahnSeries.C b)
    rw [map_add, toLex_add]
  · intro a b
    show (toLex (HahnSeries.C (a * b)) : HL F) = toLex (HahnSeries.C a) * toLex (HahnSeries.C b)
    rw [map_mul, toLex_mul]
  · intro a b h
    exact hl_C_lt F.F a b h

theorem main' : 
    Nonempty OrderedField ∧
    (∀ K : OrderedField, IsFormallyReal K.zero K.one K.add K.neg K.mul) ∧
    (∀ (K : OrderedField) (d : K.F), IsNonSquare K d →
      IsQuadField K d ∧
      IsQuadKAut K d (qeConj K d) ∧
      (∀ x, qeConj K d (qeConj K d x) = x) ∧
      (∃ x, qeConj K d x ≠ x) ∧
      (∀ x, qeConj K d x = x ↔ x.2 = K.zero) ∧
      (∀ σ, IsQuadKAut K d σ → (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x))) ∧
    (∀ K : OrderedField,
      IsNonSquare K (K.neg K.one) ∧
      ¬ IsFormallyReal (qeZero K (K.neg K.one)) (qeOne K (K.neg K.one))
          (qeAdd K (K.neg K.one)) (qeNeg K (K.neg K.one)) (qeMul K (K.neg K.one))) ∧
    (∀ F : OrderedField,
      ∃ (K : OrderedField) (ι : F.F → K.F) (t : K.F),
        IsOrderedFieldEmbedding F K ι ∧
        IsTranscendental F K ι t ∧
        (let dNeg := K.neg (K.add (K.mul t t) K.one)
         IsNonSquare K dNeg ∧
         ¬ IsFormallyReal (qeZero K dNeg) (qeOne K dNeg)
             (qeAdd K dNeg) (qeNeg K dNeg) (qeMul K dNeg) ∧
         (∀ x y : F.F, F.add (F.mul y y) (F.add (F.mul x x) F.one) ≠ F.zero)) ∧
        (IsNonSquare K t ∧
         IsFormallyReal (qeZero K t) (qeOne K t) (qeAdd K t) (qeNeg K t) (qeMul K t) ∧
         (∀ x : F.F, F.lt x F.zero → ∀ y : F.F, F.mul y y ≠ x) ∧
         (∀ y : F.F, F.mul y y = F.zero ↔ y = F.zero) ∧
         (∀ s : F.F, F.lt F.zero s →
           s ≠ F.neg s ∧
           (∀ y : F.F, F.mul y y = F.mul s s ↔ y = s ∨ y = F.neg s))))
    := by
  refine ⟨⟨ofField ℚ⟩, real_K, ?_, ?_, ?_⟩
  · intro K d hd
    exact ⟨quad_field K d hd, conj_aut K d, conj_conj K d, conj_ne K d, conj_fix K d,
      aut_class K d hd⟩
  · intro K
    refine ⟨nonsq_of_neg K _ ?_, not_real K _ K.zero ?_⟩
    · show (-1 : K.F) < 0
      linarith
    · show (0 : K.F) * 0 + 1 + -1 = 0
      ring
  · intro F
    refine ⟨ofField (HL F), iota F, tt F, emb F, transc F, ?_, ?_⟩
    · exact ⟨nonsq_of_neg _ _ (neg_sq_lt (ofField (HL F)) (tt F)),
        not_real _ _ (tt F) ((ofField (HL F)).add_neg _), f_fact1 F⟩
    · exact ⟨hl_t_nonsq F.F, qe_real _ _ (hl_t_pos F.F), f_fact2 F, f_fact3 F, f_fact4 F⟩

end OMA.MO71573

theorem OMA.solution : type_of% @OMA.S_mo_71573.main := by
  exact OMA.MO71573.main'
