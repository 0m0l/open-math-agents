import OMAStatements.S_mo_487359
import Mathlib

open OMA.S_mo_487359
open Matrix
open scoped commutatorElement

namespace SL2Proof

private def E12 {F : Type*} [Field F] (b : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

private def E21 {F : Type*} [Field F] (b : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 0; b, 1], by simp [Matrix.det_fin_two]⟩

private def D {F : Type*} [Field F] (a : Fˣ) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![(a : F), 0; 0, (a⁻¹ : Fˣ)], by simp [Matrix.det_fin_two]⟩

private lemma sl2_ext {F : Type*} [Field F] {A B : SpecialLinearGroup (Fin 2) F}
    (h00 : A.1 0 0 = B.1 0 0) (h01 : A.1 0 1 = B.1 0 1)
    (h10 : A.1 1 0 = B.1 1 0) (h11 : A.1 1 1 = B.1 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma sl2_mul_val {F : Type*} [CommRing F] (A B : SpecialLinearGroup (Fin 2) F)
    (i j : Fin 2) : (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  change (A.1 * B.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_mul_coe_val {F : Type*} [CommRing F] (A B : SpecialLinearGroup (Fin 2) F)
    (i j : Fin 2) : ((A * B : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      (A : Matrix (Fin 2) (Fin 2) F) i 0 * (B : Matrix (Fin 2) (Fin 2) F) 0 j +
      (A : Matrix (Fin 2) (Fin 2) F) i 1 * (B : Matrix (Fin 2) (Fin 2) F) 1 j := by
  change (A.1 * B.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl2_one_val {F : Type*} [CommRing F] (i j : Fin 2) :
    (1 : SpecialLinearGroup (Fin 2) F).1 i j = (1 : Matrix (Fin 2) (Fin 2) F) i j := rfl

private lemma E12_inv {F : Type*} [Field F] (b : F) : (E12 b)⁻¹ = E12 (-b) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;> (rw [sl2_mul_coe_val]; simp [E12])

private lemma E21_inv {F : Type*} [Field F] (b : F) : (E21 b)⁻¹ = E21 (-b) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;> (rw [sl2_mul_coe_val]; simp [E21])

private lemma D_inv {F : Type*} [Field F] (a : Fˣ) : (D a)⁻¹ = D a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;> (rw [sl2_mul_coe_val]; simp [D])

private lemma sl2_coe_inv {F : Type*} [Field F] (M : SpecialLinearGroup (Fin 2) F) :
    M⁻¹.1 = !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0] := by
  have hd : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have := M.2; rwa [Matrix.det_fin_two] at this
  let N : SpecialLinearGroup (Fin 2) F :=
    ⟨!![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0], by
      simp [Matrix.det_fin_two]; linear_combination hd⟩
  have hmul : M * N = 1 := by
    apply sl2_ext
    · rw [sl2_mul_coe_val]; simp [N]; linear_combination hd
    · rw [sl2_mul_coe_val]; simp [N]; ring
    · rw [sl2_mul_coe_val]; simp [N]; ring
    · rw [sl2_mul_coe_val]; simp [N]; linear_combination hd
  have hinv : M⁻¹ = N := inv_eq_of_mul_eq_one_right hmul
  exact congrArg Subtype.val hinv

private lemma comm_D_E12 {F : Type*} [Field F] (a : Fˣ) (c : F) :
    ⁅D a, E12 c⁆ = E12 (((a : F) ^ 2 - 1) * c) := by
  rw [commutatorElement_def, D_inv, E12_inv]
  have ha : (a : F) ≠ 0 := a.ne_zero
  apply sl2_ext
  · simp only [sl2_mul_coe_val]; simp [D, E12]
  · simp only [sl2_mul_coe_val]; simp [D, E12]; field_simp; ring
  · simp only [sl2_mul_coe_val]; simp [D, E12]
  · simp only [sl2_mul_coe_val]; simp [D, E12]

private lemma comm_D_E21 {F : Type*} [Field F] (a : Fˣ) (c : F) :
    ⁅D a⁻¹, E21 c⁆ = E21 (((a : F) ^ 2 - 1) * c) := by
  rw [commutatorElement_def, D_inv, inv_inv, E21_inv]
  have ha : (a : F) ≠ 0 := a.ne_zero
  apply sl2_ext
  · simp only [sl2_mul_coe_val]; simp [D, E21]
  · simp only [sl2_mul_coe_val]; simp [D, E21]
  · simp only [sl2_mul_coe_val]; simp [D, E21]; field_simp; ring
  · simp only [sl2_mul_coe_val]; simp [D, E21]

private lemma exists_unit_sq_ne_one {F : Type*} [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) : ∃ a : Fˣ, (a : F) ^ 2 ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1, -1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · have hx2 : x ^ 2 = 1 := h (Units.mk0 x hx)
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hx2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · have : x = -1 := by linear_combination h2
        simp [this]
  have hle : Fintype.card F ≤ ({0, 1, -1} : Finset F).card := by
    simpa using Finset.card_le_card hsub
  have h3 : ({0, 1, -1} : Finset F).card ≤ 3 := by
    calc ({0, 1, -1} : Finset F).card
        ≤ ({1, -1} : Finset F).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-1} : Finset F).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  omega

private lemma E12_mem_comm {F : Type*} [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) (b : F) :
    E12 b ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  obtain ⟨a, ha⟩ := exists_unit_sq_ne_one hcard
  have hne : (a : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha
  have heq : E12 b = ⁅D a, E12 (b / ((a : F) ^ 2 - 1))⁆ := by
    rw [comm_D_E12, mul_div_cancel₀ _ hne]
  rw [heq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma E21_mem_comm {F : Type*} [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) (b : F) :
    E21 b ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  obtain ⟨a, ha⟩ := exists_unit_sq_ne_one hcard
  have hne : (a : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha
  have heq : E21 b = ⁅D a⁻¹, E21 (b / ((a : F) ^ 2 - 1))⁆ := by
    rw [comm_D_E21, mul_div_cancel₀ _ hne]
  rw [heq]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma mem_eq_three_transvections {F : Type*} [Field F]
    (M : SpecialLinearGroup (Fin 2) F) (hz : M.1 1 0 ≠ 0) :
    M = E12 ((M.1 0 0 - 1) / M.1 1 0) * E21 (M.1 1 0) * E12 ((M.1 1 1 - 1) / M.1 1 0) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have := M.2; rwa [Matrix.det_fin_two] at this
  apply sl2_ext
  · simp only [sl2_mul_coe_val]; simp [E12, E21]; rw [div_mul_cancel₀ _ hz]; ring
  · simp only [sl2_mul_coe_val]; simp [E12, E21]; field_simp; linear_combination -hdet
  · simp only [sl2_mul_coe_val]; simp [E12, E21]
  · simp only [sl2_mul_coe_val]; simp [E12, E21]; rw [mul_div_cancel₀ _ hz]; ring

private lemma commutator_eq_top_of_card_ge_four {F : Type*} [Field F] [Fintype F]
    (hcard : 4 ≤ Fintype.card F) :
    commutator (SpecialLinearGroup (Fin 2) F) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  by_cases hz : M.1 1 0 ≠ 0
  · rw [mem_eq_three_transvections M hz]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (E12_mem_comm hcard _) (E21_mem_comm hcard _))
      (E12_mem_comm hcard _)
  · push Not at hz
    have hdet : M.1 0 0 * M.1 1 1 = 1 := by
      have := M.2
      rw [Matrix.det_fin_two, hz] at this
      simpa using this
    have hw : M.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    let M' := M * E21 1
    have hM'z : M'.1 1 0 ≠ 0 := by
      have : M'.1 1 0 = M.1 1 1 := by
        change (M * E21 1).1 1 0 = M.1 1 1
        rw [sl2_mul_coe_val]
        simp [E21, hz]
      rwa [this]
    have hM' : M' ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
      rw [mem_eq_three_transvections M' hM'z]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (E12_mem_comm hcard _) (E21_mem_comm hcard _))
        (E12_mem_comm hcard _)
    have hM : M = M' * E21 (-1) := by
      change M = (M * E21 1) * E21 (-1)
      rw [mul_assoc, ← E21_inv, mul_inv_cancel, mul_one]
    rw [hM]
    exact Subgroup.mul_mem _ hM' (E21_mem_comm hcard _)

private lemma sl2_nontrivial {F : Type*} [Field F] :
    Nontrivial (SpecialLinearGroup (Fin 2) F) := by
  refine ⟨⟨1, E12 1, ?_⟩⟩
  intro h
  have := congrArg (fun M : SpecialLinearGroup (Fin 2) F => M.1 0 1) h
  simp [E12] at this

private lemma not_isSolvable_of_comm_top {G : Type*} [Group G] [Nontrivial G]
    (h : commutator G = ⊤) : ¬ Group.IsSolvable G := by
  have hds : ∀ k, derivedSeries G k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [derivedSeries_succ, ih, ← commutator_def, h]
  rintro ⟨⟨n, hn⟩⟩
  rw [hds n] at hn
  exact top_ne_bot hn

private abbrev T4 (R : Type*) := R × R × R × R

private def mMul {R : Type*} [CommRing R] (x y : T4 R) : T4 R :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def mInv {R : Type*} [CommRing R] (x : T4 R) : T4 R :=
  (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

private def mDet {R : Type*} [CommRing R] (x : T4 R) : R :=
  x.1 * x.2.2.2 - x.2.1 * x.2.2.1

private def toT4 {F : Type*} [Field F] (M : SpecialLinearGroup (Fin 2) F) : T4 F :=
  (M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1)

private lemma toT4_mul {F : Type*} [Field F] (x y : SpecialLinearGroup (Fin 2) F) :
    toT4 (x * y) = mMul (toT4 x) (toT4 y) := by
  simp only [toT4, mMul, sl2_mul_coe_val]

private lemma toT4_inv {F : Type*} [Field F] (x : SpecialLinearGroup (Fin 2) F) :
    toT4 x⁻¹ = mInv (toT4 x) := by
  dsimp only [toT4, mInv]
  rw [show x⁻¹.1 = _ from sl2_coe_inv x]
  simp

private lemma toT4_det {F : Type*} [Field F] (x : SpecialLinearGroup (Fin 2) F) :
    mDet (toT4 x) = 1 := by
  have := x.2
  rw [Matrix.det_fin_two] at this
  exact this

private lemma isSolvable_zmod2 : Group.IsSolvable (SpecialLinearGroup (Fin 2) (ZMod 2)) := by
  let inA3t (t : T4 (ZMod 2)) : Bool :=
    decide (t = (1, 0, 0, 1) ∨ t = (0, 1, 1, 1) ∨ t = (1, 1, 1, 0))
  have h1t : inA3t (1, 0, 0, 1) = true := by decide
  have hmul : ∀ x y : T4 (ZMod 2), inA3t x = true → inA3t y = true → inA3t (mMul x y) = true := by
    let a3L : List (T4 (ZMod 2)) := [(1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 0)]
    have hm : ∀ x : T4 (ZMod 2), inA3t x = true → x ∈ a3L := by decide
    have hl : ∀ x ∈ a3L, ∀ y ∈ a3L, inA3t (mMul x y) = true := by decide
    exact fun x y hx hy => hl x (hm x hx) y (hm y hy)
  have hinv : ∀ x : T4 (ZMod 2), inA3t x = true → inA3t (mInv x) = true := by decide
  have hcomm : ∀ x y : T4 (ZMod 2), mDet x = 1 → mDet y = 1 →
      inA3t (mMul (mMul (mMul x y) (mInv x)) (mInv y)) = true := by
    let sl2L : List (T4 (ZMod 2)) :=
      [(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)]
    have hm : ∀ x : T4 (ZMod 2), mDet x = 1 → x ∈ sl2L := by decide
    have hl : ∀ x ∈ sl2L, ∀ y ∈ sl2L,
        inA3t (mMul (mMul (mMul x y) (mInv x)) (mInv y)) = true := by decide
    exact fun x y hx hy => hl x (hm x hx) y (hm y hy)
  have hab : ∀ x y : T4 (ZMod 2), inA3t x = true → inA3t y = true →
      mMul x y = mMul y x := by
    let a3L : List (T4 (ZMod 2)) := [(1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 0)]
    have hm : ∀ x : T4 (ZMod 2), inA3t x = true → x ∈ a3L := by decide
    have hl : ∀ x ∈ a3L, ∀ y ∈ a3L, mMul x y = mMul y x := by decide
    exact fun x y hx hy => hl x (hm x hx) y (hm y hy)
  let A3 : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 2)) :=
    { carrier := {x | inA3t (toT4 x) = true}
      one_mem' := h1t
      mul_mem' := fun hx hy => by
        change inA3t (toT4 (_ * _)) = true
        rw [toT4_mul]; exact hmul _ _ hx hy
      inv_mem' := fun hx => by
        change inA3t (toT4 _⁻¹) = true
        rw [toT4_inv]; exact hinv _ hx }
  have h1 : derivedSeries (SpecialLinearGroup (Fin 2) (ZMod 2)) 1 ≤ A3 := by
    rw [derivedSeries_one, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    change inA3t (toT4 (x * y * x⁻¹ * y⁻¹)) = true
    rw [toT4_mul, toT4_mul, toT4_mul, toT4_inv, toT4_inv]
    exact hcomm _ _ (toT4_det x) (toT4_det y)
  refine ⟨⟨2, ?_⟩⟩
  rw [← le_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro x hx y hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have hxy : toT4 (x * y) = toT4 (y * x) := by
    rw [toT4_mul, toT4_mul]; exact hab _ _ (h1 hx) (h1 hy)
  simp only [toT4, Prod.mk.injEq] at hxy
  exact sl2_ext hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2

private lemma isSolvable_zmod3 : Group.IsSolvable (SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  let inQ8t (t : T4 (ZMod 3)) : Bool :=
    decide (t = (1, 0, 0, 1) ∨ t = (-1, 0, 0, -1) ∨ t.1 + t.2.2.2 = 0)
  let inZt (t : T4 (ZMod 3)) : Bool :=
    decide (t = (1, 0, 0, 1) ∨ t = (-1, 0, 0, -1))
  let q8List : List (T4 (ZMod 3)) :=
    [(1, 0, 0, 1), (-1, 0, 0, -1), (0, 1, 2, 0), (0, 2, 1, 0),
     (1, 1, 1, 2), (1, 2, 2, 2), (2, 1, 1, 1), (2, 2, 2, 1)]
  have hq8_mem : ∀ x : T4 (ZMod 3), mDet x = 1 → inQ8t x = true → x ∈ q8List := by
    rintro ⟨a, b, c, d⟩ hd hq
    simp only [mDet] at hd
    simp only [inQ8t, decide_eq_true_eq] at hq
    rcases hq with h1 | h2 | htr
    · rw [h1]; decide
    · rw [h2]; decide
    · have hda : d = -a := eq_neg_of_add_eq_zero_right htr
      subst hda
      fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals try exact absurd hd (by decide)
      all_goals decide
  have h1Q : inQ8t (1, 0, 0, 1) = true := by decide
  have h1Z : inZt (1, 0, 0, 1) = true := by decide
  have hmulQ : ∀ x y : T4 (ZMod 3), mDet x = 1 → mDet y = 1 →
      inQ8t x = true → inQ8t y = true → inQ8t (mMul x y) = true := by
    have hlist : ∀ x ∈ q8List, ∀ y ∈ q8List, inQ8t (mMul x y) = true := by
      intro x hx y hy
      simp only [q8List, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    intro x y hdx hdy hx hy
    exact hlist x (hq8_mem x hdx hx) y (hq8_mem y hdy hy)
  have hinvQ : ∀ x : T4 (ZMod 3), inQ8t x = true → inQ8t (mInv x) = true := by
    rintro ⟨a, b, c, d⟩ hx
    simp only [inQ8t, decide_eq_true_eq, mInv] at hx ⊢
    rcases hx with h1 | h2 | htr
    · left; simp only [Prod.mk.injEq] at h1 ⊢; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; decide
    · right; left; simp only [Prod.mk.injEq] at h2 ⊢; rcases h2 with ⟨rfl, rfl, rfl, rfl⟩; decide
    · right; right; exact (add_comm d a).trans htr
  have hmulZ : ∀ x y : T4 (ZMod 3), inZt x = true → inZt y = true → inZt (mMul x y) = true := by
    rintro x y hx hy
    simp only [inZt, decide_eq_true_eq] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hinvZ : ∀ x : T4 (ZMod 3), inZt x = true → inZt (mInv x) = true := by
    rintro x hx
    simp only [inZt, decide_eq_true_eq] at hx ⊢
    rcases hx with rfl | rfl <;> decide
  have hcommQ : ∀ x y : T4 (ZMod 3), mDet x = 1 → mDet y = 1 →
      inQ8t x = true → inQ8t y = true →
      inZt (mMul (mMul (mMul x y) (mInv x)) (mInv y)) = true := by
    have hlist : ∀ x ∈ q8List, ∀ y ∈ q8List,
        inZt (mMul (mMul (mMul x y) (mInv x)) (mInv y)) = true := by
      intro x hx y hy
      simp only [q8List, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    intro x y hdx hdy hx hy
    exact hlist x (hq8_mem x hdx hx) y (hq8_mem y hdy hy)
  have habZ : ∀ x y : T4 (ZMod 3), inZt x = true → inZt y = true →
      mMul x y = mMul y x := by
    rintro x y hx hy
    simp only [inZt, decide_eq_true_eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hconjQ : ∀ g x : T4 (ZMod 3), mDet g = 1 → mDet x = 1 →
      inQ8t x = true → inQ8t (mMul (mMul g x) (mInv g)) = true := by
    intro ⟨a, b, c, d⟩ ⟨e, f, g', h⟩ hdg _ hx
    simp only [mDet] at hdg
    simp only [inQ8t, decide_eq_true_eq] at hx ⊢
    rcases hx with h1 | h2 | htr
    · left
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      simp only [mMul, mInv, Prod.mk.injEq]
      refine ⟨by linear_combination hdg, by ring, by ring, by linear_combination hdg⟩
    · right; left
      simp only [Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
      simp only [mMul, mInv, Prod.mk.injEq]
      refine ⟨by linear_combination -hdg, by ring, by ring, by linear_combination -hdg⟩
    · right; right
      simp only [mMul, mInv]
      linear_combination (e + h) * hdg + htr
  let Q8 : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 3)) :=
    { carrier := {x | inQ8t (toT4 x) = true}
      one_mem' := h1Q
      mul_mem' := fun hx hy => by
        change inQ8t (toT4 (_ * _)) = true
        rw [toT4_mul]; exact hmulQ _ _ (toT4_det _) (toT4_det _) hx hy
      inv_mem' := fun hx => by
        change inQ8t (toT4 _⁻¹) = true
        rw [toT4_inv]; exact hinvQ _ hx }
  let Z : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 3)) :=
    { carrier := {x | inZt (toT4 x) = true}
      one_mem' := h1Z
      mul_mem' := fun hx hy => by
        change inZt (toT4 (_ * _)) = true
        rw [toT4_mul]; exact hmulZ _ _ hx hy
      inv_mem' := fun hx => by
        change inZt (toT4 _⁻¹) = true
        rw [toT4_inv]; exact hinvZ _ hx }
  have hQ8_norm : Q8.Normal := ⟨fun x hx g => by
    change inQ8t (toT4 (g * x * g⁻¹)) = true
    rw [toT4_mul, toT4_mul, toT4_inv]
    exact hconjQ _ _ (toT4_det g) (toT4_det x) hx⟩
  let S_all : Finset (T4 (ZMod 3)) := Finset.univ.filter fun t => mDet t = 1
  let S_Q8 : Finset (T4 (ZMod 3)) := q8List.toFinset
  have hcard_all : S_all.card = 24 := by decide
  have hcard_Q8t : S_Q8.card = 8 := by decide
  have hcard_sl3 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [Nat.card_eq_fintype_card, ← hcard_all]
    refine Finset.card_bij (fun M _ => toT4 M) ?_ ?_ ?_
    · intro M _; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]; exact toT4_det M
    · intro M1 _ M2 _ h
      simp only [toT4, Prod.mk.injEq] at h
      exact sl2_ext h.1 h.2.1 h.2.2.1 h.2.2.2
    · intro ⟨a, b, c, d⟩ ht
      have hdet : mDet (a, b, c, d) = 1 := (Finset.mem_filter.mp ht).2
      exact ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact hdet⟩, Finset.mem_univ _, rfl⟩
  have hcard_Q8 : Nat.card Q8 = 8 := by
    classical
    rw [Nat.card_eq_fintype_card, ← hcard_Q8t]
    refine Finset.card_bij (fun (M : ↥Q8) _ => toT4 M.1) ?_ ?_ ?_
    · intro M _
      simp only [S_Q8, List.mem_toFinset]
      exact hq8_mem (toT4 M.1) (toT4_det M.1) M.2
    · intro M1 _ M2 _ h
      simp only [toT4, Prod.mk.injEq] at h
      exact Subtype.ext (sl2_ext h.1 h.2.1 h.2.2.1 h.2.2.2)
    · intro ⟨a, b, c, d⟩ ht
      simp only [S_Q8, List.mem_toFinset] at ht
      have hdet_list : ∀ t ∈ q8List, mDet t = 1 ∧ inQ8t t = true := by decide
      obtain ⟨hd, hq⟩ := hdet_list (a, b, c, d) ht
      simp only [mDet] at hd
      exact ⟨⟨⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hd⟩, hq⟩,
        Finset.mem_univ _, rfl⟩
  have hQ8_idx : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ Q8) = 3 := by
    have hmul := Subgroup.card_mul_index Q8
    rw [hcard_Q8, hcard_sl3] at hmul
    have hidx : Q8.index = 3 := by omega
    rwa [← Subgroup.index_eq_card]
  have h1 : derivedSeries (SpecialLinearGroup (Fin 2) (ZMod 3)) 1 ≤ Q8 := by
    haveI := hQ8_norm
    rw [derivedSeries_one, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    haveI : IsCyclic (SpecialLinearGroup (Fin 2) (ZMod 3) ⧸ Q8) :=
      isCyclic_of_prime_card hQ8_idx
    let π := QuotientGroup.mk' Q8
    have hq : π ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (IsCyclic.commGroup (α := _)).mul_comm (π x) (π y)
    exact (QuotientGroup.eq_one_iff _).mp hq
  have h2 : derivedSeries (SpecialLinearGroup (Fin 2) (ZMod 3)) 2 ≤ Z := by
    rw [derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    change inZt (toT4 (x * y * x⁻¹ * y⁻¹)) = true
    rw [toT4_mul, toT4_mul, toT4_mul, toT4_inv, toT4_inv]
    exact hcommQ _ _ (toT4_det x) (toT4_det y) (h1 hx) (h1 hy)
  refine ⟨⟨3, ?_⟩⟩
  rw [← le_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro x hx y hy
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have hxy : toT4 (x * y) = toT4 (y * x) := by
    rw [toT4_mul, toT4_mul]; exact habZ _ _ (h2 hx) (h2 hy)
  simp only [toT4, Prod.mk.injEq] at hxy
  exact sl2_ext hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2

private def sl2_ringEquiv {F G : Type} [CommRing F] [CommRing G] (e : F ≃+* G) :
    SpecialLinearGroup (Fin 2) F ≃* SpecialLinearGroup (Fin 2) G where
  toFun M := ⟨M.1.map e, by
    rw [Matrix.det_fin_two]
    have h := M.2; rw [Matrix.det_fin_two] at h
    simpa [map_sub, map_mul] using congrArg e h⟩
  invFun M := ⟨M.1.map e.symm, by
    rw [Matrix.det_fin_two]
    have h := M.2; rw [Matrix.det_fin_two] at h
    simpa [map_sub, map_mul] using congrArg e.symm h⟩
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' A B := by
    apply Subtype.ext
    ext i j
    change e ((A.1 * B.1) i j) = (A.1.map e * B.1.map e) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma field_equiv_zmod_of_prime_card {F : Type} [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] (hc : Fintype.card F = p) :
    Nonempty (F ≃+* ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨n, hrc_prime, hcard⟩ := FiniteField.card F (ringChar F)
  have hpow : ringChar F ^ (n : ℕ) = p := by rw [← hcard, hc]
  have hdvd : ringChar F ∣ p := by
    rw [← hpow]
    exact dvd_pow_self _ n.pos.ne'
  have hchar_eq : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hrc_prime hp_prime).mp hdvd
  have : CharP F p := by rw [← hchar_eq]; exact ringChar.charP F
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hc]⟩
  exact ⟨(RingEquiv.ofBijective f hbij).symm⟩

end SL2Proof

theorem OMA.solution : type_of% @OMA.S_mo_487359.main := by
  intro F _ _
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  haveI : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) F) := SL2Proof.sl2_nontrivial
  have hsol_of_le : Fintype.card F ≤ 3 → Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) := by
    intro hle
    have hcases : Fintype.card F = 2 ∨ Fintype.card F = 3 := by omega
    rcases hcases with hc | hc
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      obtain ⟨e⟩ := SL2Proof.field_equiv_zmod_of_prime_card hc
      haveI := SL2Proof.isSolvable_zmod2
      exact Group.isSolvable_of_isSolvable_injective (f := (SL2Proof.sl2_ringEquiv e).toMonoidHom)
        (SL2Proof.sl2_ringEquiv e).injective
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨e⟩ := SL2Proof.field_equiv_zmod_of_prime_card hc
      haveI := SL2Proof.isSolvable_zmod3
      exact Group.isSolvable_of_isSolvable_injective (f := (SL2Proof.sl2_ringEquiv e).toMonoidHom)
        (SL2Proof.sl2_ringEquiv e).injective
  constructor
  · constructor
    · intro hsol
      by_contra hgt
      push Not at hgt
      exact SL2Proof.not_isSolvable_of_comm_top
        (SL2Proof.commutator_eq_top_of_card_ge_four hgt) hsol
    · exact hsol_of_le
  · constructor
    · intro hcomm
      by_contra hlt
      push Not at hlt
      have := hsol_of_le (by omega)
      exact SL2Proof.not_isSolvable_of_comm_top hcomm ‹_›
    · exact SL2Proof.commutator_eq_top_of_card_ge_four
