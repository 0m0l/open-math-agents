import OMAStatements.S_mo_347272

/-!
Credit: @bigdegenenergy.

Separate the rank-at-most-one classes, which admit a rectangle-support encoding,
from the higher-rank classes. For the latter it is enough to bound the number of
matrices lying in oversized classes by half of the ambient cube, for each fixed
exponent fraction. We do not assume an estimate for the number of orbits.
-/

namespace OMA.R_mo_347272_R2

open OMA.S_mo_347272 Filter
open scoped BigOperators

/-- Low-rank binary similarity classes have at most exponentially many representatives. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : ZeroOneMat n), A.1.rank ≤ 1 →
    Nat.card {B : ZeroOneMat n // Similar n A B} ≤ 4 ^ n

/-- At any fixed positive fraction of the quadratic exponent, higher-rank
matrices in classes above the corresponding threshold occupy at most half the cube. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    2 * Nat.card {A : ZeroOneMat n // 1 < A.1.rank ∧
      2 ^ (n ^ 2 / k) < Nat.card {B : ZeroOneMat n // Similar n A B}} ≤ 2 ^ (n ^ 2)

section

private theorem rank_similar {n : ℕ} {A B : ZeroOneMat n} (h : Similar n A B) :
    A.1.rank = B.1.rank := by
  obtain ⟨X, hX⟩ := h
  rw [hX, Matrix.rank_mul_eq_left_of_det_ne_zero _ _
    (Matrix.GeneralLinearGroup.det_ne_zero X⁻¹),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (Matrix.GeneralLinearGroup.det_ne_zero X)]

private theorem rectangle {n : ℕ} (A : ZeroOneMat n) (h : A.1.rank ≤ 1) :
    ∃ u v : Fin n → Bool, ∀ i j,
      A.1 i j = (if u i then 1 else 0) * (if v j then 1 else 0) := by
  classical
  by_cases hp : ∃ p q, A.1 p q = 1
  · obtain ⟨p, q, hp⟩ := hp
    refine ⟨fun i => decide (A.1 i q = 1), fun j => decide (A.1 p j = 1), ?_⟩
    intro i j
    let r : Fin 2 → Fin n := ![p, i]
    let c : Fin 2 → Fin n := ![q, j]
    have hr := (Matrix.rank_submatrix_le A.1 r c).trans h
    have hd : (A.1.submatrix r c).det = 0 := by
      by_contra hd
      rw [Matrix.rank_of_det_ne_zero hd] at hr
      simp at hr
    rw [Matrix.det_fin_two] at hd
    have hm : A.1 i j = A.1 p j * A.1 i q := by
      apply sub_eq_zero.mp
      simpa [r, c, hp] using hd
    rw [hm, mul_comm]
    rcases A.2 i q with hi | hi <;> rcases A.2 p j with hj | hj <;> simp [hi, hj]
  · refine ⟨fun _ => false, fun _ => false, ?_⟩
    intro i j
    rcases A.2 i j with hij | hij
    · simpa using hij
    · exact (hp ⟨i, j, hij⟩).elim

/-- The low-rank branch is unconditional. -/
theorem rankOne_bound : H1 := by
  classical
  intro n A hA
  have hrect (B : {B : ZeroOneMat n // Similar n A B}) :=
    rectangle B.1 ((rank_similar B.2).symm ▸ hA)
  choose u v huv using hrect
  have hinj : Function.Injective (fun B => (u B, v B)) := by
    intro B C he
    have hu : u B = u C := congrArg Prod.fst he
    have hv : v B = v C := congrArg Prod.snd he
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rw [huv B i j, huv C i j, hu, hv]
  calc
    _ ≤ Nat.card ((Fin n → Bool) × (Fin n → Bool)) := Nat.card_le_card_of_injective _ hinj
    _ = 4 ^ n := by
      simp [Nat.card_eq_fintype_card]
      rw [← mul_pow]
      rfl

private theorem cube_card (n : ℕ) : Nat.card (ZeroOneMat n) = 2 ^ (n ^ 2) := by
  classical
  let e : ZeroOneMat n ≃ (Fin n → Fin n → Bool) :=
    { toFun := fun A i j => decide (A.1 i j = 1)
      invFun := fun b => ⟨fun i j => if b i j then 1 else 0, by
        intro i j
        cases b i j <;> simp⟩
      left_inv := by
        intro A
        apply Subtype.ext
        ext i j
        change (if decide (A.1 i j = 1) then (1 : ℂ) else 0) = A.1 i j
        rcases A.2 i j with hij | hij <;> simp [hij]
      right_inv := by
        intro b
        funext i j
        change decide ((if b i j then (1 : ℂ) else 0) = 1) = b i j
        cases b i j <;> simp }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card, pow_mul, pow_two]

private theorem similar_equiv (n : ℕ) : Equivalence (Similar n) := by
  constructor
  · intro A
    exact ⟨1, by simp⟩
  · intro A B h
    obtain ⟨X, hX⟩ := h
    refine ⟨X⁻¹, ?_⟩
    rw [hX, inv_inv]
    have hI : ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (X : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      exact congrArg Units.val (inv_mul_cancel X)
    simp only [← mul_assoc]
    rw [hI, one_mul, mul_assoc, hI, mul_one]
  · intro A B C hAB hBC
    obtain ⟨X, hX⟩ := hAB
    obtain ⟨Y, hY⟩ := hBC
    refine ⟨X * Y, ?_⟩
    rw [hX, hY, mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]

private theorem card_of_fibers {α β : Type*} [Finite β] (q : α → β) (K : ℕ)
    (h : ∀ b, Nat.card {a // q a = b} ≤ K) [Finite α] :
    Nat.card α ≤ Nat.card β * K := by
  classical
  letI := Fintype.ofFinite β
  let e : α ≃ (Σ b : β, {a // q a = b}) :=
    { toFun := fun a => ⟨q a, ⟨a, rfl⟩⟩
      invFun := fun t => t.2.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨b, a, rfl⟩; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_card_nsmul Finset.univ (fun b => Nat.card {a // q a = b}) K
      (fun b _ => h b))

private theorem upper (n : ℕ) : f n ≤ 2 ^ (n ^ 2) := by
  haveI : Finite (ZeroOneMat n) := Nat.finite_of_card_ne_zero (by rw [cube_card]; positivity)
  rw [← cube_card n]
  exact Nat.card_le_card_of_surjective (Quot.mk (Similar n)) Quot.mk_surjective

private theorem f_pos (n : ℕ) : 0 < f n := by
  haveI : Finite (ZeroOneMat n) := Nat.finite_of_card_ne_zero (by rw [cube_card]; positivity)
  letI : Finite (Quot (Similar n)) := Finite.of_surjective _ (Quot.mk_surjective (r := Similar n))
  letI : Nonempty (Quot (Similar n)) := ⟨Quot.mk _ ⟨0, fun _ _ => Or.inl rfl⟩⟩
  exact Nat.card_pos

private theorem lower (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 2 ^ (n ^ 2) ≤ 2 * (f n * 2 ^ (2 * n + n ^ 2 / k)) := by
  classical
  filter_upwards [h₂ k hk] with n hn
  let bad (A : ZeroOneMat n) := 1 < A.1.rank ∧
    2 ^ (n ^ 2 / k) < Nat.card {B : ZeroOneMat n // Similar n A B}
  haveI : Finite (ZeroOneMat n) := Nat.finite_of_card_ne_zero (by rw [cube_card]; positivity)
  letI : Fintype (ZeroOneMat n) := Fintype.ofFinite _
  letI : Finite (Quot (Similar n)) := Finite.of_surjective _ (Quot.mk_surjective (r := Similar n))
  let q : {A // ¬bad A} → Quot (Similar n) := fun A => Quot.mk _ A.1
  let K : ℕ := 2 ^ (2 * n + n ^ 2 / k)
  have hgood (A : ZeroOneMat n) (hA : ¬bad A) :
      Nat.card {B : ZeroOneMat n // Similar n A B} ≤ K := by
    by_cases hr : A.1.rank ≤ 1
    · calc
        _ ≤ 4 ^ n := h₁ n A hr
        _ = 2 ^ (2 * n) := by rw [pow_mul]; rfl
        _ ≤ K := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    · exact (not_lt.mp (fun hs => hA ⟨lt_of_not_ge hr, hs⟩)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hfib (c : Quot (Similar n)) : Nat.card {A // q A = c} ≤ K := by
    by_cases hc : Nonempty {A // q A = c}
    · obtain ⟨A, hA⟩ := hc.some
      let inj : {B // q B = c} → {B : ZeroOneMat n // Similar n A.1 B} :=
        fun B => ⟨B.1.1, by
          have he := Quot.eqvGen_exact (hA.trans B.2.symm)
          rwa [(similar_equiv n).eqvGen_eq] at he⟩
      have hi : Function.Injective inj := by
        intro B C h
        have hv : B.1.1 = C.1.1 := congrArg
          (fun v : {B : ZeroOneMat n // Similar n A.1 B} => v.1) h
        exact Subtype.ext (Subtype.ext hv)
      exact (Nat.card_le_card_of_injective inj hi).trans (hgood A.1 A.2)
    · have : IsEmpty {A // q A = c} := ⟨fun a => hc ⟨a⟩⟩
      simp [Nat.card_of_isEmpty]
  have hb : 2 * Nat.card {A // bad A} ≤ Nat.card (ZeroOneMat n) := by
    rw [cube_card]
    exact hn
  have hc : Nat.card {A // ¬bad A} = Nat.card (ZeroOneMat n) - Nat.card {A // bad A} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_compl bad
  have hhalf : Nat.card (ZeroOneMat n) ≤ 2 * Nat.card {A // ¬bad A} := by omega
  rw [← cube_card n]
  exact hhalf.trans (Nat.mul_le_mul_left 2 (card_of_fibers q K hfib))

private theorem log_bounds (n k : ℕ) (hl : 2 ^ (n ^ 2) ≤ 2 * (f n * 2 ^ (2 * n + n ^ 2 / k))) :
    0 ≤ (n : ℝ) ^ 2 - Real.logb 2 (f n) ∧
    (n : ℝ) ^ 2 - Real.logb 2 (f n) ≤ 1 + 2 * (n : ℝ) + ((n ^ 2 / k : ℕ) : ℝ) := by
  have hp : 0 < (f n : ℝ) := by exact_mod_cast f_pos n
  have hu : (f n : ℝ) ≤ (2 : ℝ) ^ (n ^ 2 : ℕ) := by exact_mod_cast upper n
  have hl' : (2 : ℝ) ^ (n ^ 2 : ℕ) ≤ 2 * ((f n : ℝ) * 2 ^ (2 * n + n ^ 2 / k : ℕ)) := by
    exact_mod_cast hl
  have hbase : (1 : ℝ) < 2 := by norm_num
  have p (a : ℕ) : Real.logb 2 ((2 : ℝ) ^ a) = (a : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hu' := Real.logb_le_logb_of_le hbase hp hu
  rw [p, Nat.cast_pow] at hu'
  have hl'' := Real.logb_le_logb_of_le hbase (by positivity) hl'
  rw [p, Nat.cast_pow, Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    Real.logb_mul hp.ne' (by positivity), p] at hl''
  simp only [Real.logb_self_eq_one hbase, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hl''
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_347272.main := by
  intro h₁ h₂
  refine ⟨fun n => Real.logb 2 (f n) - (n : ℝ) ^ 2, ?_, ?_⟩
  · apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
    intro m
    by_cases hm : m = 0
    · subst m
      exact Eventually.of_forall (fun n => by simp)
    have hk : 0 < 2 * m := by omega
    filter_upwards [lower h₁ h₂ (2 * m) hk, eventually_ge_atTop (6 * m + 1)] with n hn hmN
    obtain ⟨hupper, hlower⟩ := log_bounds n (2 * m) hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)),
      abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hupper)), neg_sub]
    have hdiv := Nat.div_mul_le_self (n ^ 2) (2 * m)
    have hdiv' : (((n ^ 2 / (2 * m) : ℕ) : ℝ) * (2 * (m : ℝ))) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hdiv
    have hmN' : 6 * (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmN
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have ha := mul_le_mul_of_nonneg_left hlower hm0
    have hb := mul_le_mul_of_nonneg_left hN hm0
    have hc := mul_le_mul_of_nonneg_right hmN' hn0
    nlinarith only [ha, hb, hc, hdiv', hn0]
  · intro n
    change (f n : ℝ) = (2 : ℝ) ^ ((n : ℝ) ^ 2 + (Real.logb 2 (f n) - (n : ℝ) ^ 2))
    rw [show (n : ℝ) ^ 2 + (Real.logb 2 (f n) - (n : ℝ) ^ 2) = Real.logb 2 (f n) by ring]
    exact (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by exact_mod_cast f_pos n : 0 < (f n : ℝ))).symm

end

end OMA.R_mo_347272_R2
