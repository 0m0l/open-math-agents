import OMAStatements.S_mo_487924
import Mathlib

open Complex Filter Topology Finset
open OMA.S_mo_487924

section Helpers

variable {p n : ℕ} [Fact p.Prime]

private lemma p_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
private lemma p_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma p_ne_zeroC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma norm_p_cpow_neg (m : ℕ) {s : ℂ} (_hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-(m : ℂ) * s)‖ = ((p : ℝ) ^ (-s.re)) ^ m := by
  have hp : (0 : ℝ) < (p : ℝ) := p_pos (p := p)
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hre : (-(m : ℂ) * s).re = -(m : ℝ) * s.re := by simp
  rw [hre, show -(m : ℝ) * s.re = (-s.re) * (m : ℝ) by ring, Real.rpow_mul hp.le, Real.rpow_natCast]

private lemma p_rpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) : (p : ℝ) ^ (-s.re) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg p_gt_one (by linarith)

private lemma summable_geom_p {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ m) :=
  summable_geometric_of_lt_one (Real.rpow_nonneg (p_pos (p := p)).le _) (p_rpow_neg_lt_one hs)

private lemma dvd_eval_iff_eval₂_zero (f : MvPolynomial (Fin n) ℤ)
    {m M : ℕ} (hm : m ≤ M) (x : Fin n → ZMod (p ^ M)) :
    ((p ^ m : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f ↔
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m)))
        (fun j ↦ ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (x j)) f = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have heq : ((MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f : ℤ) : ZMod (p ^ m)) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ m)))
        (fun j ↦ ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (x j)) f := by
    rw [show ((MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f : ℤ) : ZMod (p ^ m)) =
        (Int.castRingHom (ZMod (p ^ m))) (MvPolynomial.eval₂ (RingHom.id ℤ) (fun j ↦ ((x j).val : ℤ)) f)
        from rfl, MvPolynomial.hom_eval₂]
    congr 1
    funext j
    change (Int.castRingHom (ZMod (p ^ m))) ((x j).val : ℤ) =
      ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp
  rw [heq]

private lemma single_fiber_card {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (y : ZMod (p ^ M₁)) :
    (univ.filter fun x : ZMod (p ^ M₂) ↦
      ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁)) x = y).card = p ^ (M₂ - M₁) := by
  let φ : ZMod (p ^ M₂) →+* ZMod (p ^ M₁) := ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁))
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective (pow_dvd_pow p hM)
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hcard_eq : (univ.filter fun x : ZMod (p ^ M₂) ↦ φ x = y).card =
      (univ.filter fun z : ZMod (p ^ M₂) ↦ φ z = 0).card := by
    refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hx₀, sub_self]
    · intro a _ b _ hab; exact sub_left_injective hab
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z + x₀, mem_filter.mpr ⟨mem_univ _, by rw [map_add, hz, hx₀, zero_add]⟩,
        by abel⟩
  rw [hcard_eq]
  have hfib_all : ∀ w : ZMod (p ^ M₁),
      (univ.filter fun x : ZMod (p ^ M₂) ↦ φ x = w).card =
        (univ.filter fun z : ZMod (p ^ M₂) ↦ φ z = 0).card := by
    intro w
    obtain ⟨w₀, hw₀⟩ := hsurj w
    refine Finset.card_bij (fun x _ ↦ x - w₀) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hw₀, sub_self]
    · intro a _ b _ hab; exact sub_left_injective hab
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z + w₀, mem_filter.mpr ⟨mem_univ _, by rw [map_add, hz, hw₀, zero_add]⟩,
        by abel⟩
  have htot : (univ : Finset (ZMod (p ^ M₂))).card =
      ∑ w : ZMod (p ^ M₁), (univ.filter fun x : ZMod (p ^ M₂) ↦ φ x = w).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (fun _ _ ↦ mem_univ _)]
  simp_rw [hfib_all, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
  have hpos1 : 0 < p ^ M₁ := pow_pos (Fact.out : p.Prime).pos M₁
  have hpow : p ^ M₂ = p ^ M₁ * p ^ (M₂ - M₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hM]
  exact Nat.eq_of_mul_eq_mul_left hpos1 (by linarith)

private lemma vec_fiber_card {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (y : Fin n → ZMod (p ^ M₁)) :
    (univ.filter fun x : Fin n → ZMod (p ^ M₂) ↦
      (fun j ↦ ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁)) (x j)) = y).card =
      p ^ (n * (M₂ - M₁)) := by
  let S : Fin n → Finset (ZMod (p ^ M₂)) := fun j ↦
    univ.filter fun x : ZMod (p ^ M₂) ↦
      ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁)) x = y j
  have heq : (univ.filter fun x : Fin n → ZMod (p ^ M₂) ↦
      (fun j ↦ ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁)) (x j)) = y) =
      Fintype.piFinset S := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, ZMod.castHom_apply]
    exact ⟨fun h a ↦ mem_filter.mpr ⟨mem_univ _, by simpa [ZMod.castHom_apply] using h a⟩, fun h a ↦ by simpa [ZMod.castHom_apply] using (mem_filter.mp (h a)).2⟩
  rw [heq, Fintype.card_piFinset]
  simp_rw [S, single_fiber_card hM, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [mul_comm]

private lemma jointDensity2_eq_of_le (f₁ f₂ : MvPolynomial (Fin n) ℤ)
    {m₁ m₂ M₁ M₂ : ℕ} (hm : max m₁ m₂ ≤ M₁) (hM : M₁ ≤ M₂) :
    jointDensity2 p n f₁ f₂ m₁ m₂ M₁ = jointDensity2 p n f₁ f₂ m₁ m₂ M₂ := by
  let proj : (Fin n → ZMod (p ^ M₂)) → (Fin n → ZMod (p ^ M₁)) :=
    fun x j ↦ ZMod.castHom (pow_dvd_pow p hM) (ZMod (p ^ M₁)) (x j)
  let A₁ := univ.filter fun y : Fin n → ZMod (p ^ M₁) ↦
    ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((y j).val : ℤ)) f₁ ∧
    ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((y j).val : ℤ)) f₂
  let A₂ := univ.filter fun x : Fin n → ZMod (p ^ M₂) ↦
    ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
    ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂
  have hmem_iff : ∀ x : Fin n → ZMod (p ^ M₂), x ∈ A₂ ↔ proj x ∈ A₁ := by
    intro x
    simp only [A₁, A₂, mem_filter, mem_univ, true_and]
    have hm1 : m₁ ≤ M₁ := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ M₁ := le_trans (le_max_right _ _) hm
    rw [dvd_eval_iff_eval₂_zero f₁ (hm1.trans hM) x, dvd_eval_iff_eval₂_zero f₂ (hm2.trans hM) x,
      dvd_eval_iff_eval₂_zero f₁ hm1 (proj x), dvd_eval_iff_eval₂_zero f₂ hm2 (proj x)]
    have hcomp : ∀ (m : ℕ) (h1 : m ≤ M₁),
        (fun j ↦ ZMod.castHom (pow_dvd_pow p (h1.trans hM)) (ZMod (p ^ m)) (x j)) =
        (fun j ↦ ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ m)) (proj x j)) := by
      intro m h1; funext j
      simp only [proj, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
      rw [ZMod.natCast_eq_natCast_iff']
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow p h1)).symm
    rw [hcomp m₁ hm1, hcomp m₂ hm2]
  have hcard : A₂.card = A₁.card * p ^ (n * (M₂ - M₁)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := A₁) (fun x hx ↦ (hmem_iff x).mp hx)]
    have hfib : ∀ y ∈ A₁, (A₂.filter fun x ↦ proj x = y).card = p ^ (n * (M₂ - M₁)) := by
      intro y hy
      have : A₂.filter (fun x ↦ proj x = y) = univ.filter (fun x ↦ proj x = y) := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hmem_iff x).mpr (h.symm ▸ hy), h⟩⟩
      rw [this]
      exact vec_fiber_card hM y
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  change (A₁.card : ℝ) / (p : ℝ) ^ (n * M₁) = (A₂.card : ℝ) / (p : ℝ) ^ (n * M₂)
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  have hpow : (p : ℝ) ^ (n * M₂) = (p : ℝ) ^ (n * M₁) * (p : ℝ) ^ (n * (M₂ - M₁)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hM]
  rw [hpow]
  have hne1 : (p : ℝ) ^ (n * M₁) ≠ 0 := pow_ne_zero _ (p_pos (p := p)).ne'
  have hne2 : (p : ℝ) ^ (n * (M₂ - M₁)) ≠ 0 := pow_ne_zero _ (p_pos (p := p)).ne'
  field_simp [hne1, hne2]

private lemma congDensity_eq_joint_left (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    congDensity p n f₁ m = jointDensity2 p n f₁ f₂ m 0 m := by
  unfold congDensity jointDensity2
  congr 3
  ext x
  simp only [mem_filter, mem_univ, true_and, pow_zero, Nat.cast_one, one_dvd, and_true]
  rw [dvd_eval_iff_eval₂_zero f₁ le_rfl x]
  simp [ZMod.castHom_self]

private lemma congDensity_eq_joint_right (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    congDensity p n f₂ m = jointDensity2 p n f₁ f₂ 0 m m := by
  unfold congDensity jointDensity2
  congr 3
  ext x
  simp only [mem_filter, mem_univ, true_and, pow_zero, Nat.cast_one, one_dvd, true_and]
  rw [dvd_eval_iff_eval₂_zero f₂ le_rfl x]
  simp [ZMod.castHom_self]

private lemma jointDensity2_bounds (f₁ f₂ : MvPolynomial (Fin n) ℤ) (m₁ m₂ M : ℕ) :
    0 ≤ jointDensity2 p n f₁ f₂ m₁ m₂ M ∧ jointDensity2 p n f₁ f₂ m₁ m₂ M ≤ 1 := by
  unfold jointDensity2
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (pow_pos (p_pos (p := p)) _)]
  have hle := Finset.card_filter_le (univ : Finset (Fin n → ZMod (p ^ M)))
    (fun x ↦ ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
      ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul] at hle
  have hcomm : M * n = n * M := mul_comm M n
  rw [hcomm] at hle
  exact_mod_cast hle

private lemma jointDensity2_zero_zero (f₁ f₂ : MvPolynomial (Fin n) ℤ) :
    jointDensity2 p n f₁ f₂ 0 0 0 = 1 := by
  unfold jointDensity2
  simp only [pow_zero, Nat.cast_one, one_dvd, and_true, filter_true, Finset.card_univ,
    Fintype.card_fun, ZMod.card, one_pow, Nat.cast_one, mul_zero, div_one]

private lemma stratum2_eq_card_at (f₁ f₂ : MvPolynomial (Fin n) ℤ)
    {m₁ m₂ M : ℕ} (hM : max m₁ m₂ + 1 ≤ M) :
    stratum2 p n f₁ f₂ m₁ m₂ =
      ((univ.filter fun x : Fin n → ZMod (p ^ M) ↦
          ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
          ¬ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
          ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
          ¬ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
        ((p : ℝ) ^ (n * M)) := by
  unfold stratum2
  dsimp only
  have hm00 : max m₁ m₂ ≤ max m₁ m₂ + 1 := Nat.le_succ _
  have hm10 : max (m₁ + 1) m₂ ≤ max m₁ m₂ + 1 := by omega
  have hm01 : max m₁ (m₂ + 1) ≤ max m₁ m₂ + 1 := by omega
  have hm11 : max (m₁ + 1) (m₂ + 1) ≤ max m₁ m₂ + 1 := by omega
  rw [jointDensity2_eq_of_le (p := p) f₁ f₂ hm00 hM,
    jointDensity2_eq_of_le (p := p) f₁ f₂ hm10 hM,
    jointDensity2_eq_of_le (p := p) f₁ f₂ hm01 hM,
    jointDensity2_eq_of_le (p := p) f₁ f₂ hm11 hM]
  unfold jointDensity2
  let P₁ := fun x : Fin n → ZMod (p ^ M) ↦ ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁
  let Q₁ := fun x : Fin n → ZMod (p ^ M) ↦ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁
  let P₂ := fun x : Fin n → ZMod (p ^ M) ↦ ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂
  let Q₂ := fun x : Fin n → ZMod (p ^ M) ↦ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂
  have hQ1 : ∀ x, Q₁ x → P₁ x := fun x h ↦ by
    dsimp only [Q₁, P₁] at h ⊢
    exact (show ((p ^ m₁ : ℕ) : ℤ) ∣ ((p ^ (m₁ + 1) : ℕ) : ℤ) by
      exact_mod_cast pow_dvd_pow p (Nat.le_succ m₁)).trans h
  have hQ2 : ∀ x, Q₂ x → P₂ x := fun x h ↦ by
    dsimp only [Q₂, P₂] at h ⊢
    exact (show ((p ^ m₂ : ℕ) : ℤ) ∣ ((p ^ (m₂ + 1) : ℕ) : ℤ) by
      exact_mod_cast pow_dvd_pow p (Nat.le_succ m₂)).trans h
  let A := univ.filter fun x ↦ P₁ x ∧ P₂ x
  let B := univ.filter fun x ↦ Q₁ x ∧ P₂ x
  let C := univ.filter fun x ↦ P₁ x ∧ Q₂ x
  let D := univ.filter fun x ↦ Q₁ x ∧ Q₂ x
  let E := univ.filter fun x ↦ P₁ x ∧ ¬ Q₁ x ∧ P₂ x ∧ ¬ Q₂ x
  have hsum_nat : A.card + D.card = E.card + B.card + C.card := by
    have hBC : B ∩ C = D := by
      ext x; simp only [B, C, D, mem_inter, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨hq1, _⟩, ⟨_, hq2⟩⟩ ↦ ⟨hq1, hq2⟩,
        fun ⟨hq1, hq2⟩ ↦ ⟨⟨hq1, hQ2 x hq2⟩, ⟨hQ1 x hq1, hq2⟩⟩⟩
    have hA_eq : A = E ∪ (B ∪ C) := by
      ext x; simp only [A, B, C, E, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp1, hp2⟩
        by_cases h1 : Q₁ x <;> by_cases h2 : Q₂ x <;> tauto
      · rintro (⟨hp1, _, hp2, _⟩ | ⟨hq1, hp2⟩ | ⟨hp1, hq2⟩)
        · exact ⟨hp1, hp2⟩
        · exact ⟨hQ1 x hq1, hp2⟩
        · exact ⟨hp1, hQ2 x hq2⟩
    have hdisj : Disjoint E (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro x hxE hxBC
      simp only [E, B, C, mem_union, mem_filter, mem_univ, true_and] at hxE hxBC
      tauto
    have hu1 : (B ∪ C).card + D.card = B.card + C.card := by
      rw [← hBC]; exact Finset.card_union_add_card_inter B C
    have hu2 : A.card = E.card + (B ∪ C).card := by
      rw [hA_eq, Finset.card_union_of_disjoint hdisj]
    omega
  have hcast : (A.card : ℝ) - (B.card : ℝ) - (C.card : ℝ) + (D.card : ℝ) = (E.card : ℝ) := by
    have : (A.card : ℝ) + (D.card : ℝ) = (E.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast hsum_nat
    linarith
  have hden_ne : (p : ℝ) ^ (n * M) ≠ 0 := pow_ne_zero _ (p_pos (p := p)).ne'
  change (A.card : ℝ) / (p : ℝ) ^ (n * M) - (B.card : ℝ) / (p : ℝ) ^ (n * M) -
      (C.card : ℝ) / (p : ℝ) ^ (n * M) + (D.card : ℝ) / (p : ℝ) ^ (n * M) =
    (E.card : ℝ) / (p : ℝ) ^ (n * M)
  rw [← sub_div, ← sub_div, ← add_div, hcast]

private lemma partial_poincare (c : ℕ → ℂ) (t : ℂ) :
    ∀ N : ℕ, ∑ m ∈ range (N + 1), (c m - c (m + 1)) * t ^ m =
      c 0 - c (N + 1) * t ^ N - (1 - t) * ∑ m ∈ range N, c (m + 1) * t ^ m
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, partial_poincare c t N, sum_range_succ]
    ring

private lemma igusa_poincare_general (c : ℕ → ℝ) (hc0 : c 0 = 1)
    (hcb : ∀ m, 0 ≤ c m ∧ c m ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ ↦ ((c m - c (m + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s)) ∧
    (∑' m : ℕ, ((c m - c (m + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s)) =
      1 - (1 - (p : ℂ) ^ (-s)) *
        ∑' m : ℕ, (c (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s) := by
  let t : ℂ := (p : ℂ) ^ (-s)
  have ht_pow : ∀ m : ℕ, t ^ m = (p : ℂ) ^ (-(m : ℂ) * s) := fun m ↦ by
    simp only [t]
    rw [← Complex.cpow_nat_mul]
    congr 1; ring
  have htn : ‖t‖ = (p : ℝ) ^ (-s.re) := by
    simpa [t] using norm_p_cpow_neg 1 hs
  have hlt1 : ‖t‖ < 1 := by rw [htn]; exact p_rpow_neg_lt_one hs
  have hsum_d : Summable (fun m : ℕ ↦ ((c m - c (m + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ m) (summable_geom_p hs) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_p_cpow_neg m hs]
    have hdiff : |c m - c (m + 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hcb m).1, (hcb m).2, (hcb (m + 1)).1, (hcb (m + 1)).2]
    calc |c m - c (m + 1)| * ((p : ℝ) ^ (-s.re)) ^ m
        ≤ 1 * ((p : ℝ) ^ (-s.re)) ^ m := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = ((p : ℝ) ^ (-s.re)) ^ m := one_mul _
  have hsum_c : Summable (fun m : ℕ ↦ (c (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ ((p : ℝ) ^ (-s.re)) ^ m) (summable_geom_p hs) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb (m + 1)).1, norm_p_cpow_neg m hs]
    exact mul_le_of_le_one_left (by positivity) (hcb (m + 1)).2
  refine ⟨hsum_d, ?_⟩
  have htail : Tendsto (fun N : ℕ ↦ (c (N + 1) : ℂ) * t ^ N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N ↦ ‖t‖ ^ N) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) hlt1)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hcb (N + 1)).1]
    exact mul_le_of_le_one_left (by positivity) (hcb (N + 1)).2
  have hlim_lhs : Tendsto (fun N ↦ ∑ m ∈ range (N + 1),
      ((c m - c (m + 1) : ℝ) : ℂ) * t ^ m) atTop
      (𝓝 (∑' m : ℕ, ((c m - c (m + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s))) := by
    have hh := hsum_d.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact hh.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ by rw [ht_pow m]
  have hlim_rhs : Tendsto (fun N ↦ (1 : ℂ) - (c (N + 1) : ℂ) * t ^ N -
      (1 - t) * ∑ m ∈ range N, (c (m + 1) : ℂ) * t ^ m) atTop
      (𝓝 (1 - (1 - t) * ∑' m : ℕ, (c (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s))) := by
    have hc_lim : Tendsto (fun N ↦ ∑ m ∈ range N, (c (m + 1) : ℂ) * t ^ m) atTop
        (𝓝 (∑' m : ℕ, (c (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s))) :=
      hsum_c.hasSum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ by rw [ht_pow m]
    simpa using (tendsto_const_nhds.sub htail).sub (hc_lim.const_mul (1 - t))
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ ?_)
  have hp := partial_poincare (fun m ↦ (c m : ℂ)) t N
  simp only [hc0, Complex.ofReal_one, Complex.ofReal_sub] at hp ⊢
  exact hp.symm

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487924.main := by
  intro p n _ f₁ f₂
  have hstratum_eq : ∀ m₁ m₂ : ℕ,
      stratum2 p n f₁ f₂ m₁ m₂ =
        ((univ.filter fun x : Fin n → ZMod (p ^ (max m₁ m₂ + 1)) ↦
            ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ¬ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
            ¬ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
          ((p : ℝ) ^ (n * (max m₁ m₂ + 1))) ∧
      0 ≤ stratum2 p n f₁ f₂ m₁ m₂ ∧
      stratum2 p n f₁ f₂ m₁ m₂ ≤ 1 := by
    intro m₁ m₂
    have heq := stratum2_eq_card_at (p := p) f₁ f₂ (le_refl (max m₁ m₂ + 1))
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; positivity
    · rw [heq, div_le_one (pow_pos (p_pos (p := p)) _)]
      have hle := Finset.card_filter_le (univ : Finset (Fin n → ZMod (p ^ (max m₁ m₂ + 1))))
        (fun x ↦ ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
          ¬ ((p ^ (m₁ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
          ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
          ¬ ((p ^ (m₂ + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul] at hle
      rw [mul_comm] at hle
      exact_mod_cast hle
  have hstratum_sum : ∀ s₁ s₂ : ℂ, 0 ≤ s₁.re → 0 ≤ s₂.re → 0 < s₁.re + s₂.re →
      True := fun _ _ _ _ _ ↦ trivial
  have hsumm_prod : ∀ s₁ s₂ : ℂ, 0 < s₁.re → 0 < s₂.re →
      Summable (fun m : ℕ × ℕ ↦ (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
        ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂))) := by
    intro s₁ s₂ hs1 hs2
    have hg := (summable_geom_p (p := p) hs1).mul_of_nonneg (summable_geom_p (p := p) hs2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded (g := fun m : ℕ × ℕ ↦
      ((p : ℝ) ^ (-s₁.re)) ^ m.1 * ((p : ℝ) ^ (-s₂.re)) ^ m.2) hg fun m ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hstratum_eq m.1 m.2).2.1,
      norm_p_cpow_neg m.1 hs1, norm_p_cpow_neg m.2 hs2]
    exact mul_le_of_le_one_left (by positivity) (hstratum_eq m.1 m.2).2.2
  have hsingle_poincare : ∀ (f : MvPolynomial (Fin n) ℤ) (s : ℂ), 0 < s.re →
      Summable (fun m : ℕ ↦ ((congDensity p n f m - congDensity p n f (m + 1) : ℝ) : ℂ) *
        (p : ℂ) ^ (-(m : ℂ) * s)) ∧
      igusaZeta p n f s =
        1 - (1 - (p : ℂ) ^ (-s)) *
          ∑' m : ℕ, (congDensity p n f (m + 1) : ℂ) * (p : ℂ) ^ (-(m : ℂ) * s) := by
    intro f s hs
    have hc0 : congDensity p n f 0 = 1 := by
      rw [congDensity_eq_joint_left f f 0, jointDensity2_zero_zero]
    have hcb : ∀ m, 0 ≤ congDensity p n f m ∧ congDensity p n f m ≤ 1 := fun m ↦ by
      rw [congDensity_eq_joint_left f f m]; exact jointDensity2_bounds (p := p) f f m 0 m
    exact igusa_poincare_general (p := p) (congDensity p n f) hc0 hcb hs
  refine ⟨?_, ?_, hstratum_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Level-independence
    intro m₁ m₂ M₁ M₂ hm hM
    exact jointDensity2_eq_of_le (p := p) f₁ f₂ hm hM
  · -- 2. Diagonal joint count
    intro m
    unfold jointDensity2
    congr 3
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [dvd_eval_iff_eval₂_zero f₁ le_rfl x, dvd_eval_iff_eval₂_zero f₂ le_rfl x]
    simp [ZMod.castHom_self]
  · -- 4. Single Igusa convergence & Poincaré identity
    exact hsingle_poincare f₁
  · -- 5. Bivariate convergence & Poincaré identity
    intro s₁ s₂ hs1 hs2
    refine ⟨hsumm_prod s₁ s₂ hs1 hs2, ?_⟩
    let c : ℕ → ℕ → ℝ := fun m₁ m₂ ↦ jointDensity2 p n f₁ f₂ m₁ m₂ (max m₁ m₂)
    have hstr_c : ∀ m₁ m₂, stratum2 p n f₁ f₂ m₁ m₂ =
        (c m₁ m₂ - c m₁ (m₂ + 1)) - (c (m₁ + 1) m₂ - c (m₁ + 1) (m₂ + 1)) := by
      intro m₁ m₂
      unfold stratum2
      dsimp only [c]
      rw [jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ m₂ + 1) (le_refl _) (by omega),
        jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ m₂ + 1) (le_refl _) (by omega),
        jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ m₂ + 1) (le_refl _) (by omega),
        jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ m₂ + 1) (le_refl _) (by omega)]
      ring
    have hcb : ∀ m₁ m₂, 0 ≤ c m₁ m₂ ∧ c m₁ m₂ ≤ 1 := fun m₁ m₂ ↦
      jointDensity2_bounds (p := p) f₁ f₂ m₁ m₂ (max m₁ m₂)
    have hsum_d : ∀ m₁ : ℕ,
        Summable (fun m₂ : ℕ ↦ ((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) := by
      intro m₁
      refine Summable.of_norm_bounded (g := fun m₂ : ℕ ↦ ((p : ℝ) ^ (-s₂.re)) ^ m₂)
        (summable_geom_p hs2) fun m₂ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_p_cpow_neg m₂ hs2]
      have hd : |c m₁ m₂ - c m₁ (m₂ + 1)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hcb m₁ m₂).1, (hcb m₁ m₂).2, (hcb m₁ (m₂ + 1)).1, (hcb m₁ (m₂ + 1)).2]
      exact mul_le_of_le_one_left (by positivity) hd
    let d : ℕ → ℂ := fun m₁ ↦
      ∑' m₂ : ℕ, ((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)
    have hd_eq : ∀ m₁ : ℕ, d m₁ =
        (c m₁ 0 : ℂ) - (1 - (p : ℂ) ^ (-s₂)) *
          ∑' m₂ : ℕ, (c m₁ (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂) := by
      intro m₁
      let t₂ : ℂ := (p : ℂ) ^ (-s₂)
      have ht2_pow : ∀ m₂ : ℕ, t₂ ^ m₂ = (p : ℂ) ^ (-(m₂ : ℂ) * s₂) := fun m₂ ↦ by
        simp only [t₂]; rw [← Complex.cpow_nat_mul]; congr 1; ring
      have hlt2 : ‖t₂‖ < 1 := by rw [show ‖t₂‖ = (p : ℝ) ^ (-s₂.re) by simpa [t₂] using norm_p_cpow_neg 1 hs2]; exact p_rpow_neg_lt_one hs2
      have hsc : Summable (fun m₂ : ℕ ↦ (c m₁ (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) := by
        refine Summable.of_norm_bounded (g := fun m₂ : ℕ ↦ ((p : ℝ) ^ (-s₂.re)) ^ m₂) (summable_geom_p hs2) fun m₂ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb m₁ (m₂ + 1)).1, norm_p_cpow_neg m₂ hs2]
        exact mul_le_of_le_one_left (by positivity) (hcb m₁ (m₂ + 1)).2
      have htail : Tendsto (fun N : ℕ ↦ (c m₁ (N + 1) : ℂ) * t₂ ^ N) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N ↦ ‖t₂‖ ^ N) (fun N ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t₂) hlt2)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hcb m₁ (N + 1)).1]
        exact mul_le_of_le_one_left (by positivity) (hcb m₁ (N + 1)).2
      have hlhs : Tendsto (fun N ↦ ∑ m₂ ∈ range (N + 1),
          ((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * t₂ ^ m₂) atTop (𝓝 (d m₁)) :=
        ((hsum_d m₁).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦
          Finset.sum_congr rfl fun m₂ _ ↦ by rw [ht2_pow m₂]
      have hrhs : Tendsto (fun N ↦ (c m₁ 0 : ℂ) - (c m₁ (N + 1) : ℂ) * t₂ ^ N -
          (1 - t₂) * ∑ m₂ ∈ range N, (c m₁ (m₂ + 1) : ℂ) * t₂ ^ m₂) atTop
          (𝓝 ((c m₁ 0 : ℂ) - (1 - t₂) * ∑' m₂ : ℕ, (c m₁ (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂))) := by
        have hcl : Tendsto (fun N ↦ ∑ m₂ ∈ range N, (c m₁ (m₂ + 1) : ℂ) * t₂ ^ m₂) atTop (𝓝 (∑' m₂ : ℕ, (c m₁ (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂))) :=
          hsc.hasSum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun m₂ _ ↦ by rw [ht2_pow m₂]
        simpa using (tendsto_const_nhds.sub htail).sub (hcl.const_mul (1 - t₂))
      exact tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ by
        simpa [Complex.ofReal_sub] using (partial_poincare (fun m₂ ↦ (c m₁ m₂ : ℂ)) t₂ N).symm)
    have hsplit_eq : multiIgusaZeta2 p n f₁ f₂ s₁ s₂ =
        ∑' m₁ : ℕ, (d m₁ - d (m₁ + 1)) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) := by
      rw [multiIgusaZeta2, (hsumm_prod s₁ s₂ hs1 hs2).tsum_prod]
      refine tsum_congr fun m₁ ↦ ?_
      rw [show (d m₁ - d (m₁ + 1)) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) =
          (p : ℂ) ^ (-(m₁ : ℂ) * s₁) * (d m₁ - d (m₁ + 1)) by ring, ← (hsum_d m₁).tsum_sub (hsum_d (m₁ + 1)),
        ← tsum_mul_left]
      refine tsum_congr fun m₂ ↦ ?_
      rw [hstr_c m₁ m₂]
      push_cast; ring
    have hsum_d1 : Summable (fun m₁ : ℕ ↦ d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) := by
      have hdb : ∀ m₁, ‖d m₁‖ ≤ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := fun m₁ ↦ by
        calc ‖d m₁‖ ≤ ∑' m₂ : ℕ, ‖((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ :=
              norm_tsum_le_tsum_norm (hsum_d m₁).norm
          _ ≤ ∑' m₂ : ℕ, ((p : ℝ) ^ (-s₂.re)) ^ m₂ := by
              refine (hsum_d m₁).norm.tsum_le_tsum (fun m₂ ↦ ?_) (summable_geom_p hs2)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_p_cpow_neg m₂ hs2]
              have hd : |c m₁ m₂ - c m₁ (m₂ + 1)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [(hcb m₁ m₂).1, (hcb m₁ m₂).2, (hcb m₁ (m₂ + 1)).1, (hcb m₁ (m₂ + 1)).2]
              exact mul_le_of_le_one_left (by positivity) hd
          _ = (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := tsum_geometric_of_lt_one (by positivity) (p_rpow_neg_lt_one hs2)
      refine Summable.of_norm_bounded (g := fun m₁ : ℕ ↦ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ((p : ℝ) ^ (-s₁.re)) ^ m₁)
        ((summable_geom_p hs1).mul_left _) fun m₁ ↦ ?_
      rw [norm_mul, norm_p_cpow_neg m₁ hs1]
      exact mul_le_mul_of_nonneg_right (hdb (m₁ + 1)) (by positivity)
    have hsum_dd : Summable (fun m₁ : ℕ ↦ (d m₁ - d (m₁ + 1)) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) := by
      have hd0 : Summable (fun m₁ : ℕ ↦ d m₁ * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) := by
        have hdb : ∀ m₁, ‖d m₁‖ ≤ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := fun m₁ ↦ by
          calc ‖d m₁‖ ≤ ∑' m₂ : ℕ, ‖((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ :=
                norm_tsum_le_tsum_norm (hsum_d m₁).norm
            _ ≤ ∑' m₂ : ℕ, ((p : ℝ) ^ (-s₂.re)) ^ m₂ := by
                refine (hsum_d m₁).norm.tsum_le_tsum (fun m₂ ↦ ?_) (summable_geom_p hs2)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_p_cpow_neg m₂ hs2]
                have hd : |c m₁ m₂ - c m₁ (m₂ + 1)| ≤ 1 := by
                  rw [abs_le]; constructor <;> linarith [(hcb m₁ m₂).1, (hcb m₁ m₂).2, (hcb m₁ (m₂ + 1)).1, (hcb m₁ (m₂ + 1)).2]
                exact mul_le_of_le_one_left (by positivity) hd
            _ = (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := tsum_geometric_of_lt_one (by positivity) (p_rpow_neg_lt_one hs2)
        refine Summable.of_norm_bounded (g := fun m₁ : ℕ ↦ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ((p : ℝ) ^ (-s₁.re)) ^ m₁)
          ((summable_geom_p hs1).mul_left _) fun m₁ ↦ ?_
        rw [norm_mul, norm_p_cpow_neg m₁ hs1]
        exact mul_le_mul_of_nonneg_right (hdb m₁) (by positivity)
      exact (hd0.sub hsum_d1).congr fun m₁ ↦ by ring
    have hd_poincare : ∑' m₁ : ℕ, (d m₁ - d (m₁ + 1)) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) =
        d 0 - (1 - (p : ℂ) ^ (-s₁)) * ∑' m₁ : ℕ, d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) := by
      let t₁ : ℂ := (p : ℂ) ^ (-s₁)
      have ht1_pow : ∀ m₁ : ℕ, t₁ ^ m₁ = (p : ℂ) ^ (-(m₁ : ℂ) * s₁) := fun m₁ ↦ by
        simp only [t₁]; rw [← Complex.cpow_nat_mul]; congr 1; ring
      have hlt1 : ‖t₁‖ < 1 := by rw [show ‖t₁‖ = (p : ℝ) ^ (-s₁.re) by simpa [t₁] using norm_p_cpow_neg 1 hs1]; exact p_rpow_neg_lt_one hs1
      have hdb : ∀ m₁, ‖d m₁‖ ≤ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := fun m₁ ↦ by
        calc ‖d m₁‖ ≤ ∑' m₂ : ℕ, ‖((c m₁ m₂ - c m₁ (m₂ + 1) : ℝ) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ :=
              norm_tsum_le_tsum_norm (hsum_d m₁).norm
          _ ≤ ∑' m₂ : ℕ, ((p : ℝ) ^ (-s₂.re)) ^ m₂ := by
              refine (hsum_d m₁).norm.tsum_le_tsum (fun m₂ ↦ ?_) (summable_geom_p hs2)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_p_cpow_neg m₂ hs2]
              have hd : |c m₁ m₂ - c m₁ (m₂ + 1)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [(hcb m₁ m₂).1, (hcb m₁ m₂).2, (hcb m₁ (m₂ + 1)).1, (hcb m₁ (m₂ + 1)).2]
              exact mul_le_of_le_one_left (by positivity) hd
          _ = (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := tsum_geometric_of_lt_one (by positivity) (p_rpow_neg_lt_one hs2)
      have htail : Tendsto (fun N : ℕ ↦ d (N + 1) * t₁ ^ N) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N ↦ (1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ‖t₁‖ ^ N) (fun N ↦ ?_)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t₁) hlt1).const_mul _)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hdb (N + 1)) (by positivity)
      have hlhs : Tendsto (fun N ↦ ∑ m₁ ∈ range (N + 1), (d m₁ - d (m₁ + 1)) * t₁ ^ m₁) atTop (𝓝 (∑' m₁ : ℕ, (d m₁ - d (m₁ + 1)) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁))) :=
        (hsum_dd.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦
          Finset.sum_congr rfl fun m₁ _ ↦ by rw [ht1_pow m₁]
      have hrhs : Tendsto (fun N ↦ d 0 - d (N + 1) * t₁ ^ N -
          (1 - t₁) * ∑ m₁ ∈ range N, d (m₁ + 1) * t₁ ^ m₁) atTop
          (𝓝 (d 0 - (1 - t₁) * ∑' m₁ : ℕ, d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁))) := by
        have hcl : Tendsto (fun N ↦ ∑ m₁ ∈ range N, d (m₁ + 1) * t₁ ^ m₁) atTop (𝓝 (∑' m₁ : ℕ, d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁))) :=
          hsum_d1.hasSum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun m₁ _ ↦ by rw [ht1_pow m₁]
        simpa using (tendsto_const_nhds.sub htail).sub (hcl.const_mul (1 - t₁))
      exact tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (partial_poincare d t₁ N).symm)
    rw [hsplit_eq, hd_poincare, hd_eq 0]
    have hc00 : (c 0 0 : ℂ) = 1 := by simp [c, jointDensity2_zero_zero]
    rw [hc00]
    have hsum_c10 : Summable (fun m₁ : ℕ ↦ (c (m₁ + 1) 0 : ℂ) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) := by
      refine Summable.of_norm_bounded (g := fun m₁ : ℕ ↦ ((p : ℝ) ^ (-s₁.re)) ^ m₁) (summable_geom_p hs1) fun m₁ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb (m₁ + 1) 0).1, norm_p_cpow_neg m₁ hs1]
      exact mul_le_of_le_one_left (by positivity) (hcb (m₁ + 1) 0).2
    have hsum_prod_c : Summable (fun m : ℕ × ℕ ↦
        (c (m.1 + 1) (m.2 + 1) : ℂ) * ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂))) := by
      have hg := (summable_geom_p (p := p) hs1).mul_of_nonneg (summable_geom_p (p := p) hs2)
        (fun _ ↦ pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
        (fun _ ↦ pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
      refine Summable.of_norm_bounded (g := fun m : ℕ × ℕ ↦
        ((p : ℝ) ^ (-s₁.re)) ^ m.1 * ((p : ℝ) ^ (-s₂.re)) ^ m.2) hg fun m ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb (m.1 + 1) (m.2 + 1)).1,
        norm_p_cpow_neg m.1 hs1, norm_p_cpow_neg m.2 hs2]
      exact mul_le_of_le_one_left (by positivity) (hcb (m.1 + 1) (m.2 + 1)).2
    have hsum_inner : Summable (fun m₁ : ℕ ↦ (1 - (p : ℂ) ^ (-s₂)) *
        ((∑' m₂ : ℕ, (c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) *
          (p : ℂ) ^ (-(m₁ : ℂ) * s₁))) := by
      refine Summable.of_norm_bounded (g := fun m₁ : ℕ ↦
          ‖1 - (p : ℂ) ^ (-s₂)‖ * (1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ((p : ℝ) ^ (-s₁.re)) ^ m₁)
        ((summable_geom_p (p := p) hs1).mul_left _) fun m₁ ↦ ?_
      rw [norm_mul, norm_mul, norm_p_cpow_neg m₁ hs1]
      have hsc2 : Summable (fun m₂ : ℕ ↦ (c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) :=
        Summable.of_norm_bounded (summable_geom_p (p := p) hs2) fun m₂ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb (m₁ + 1) (m₂ + 1)).1,
            norm_p_cpow_neg m₂ hs2]
          exact mul_le_of_le_one_left (by positivity) (hcb (m₁ + 1) (m₂ + 1)).2
      have hbd2 : ‖∑' m₂ : ℕ, (c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ ≤
          (1 - (p : ℝ) ^ (-s₂.re))⁻¹ := by
        calc _ ≤ ∑' m₂ : ℕ, ‖(c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ :=
              norm_tsum_le_tsum_norm hsc2.norm
          _ ≤ ∑' m₂ : ℕ, ((p : ℝ) ^ (-s₂.re)) ^ m₂ :=
              hsc2.norm.tsum_le_tsum (fun m₂ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcb (m₁ + 1) (m₂ + 1)).1,
                  norm_p_cpow_neg m₂ hs2]
                exact mul_le_of_le_one_left (by positivity) (hcb (m₁ + 1) (m₂ + 1)).2)
                (summable_geom_p (p := p) hs2)
          _ = (1 - (p : ℝ) ^ (-s₂.re))⁻¹ :=
              tsum_geometric_of_lt_one (by positivity) (p_rpow_neg_lt_one (p := p) hs2)
      calc ‖1 - (p : ℂ) ^ (-s₂)‖ * (‖∑' m₂ : ℕ, (c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)‖ * ((p : ℝ) ^ (-s₁.re)) ^ m₁)
          ≤ ‖1 - (p : ℂ) ^ (-s₂)‖ * ((1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ((p : ℝ) ^ (-s₁.re)) ^ m₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd2 (by positivity)) (norm_nonneg _)
        _ = ‖1 - (p : ℂ) ^ (-s₂)‖ * (1 - (p : ℝ) ^ (-s₂.re))⁻¹ * ((p : ℝ) ^ (-s₁.re)) ^ m₁ := by ring
    have hd_sum_rw : ∑' m₁ : ℕ, d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) =
        (∑' m₁ : ℕ, (c (m₁ + 1) 0 : ℂ) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) -
        (1 - (p : ℂ) ^ (-s₂)) *
          ∑' m : ℕ × ℕ, (c (m.1 + 1) (m.2 + 1) : ℂ) *
            ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂)) := by
      have hstep : ∀ m₁ : ℕ, d (m₁ + 1) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) =
          (c (m₁ + 1) 0 : ℂ) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁) -
          (1 - (p : ℂ) ^ (-s₂)) *
            ((∑' m₂ : ℕ, (c (m₁ + 1) (m₂ + 1) : ℂ) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂)) *
              (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) := fun m₁ ↦ by rw [hd_eq (m₁ + 1)]; ring
      simp_rw [hstep]
      rw [hsum_c10.tsum_sub hsum_inner, tsum_mul_left, hsum_prod_c.tsum_prod]
      congr 2
      refine tsum_congr fun m₁ ↦ ?_
      rw [← tsum_mul_right]
      exact tsum_congr fun m₂ ↦ by ring
    rw [hd_sum_rw]
    have hc10_eq : ∀ m₁, c (m₁ + 1) 0 = jointDensity2 p n f₁ f₂ (m₁ + 1) 0 (m₁ + 1) := by
      intro m₁; simp [c]
    have hc02_eq : ∀ m₂, c 0 (m₂ + 1) = jointDensity2 p n f₁ f₂ 0 (m₂ + 1) (m₂ + 1) := by
      intro m₂; simp [c]
    have hc11_eq : ∀ m : ℕ × ℕ,
        c (m.1 + 1) (m.2 + 1) = jointDensity2 p n f₁ f₂ (m.1 + 1) (m.2 + 1) (max m.1 m.2 + 1) := by
      intro m; dsimp only [c]; congr 1; omega
    simp_rw [hc10_eq, hc02_eq, hc11_eq]
    ring
  · -- 6. Marginal consistency s₂ = 0
    intro htend2 s₁ hs1
    have hmarg : ∀ m₁ : ℕ, HasSum (fun m₂ : ℕ ↦ stratum2 p n f₁ f₂ m₁ m₂)
        (congDensity p n f₁ m₁ - congDensity p n f₁ (m₁ + 1)) := by
      intro m₁
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun m₂ ↦ (hstratum_eq m₁ m₂).2.1)]
      have hpart : ∀ N : ℕ, ∑ m₂ ∈ range N, stratum2 p n f₁ f₂ m₁ m₂ =
          (jointDensity2 p n f₁ f₂ m₁ 0 m₁ - jointDensity2 p n f₁ f₂ (m₁ + 1) 0 (m₁ + 1)) -
          (jointDensity2 p n f₁ f₂ m₁ N (max m₁ N) - jointDensity2 p n f₁ f₂ (m₁ + 1) N (max (m₁ + 1) N)) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [sum_range_succ, ih]
          unfold stratum2; dsimp only
          have hM1 : max m₁ N ≤ max m₁ N + 1 := by omega
          have hM2 : max (m₁ + 1) N ≤ max m₁ N + 1 := by omega
          have hM3 : max m₁ (N + 1) ≤ max m₁ N + 1 := by omega
          have hM4 : max (m₁ + 1) (N + 1) ≤ max m₁ N + 1 := by omega
          rw [jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ N + 1) (le_refl _) hM1,
            jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ N + 1) (le_refl _) hM2,
            jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ N + 1) (le_refl _) hM3,
            jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ N + 1) (le_refl _) hM4]
          ring
      have htail : Tendsto (fun N : ℕ ↦
          jointDensity2 p n f₁ f₂ m₁ N (max m₁ N) -
          jointDensity2 p n f₁ f₂ (m₁ + 1) N (max (m₁ + 1) N)) atTop (𝓝 0) := by
        refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) htend2
        · rw [jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max (m₁ + 1) N) (le_refl _) (by omega), sub_nonneg]
          unfold jointDensity2
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun x hx ↦ by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact ⟨(show ((p ^ m₁ : ℕ) : ℤ) ∣ ((p ^ (m₁ + 1) : ℕ) : ℤ) by
              exact_mod_cast pow_dvd_pow p (Nat.le_succ m₁)).trans hx.1, hx.2⟩
        · have hnn : 0 ≤ jointDensity2 p n f₁ f₂ (m₁ + 1) N (max (m₁ + 1) N) := (jointDensity2_bounds _ _ _ _ _).1
          have hle : jointDensity2 p n f₁ f₂ m₁ N (max m₁ N) ≤ congDensity p n f₂ N := by
            rw [congDensity_eq_joint_right f₁ f₂ N,
              jointDensity2_eq_of_le (p := p) f₁ f₂ (M₂ := max m₁ N) (by simp) (le_max_right m₁ N)]
            unfold jointDensity2
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card fun x hx ↦ by
              simp only [mem_filter, mem_univ, true_and] at hx ⊢
              exact ⟨by simp, hx.2⟩
          linarith
      rw [congDensity_eq_joint_left f₁ f₂ m₁, congDensity_eq_joint_left f₁ f₂ (m₁ + 1)]
      simpa [hpart] using tendsto_const_nhds.sub htail
    have hsm : Summable (fun m : ℕ × ℕ ↦ (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
        ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * 0))) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ × ℕ ↦
        stratum2 p n f₁ f₂ m.1 m.2 * ((p : ℝ) ^ (-s₁.re)) ^ m.1) ?_ (fun m ↦ ?_)
      · have hinner : ∀ m₁ : ℕ, Summable (fun m₂ : ℕ ↦
            stratum2 p n f₁ f₂ m₁ m₂ * ((p : ℝ) ^ (-s₁.re)) ^ m₁) :=
          fun m₁ ↦ Summable.mul_right (((p : ℝ) ^ (-s₁.re)) ^ m₁) (hmarg m₁).summable
        exact (summable_prod_of_nonneg
          (f := fun m : ℕ × ℕ ↦ stratum2 p n f₁ f₂ m.1 m.2 * ((p : ℝ) ^ (-s₁.re)) ^ m.1)
          (fun m ↦ mul_nonneg (hstratum_eq m.1 m.2).2.1 (by positivity))).mpr
          ⟨hinner,
           (summable_geom_p (p := p) hs1).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun m₂ ↦ mul_nonneg (hstratum_eq _ m₂).2.1 (by positivity)) fun m₁ ↦ by
             dsimp only
             rw [tsum_mul_right, (hmarg m₁).tsum_eq]
             have hle1 : congDensity p n f₁ m₁ - congDensity p n f₁ (m₁ + 1) ≤ 1 := by
               rw [congDensity_eq_joint_left f₁ f₂ m₁, congDensity_eq_joint_left f₁ f₂ (m₁ + 1)]
               linarith [(jointDensity2_bounds (p := p) f₁ f₂ m₁ 0 m₁).2, (jointDensity2_bounds (p := p) f₁ f₂ (m₁ + 1) 0 (m₁ + 1)).1]
             exact mul_le_of_le_one_left (by positivity) hle1⟩
      · simp only [mul_zero, Complex.cpow_zero, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hstratum_eq m.1 m.2).2.1, norm_p_cpow_neg m.1 hs1]
        exact le_rfl
    rw [multiIgusaZeta2, hsm.tsum_prod, igusaZeta]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [mul_zero, Complex.cpow_zero, mul_one]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, (hmarg m₁).tsum_eq]
  · -- 7. Marginal consistency s₁ = 0
    intro htend1 s₂ hs2
    have hswap : ∀ m₁ m₂, stratum2 p n f₁ f₂ m₁ m₂ = stratum2 p n f₂ f₁ m₂ m₁ := by
      intro m₁ m₂
      have h1 := stratum2_eq_card_at (p := p) f₁ f₂ (M := max m₁ m₂ + 1) (le_refl _)
      have h2 := stratum2_eq_card_at (p := p) f₂ f₁ (M := max m₂ m₁ + 1) (le_refl _)
      rw [h1, h2, max_comm m₂ m₁]
      congr 3; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
    have heq_swap : multiIgusaZeta2 p n f₁ f₂ 0 s₂ = multiIgusaZeta2 p n f₂ f₁ s₂ 0 := by
      rw [multiIgusaZeta2, multiIgusaZeta2]
      refine (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) _).symm.trans ?_
      refine tsum_congr fun m ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [hswap m.2 m.1]; ring
    rw [heq_swap]
    have hmarg2 : ∀ m₁ : ℕ, HasSum (fun m₂ : ℕ ↦ stratum2 p n f₂ f₁ m₁ m₂)
        (congDensity p n f₂ m₁ - congDensity p n f₂ (m₁ + 1)) := by
      intro m₁
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun m₂ ↦ by rw [← hswap]; exact (hstratum_eq m₂ m₁).2.1)]
      have hpart : ∀ N : ℕ, ∑ m₂ ∈ range N, stratum2 p n f₂ f₁ m₁ m₂ =
          (jointDensity2 p n f₂ f₁ m₁ 0 m₁ - jointDensity2 p n f₂ f₁ (m₁ + 1) 0 (m₁ + 1)) -
          (jointDensity2 p n f₂ f₁ m₁ N (max m₁ N) - jointDensity2 p n f₂ f₁ (m₁ + 1) N (max (m₁ + 1) N)) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [sum_range_succ, ih]
          unfold stratum2; dsimp only
          have hM1 : max m₁ N ≤ max m₁ N + 1 := by omega
          have hM2 : max (m₁ + 1) N ≤ max m₁ N + 1 := by omega
          have hM3 : max m₁ (N + 1) ≤ max m₁ N + 1 := by omega
          have hM4 : max (m₁ + 1) (N + 1) ≤ max m₁ N + 1 := by omega
          rw [jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max m₁ N + 1) (le_refl _) hM1,
            jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max m₁ N + 1) (le_refl _) hM2,
            jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max m₁ N + 1) (le_refl _) hM3,
            jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max m₁ N + 1) (le_refl _) hM4]
          ring
      have htail : Tendsto (fun N : ℕ ↦
          jointDensity2 p n f₂ f₁ m₁ N (max m₁ N) -
          jointDensity2 p n f₂ f₁ (m₁ + 1) N (max (m₁ + 1) N)) atTop (𝓝 0) := by
        refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) htend1
        · rw [jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max (m₁ + 1) N) (le_refl _) (by omega), sub_nonneg]
          unfold jointDensity2
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun x hx ↦ by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact ⟨(show ((p ^ m₁ : ℕ) : ℤ) ∣ ((p ^ (m₁ + 1) : ℕ) : ℤ) by
              exact_mod_cast pow_dvd_pow p (Nat.le_succ m₁)).trans hx.1, hx.2⟩
        · have hnn : 0 ≤ jointDensity2 p n f₂ f₁ (m₁ + 1) N (max (m₁ + 1) N) := (jointDensity2_bounds _ _ _ _ _).1
          have hle : jointDensity2 p n f₂ f₁ m₁ N (max m₁ N) ≤ congDensity p n f₁ N := by
            rw [congDensity_eq_joint_right f₂ f₁ N,
              jointDensity2_eq_of_le (p := p) f₂ f₁ (M₂ := max m₁ N) (by simp) (le_max_right m₁ N)]
            unfold jointDensity2
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card fun x hx ↦ by
              simp only [mem_filter, mem_univ, true_and] at hx ⊢
              exact ⟨by simp, hx.2⟩
          linarith
      rw [congDensity_eq_joint_left f₂ f₁ m₁, congDensity_eq_joint_left f₂ f₁ (m₁ + 1)]
      simpa [hpart] using tendsto_const_nhds.sub htail
    have hsm : Summable (fun m : ℕ × ℕ ↦ (stratum2 p n f₂ f₁ m.1 m.2 : ℂ) *
        ((p : ℂ) ^ (-(m.1 : ℂ) * s₂) * (p : ℂ) ^ (-(m.2 : ℂ) * 0))) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ × ℕ ↦
        stratum2 p n f₂ f₁ m.1 m.2 * ((p : ℝ) ^ (-s₂.re)) ^ m.1) ?_ (fun m ↦ ?_)
      · have hinner2 : ∀ m₁ : ℕ, Summable (fun m₂ : ℕ ↦
            stratum2 p n f₂ f₁ m₁ m₂ * ((p : ℝ) ^ (-s₂.re)) ^ m₁) :=
          fun m₁ ↦ Summable.mul_right (((p : ℝ) ^ (-s₂.re)) ^ m₁) (hmarg2 m₁).summable
        exact (summable_prod_of_nonneg
          (f := fun m : ℕ × ℕ ↦ stratum2 p n f₂ f₁ m.1 m.2 * ((p : ℝ) ^ (-s₂.re)) ^ m.1)
          (fun m ↦ mul_nonneg (by rw [← hswap]; exact (hstratum_eq m.2 m.1).2.1) (by positivity))).mpr
          ⟨hinner2,
           (summable_geom_p (p := p) hs2).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun m₂ ↦ mul_nonneg (by rw [← hswap]; exact (hstratum_eq m₂ _).2.1) (by positivity)) fun m₁ ↦ by
             dsimp only
             rw [tsum_mul_right, (hmarg2 m₁).tsum_eq]
             have hle1 : congDensity p n f₂ m₁ - congDensity p n f₂ (m₁ + 1) ≤ 1 := by
               rw [congDensity_eq_joint_left f₂ f₁ m₁, congDensity_eq_joint_left f₂ f₁ (m₁ + 1)]
               linarith [(jointDensity2_bounds (p := p) f₂ f₁ m₁ 0 m₁).2, (jointDensity2_bounds (p := p) f₂ f₁ (m₁ + 1) 0 (m₁ + 1)).1]
             exact mul_le_of_le_one_left (by positivity) hle1⟩
      · have hnn2 : 0 ≤ stratum2 p n f₂ f₁ m.1 m.2 := by
          rw [← hswap m.2 m.1]; exact (hstratum_eq m.2 m.1).2.1
        simp only [mul_zero, Complex.cpow_zero, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hnn2, norm_p_cpow_neg m.1 hs2]
        exact le_rfl
    rw [multiIgusaZeta2, hsm.tsum_prod, igusaZeta]
    refine tsum_congr fun m₁ ↦ ?_
    simp only [mul_zero, Complex.cpow_zero, mul_one]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, (hmarg2 m₁).tsum_eq]
  · -- 8. Diagonal product specialization Z_{f₁,f₂}(s,s) = Z_{f₁*f₂}(s)
    intro s hs
    let anti : ℕ → Finset (ℕ × ℕ) := fun M ↦ (range (M + 1)).image (fun i ↦ (i, M - i))
    have hmem_anti : ∀ {M : ℕ} {m : ℕ × ℕ}, m ∈ anti M ↔ m.1 + m.2 = M := by
      intro M m
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        have := mem_range.mp hi; dsimp only; omega
      · intro hsum
        refine Finset.mem_image.mpr ⟨m.1, mem_range.mpr (by omega), ?_⟩
        ext <;> dsimp only <;> omega
    have hfib : ∀ M : ℕ,
        ∑ m ∈ anti M, stratum2 p n f₁ f₂ m.1 m.2 =
          congDensity p n (f₁ * f₂) M - congDensity p n (f₁ * f₂) (M + 1) := by
      intro M
      have hterm : ∀ m ∈ anti M,
          stratum2 p n f₁ f₂ m.1 m.2 =
            ((univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
              ((p ^ m.1 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ¬ ((p ^ (m.1 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
              ((p ^ m.2 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
              ¬ ((p ^ (m.2 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card : ℝ) /
            ((p : ℝ) ^ (n * (M + 1))) := by
        intro m hm
        have hsumM := hmem_anti.mp hm
        exact stratum2_eq_card_at (p := p) f₁ f₂ (M := M + 1) (by omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      have hdisj : Set.PairwiseDisjoint (anti M : Set (ℕ × ℕ))
          (fun m ↦ univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ m.1 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ¬ ((p ^ (m.1 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ((p ^ m.2 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
            ¬ ((p ^ (m.2 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂) := by
        intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hxa hxb
        have h1 : a.1 = b.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hxa.2.1 ((pow_dvd_pow (p : ℤ) (by omega : a.1 + 1 ≤ b.1)).trans (by simpa using hxb.1))
          · exact hxb.2.1 ((pow_dvd_pow (p : ℤ) (by omega : b.1 + 1 ≤ a.1)).trans (by simpa using hxa.1))
        have h2 : a.2 = b.2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hxa.2.2.2 ((pow_dvd_pow (p : ℤ) (by omega : a.2 + 1 ≤ b.2)).trans (by simpa using hxb.2.2.1))
          · exact hxb.2.2.2 ((pow_dvd_pow (p : ℤ) (by omega : b.2 + 1 ≤ a.2)).trans (by simpa using hxa.2.2.1))
        exact hab (Prod.ext h1 h2)
      have hcard_eq : (∑ m ∈ anti M,
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ m.1 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ¬ ((p ^ (m.1 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁ ∧
            ((p ^ m.2 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂ ∧
            ¬ ((p ^ (m.2 + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂).card) =
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ¬ ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card := by
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext x
        simp only [mem_biUnion, hmem_anti, mem_filter, mem_univ, true_and, map_mul]
        set a := MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₁
        set b := MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) f₂
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
        constructor
        · rintro ⟨⟨m₁, m₂⟩, hm, ha1, ha2, hb1, hb2⟩
          refine ⟨?_, ?_⟩
          · rw [show ((p ^ M : ℕ) : ℤ) = ((p ^ m₁ : ℕ) : ℤ) * ((p ^ m₂ : ℕ) : ℤ) by
              push_cast; rw [← pow_add, hm]]
            exact mul_dvd_mul ha1 hb1
          · intro hd
            have padicValInt_dvd_iff_le : ∀ {k : ℕ} {z : ℤ}, z ≠ 0 → (((p : ℤ) ^ k ∣ z) ↔ k ≤ padicValInt p z) :=
              fun hz ↦ (padicValInt_dvd_iff _ _).trans (or_iff_right hz)
            have ha0 : a ≠ 0 := fun h0 ↦ ha2 (by simp [h0])
            have hb0 : b ≠ 0 := fun h0 ↦ hb2 (by simp [h0])
            have hpa : padicValInt p a = m₁ := by
              have hge : m₁ ≤ padicValInt p a :=
                (padicValInt_dvd_iff_le ha0).mp (by simpa using ha1)
              have hlt : ¬ m₁ + 1 ≤ padicValInt p a := fun h ↦
                ha2 (by simpa using (padicValInt_dvd_iff_le ha0).mpr h)
              omega
            have hpb : padicValInt p b = m₂ := by
              have hge : m₂ ≤ padicValInt p b :=
                (padicValInt_dvd_iff_le hb0).mp (by simpa using hb1)
              have hlt : ¬ m₂ + 1 ≤ padicValInt p b := fun h ↦
                hb2 (by simpa using (padicValInt_dvd_iff_le hb0).mpr h)
              omega
            have hle := (padicValInt_dvd_iff_le (mul_ne_zero ha0 hb0)).mp (by simpa using hd)
            rw [padicValInt.mul ha0 hb0, hpa, hpb, hm] at hle
            omega
        · rintro ⟨hdM, hnd⟩
          have padicValInt_dvd_iff_le : ∀ {k : ℕ} {z : ℤ}, z ≠ 0 → (((p : ℤ) ^ k ∣ z) ↔ k ≤ padicValInt p z) :=
            fun hz ↦ (padicValInt_dvd_iff _ _).trans (or_iff_right hz)
          have ha0 : a ≠ 0 := fun h0 ↦ hnd (by simp [h0])
          have hb0 : b ≠ 0 := fun h0 ↦ hnd (by simp [h0])
          have hvM : M ≤ padicValInt p (a * b) :=
            (padicValInt_dvd_iff_le (mul_ne_zero ha0 hb0)).mp (by simpa using hdM)
          have hvlt : ¬ M + 1 ≤ padicValInt p (a * b) := fun h ↦
            hnd (by simpa using (padicValInt_dvd_iff_le (mul_ne_zero ha0 hb0)).mpr h)
          have hveq : padicValInt p a + padicValInt p b = M := by
            rw [← padicValInt.mul ha0 hb0]; omega
          refine ⟨(padicValInt p a, padicValInt p b), hveq, ?_, ?_, ?_, ?_⟩
          · simpa using (padicValInt_dvd_iff_le ha0).mpr le_rfl
          · intro h; have := (padicValInt_dvd_iff_le ha0).mp (by simpa using h); omega
          · simpa using (padicValInt_dvd_iff_le hb0).mpr le_rfl
          · intro h; have := (padicValInt_dvd_iff_le hb0).mp (by simpa using h); omega
      rw [← Nat.cast_sum, hcard_eq]
      rw [congDensity_eq_joint_left (f₁ * f₂) (f₁ * f₂) M,
        congDensity_eq_joint_left (f₁ * f₂) (f₁ * f₂) (M + 1),
        jointDensity2_eq_of_le (p := p) (f₁ * f₂) (f₁ * f₂) (by simp : max M 0 ≤ M) (Nat.le_succ M)]
      unfold jointDensity2
      have hsub : (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ¬ ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card +
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card =
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card := by
        let S1 := univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
          ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
          ¬ ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)
        let S2 := univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
          ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
          ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)
        have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 ↦
          (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1
        rw [← Finset.card_union_of_disjoint hdj]
        congr 1; ext x; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, pow_zero, Nat.cast_one, one_dvd, and_true]
        constructor
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · exact (pow_dvd_pow (p : ℤ) (Nat.le_succ M)).trans (by simpa using h2)
        · intro h1; by_cases h2 : ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) <;> tauto
      have hr : (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
          ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
          ¬ ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card =
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card -
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card := by omega
      have hcast : ((univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ¬ ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card : ℝ) =
          ((univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card : ℝ) -
          ((univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card : ℝ) := by
        have hle : (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ (M + 1) : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card ≤
          (univ.filter fun x : Fin n → ZMod (p ^ (M + 1)) ↦
            ((p ^ M : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂) ∧
            ((p ^ 0 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (f₁ * f₂)).card := by omega
        rw [hr, Nat.cast_sub hle]
      rw [hcast, sub_div]
    rw [multiIgusaZeta2, igusaZeta]
    have hs := hsumm_prod s s hs hs
    letI : ∀ M : ℕ, Fintype { x : ℕ × ℕ // x.1 + x.2 = M } := fun M ↦
      Fintype.ofEquiv (Fin (M + 1))
        { toFun := fun i ↦ ⟨(i.val, M - i.val), by omega⟩
          invFun := fun m ↦ ⟨m.1.1, by have := m.2; omega⟩
          left_inv := fun i ↦ by ext; rfl
          right_inv := fun m ↦ by ext <;> dsimp only <;> have := m.2 <;> omega }
    have hfib_sum : (∑' m : ℕ × ℕ,
        (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) *
          ((p : ℂ) ^ (-(m.1 : ℂ) * s) * (p : ℂ) ^ (-(m.2 : ℂ) * s))) =
      ∑' M : ℕ, ∑' m : { x : ℕ × ℕ // x.1 + x.2 = M },
        (stratum2 p n f₁ f₂ m.1.1 m.1.2 : ℂ) *
          ((p : ℂ) ^ (-(m.1.1 : ℂ) * s) * (p : ℂ) ^ (-(m.1.2 : ℂ) * s)) := by
      let e := Equiv.sigmaFiberEquiv (fun m : ℕ × ℕ ↦ m.1 + m.2)
      have hs_sig : Summable (fun q : Σ M : ℕ, { x : ℕ × ℕ // x.1 + x.2 = M } ↦
          (stratum2 p n f₁ f₂ q.2.1.1 q.2.1.2 : ℂ) *
            ((p : ℂ) ^ (-(q.2.1.1 : ℂ) * s) * (p : ℂ) ^ (-(q.2.1.2 : ℂ) * s))) :=
        e.summable_iff.mpr hs
      rw [← e.tsum_eq]
      exact Summable.tsum_sigma' (fun M ↦ (hasSum_fintype _).summable) hs_sig
    rw [hfib_sum]
    refine tsum_congr fun M ↦ ?_
    have hfin : (∑' m : { x : ℕ × ℕ // x.1 + x.2 = M },
        (stratum2 p n f₁ f₂ m.1.1 m.1.2 : ℂ) *
          ((p : ℂ) ^ (-(m.1.1 : ℂ) * s) * (p : ℂ) ^ (-(m.1.2 : ℂ) * s))) =
        ∑ m ∈ anti M,
          (stratum2 p n f₁ f₂ m.1 m.2 : ℂ) * (p : ℂ) ^ (-(M : ℂ) * s) := by
      have hterm : ∀ m : { x : ℕ × ℕ // x.1 + x.2 = M },
          (p : ℂ) ^ (-(m.1.1 : ℂ) * s) * (p : ℂ) ^ (-(m.1.2 : ℂ) * s) =
            (p : ℂ) ^ (-(M : ℂ) * s) := fun m ↦ by
        rw [← Complex.cpow_add _ _ p_ne_zeroC]
        congr 1; have : (m.1.1 : ℂ) + (m.1.2 : ℂ) = (M : ℂ) := by exact_mod_cast m.2
        linear_combination -s * this
      simp_rw [hterm]
      rw [tsum_fintype]
      refine Finset.sum_bij (fun m _ ↦ m.1)
        (fun m _ ↦ hmem_anti.mpr m.2)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun m hm ↦ ⟨⟨m, hmem_anti.mp hm⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hfin, ← Finset.sum_mul, ← Complex.ofReal_sum, hfib M]
  · -- 9. Coordinate closed form for (X_0, X_1)
    intro hn s₁ s₂ hs1 hs2
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hj_ne : j0 ≠ j1 := by simp [j0, j1]
    have hcoord_joint : ∀ m₁ m₂ M : ℕ, max m₁ m₂ ≤ M →
        jointDensity2 p n (MvPolynomial.X j0) (MvPolynomial.X j1) m₁ m₂ M =
          ((p : ℝ)⁻¹) ^ m₁ * ((p : ℝ)⁻¹) ^ m₂ := by
      intro m₁ m₂ M hM
      unfold jointDensity2
      have hm1 : m₁ ≤ M := (le_max_left _ _).trans hM
      have hm2 : m₂ ≤ M := (le_max_right _ _).trans hM
      let S : Fin n → Finset (ZMod (p ^ M)) := fun j ↦
        if j = j0 then univ.filter fun z : ZMod (p ^ M) ↦
          ZMod.castHom (pow_dvd_pow p hm1) (ZMod (p ^ m₁)) z = 0
        else if j = j1 then univ.filter fun z : ZMod (p ^ M) ↦
          ZMod.castHom (pow_dvd_pow p hm2) (ZMod (p ^ m₂)) z = 0
        else univ
      have hset : (univ.filter fun x : Fin n → ZMod (p ^ M) ↦
          ((p ^ m₁ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (MvPolynomial.X j0) ∧
          ((p ^ m₂ : ℕ) : ℤ) ∣ MvPolynomial.eval (fun j ↦ ((x j).val : ℤ)) (MvPolynomial.X j1)) =
          Fintype.piFinset S := by
        ext x
        simp only [mem_filter, mem_univ, true_and, MvPolynomial.eval_X, Fintype.mem_piFinset, S]
        rw [show (((p ^ m₁ : ℕ) : ℤ) ∣ ((x j0).val : ℤ)) ↔
              ZMod.castHom (pow_dvd_pow p hm1) (ZMod (p ^ m₁)) (x j0) = 0 by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast],
          show (((p ^ m₂ : ℕ) : ℤ) ∣ ((x j1).val : ℤ)) ↔
              ZMod.castHom (pow_dvd_pow p hm2) (ZMod (p ^ m₂)) (x j1) = 0 by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]]
        constructor
        · rintro ⟨h0, h1⟩ j
          by_cases hj0 : j = j0
          · subst hj0; simpa only [↓reduceIte, mem_filter, mem_univ, true_and] using h0
          · by_cases hj1 : j = j1
            · subst hj1; simpa only [hj0, ↓reduceIte, mem_filter, mem_univ, true_and] using h1
            · simp [hj0, hj1]
        · intro hall
          refine ⟨?_, ?_⟩
          · have := hall j0; simpa only [↓reduceIte, mem_filter, mem_univ, true_and] using this
          · have := hall j1; simpa only [hj_ne.symm, ↓reduceIte, mem_filter, mem_univ, true_and] using this
      rw [hset, Fintype.card_piFinset]
      have hcard_j : ∀ j : Fin n, (S j).card =
          if j = j0 then p ^ (M - m₁) else if j = j1 then p ^ (M - m₂) else p ^ M := by
        intro j; simp only [S]
        split_ifs with h0 h1
        · exact single_fiber_card hm1 0
        · exact single_fiber_card hm2 0
        · simp [Finset.card_univ, ZMod.card]
      simp_rw [hcard_j]
      have hprod : (∏ j : Fin n,
          (if j = j0 then p ^ (M - m₁) else if j = j1 then p ^ (M - m₂) else p ^ M)) =
          p ^ (M - m₁) * p ^ (M - m₂) * (p ^ M) ^ (n - 2) := by
        have hmem0 : j0 ∈ (univ : Finset (Fin n)) := mem_univ j0
        have hmem1 : j1 ∈ (univ.erase j0) := mem_erase.mpr ⟨hj_ne.symm, mem_univ j1⟩
        rw [← Finset.mul_prod_erase univ _ hmem0, if_pos rfl,
          ← Finset.mul_prod_erase (univ.erase j0) _ hmem1, if_neg hj_ne.symm, if_pos rfl]
        have hrest : ∀ j ∈ (univ.erase j0).erase j1,
            (if j = j0 then p ^ (M - m₁) else if j = j1 then p ^ (M - m₂) else p ^ M) = p ^ M := by
          intro j hj
          have h1 : j ≠ j1 := (mem_erase.mp hj).1
          have h0 : j ≠ j0 := (mem_erase.mp (mem_erase.mp hj).2).1
          simp [h0, h1]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const,
          Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem0,
          Finset.card_univ, Fintype.card_fin, show n - 1 - 1 = n - 2 by omega]
        ring
      rw [hprod, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
      have hpow_tot : (p : ℝ) ^ (n * M) = (p : ℝ) ^ M * (p : ℝ) ^ M * ((p : ℝ) ^ M) ^ (n - 2) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have : 2 * M + M * (n - 2) = M * n := by
          calc 2 * M + M * (n - 2) = M * (2 + (n - 2)) := by ring
            _ = M * n := by congr 1; omega
        linarith
      have hpm1 : (p : ℝ) ^ M = (p : ℝ) ^ m₁ * (p : ℝ) ^ (M - m₁) := by
        rw [← pow_add, Nat.add_sub_cancel' hm1]
      have hpm2 : (p : ℝ) ^ M = (p : ℝ) ^ m₂ * (p : ℝ) ^ (M - m₂) := by
        rw [← pow_add, Nat.add_sub_cancel' hm2]
      rw [hpow_tot]
      have hp0 : (p : ℝ) ≠ 0 := (p_pos (p := p)).ne'
      have hM_ne : ((p : ℝ) ^ M) ^ (n - 2) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp0)
      rw [mul_div_mul_right _ _ hM_ne,
        show (p : ℝ) ^ M * (p : ℝ) ^ M =
          ((p : ℝ) ^ m₁ * (p : ℝ) ^ (M - m₁)) * ((p : ℝ) ^ m₂ * (p : ℝ) ^ (M - m₂)) by
          rw [← hpm1, ← hpm2]]
      have hne1 : (p : ℝ) ^ (M - m₁) ≠ 0 := pow_ne_zero _ hp0
      have hne2 : (p : ℝ) ^ (M - m₂) ≠ 0 := pow_ne_zero _ hp0
      simp only [inv_pow]
      field_simp
    have hstr_coord : ∀ m₁ m₂ : ℕ,
        stratum2 p n (MvPolynomial.X j0) (MvPolynomial.X j1) m₁ m₂ =
          ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ m₁) * ((1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ m₂) := by
      intro m₁ m₂
      unfold stratum2; dsimp only
      rw [hcoord_joint m₁ m₂ _ (by omega),
        hcoord_joint (m₁ + 1) m₂ _ (by omega),
        hcoord_joint m₁ (m₂ + 1) _ (by omega),
        hcoord_joint (m₁ + 1) (m₂ + 1) _ (by omega)]
      simp only [pow_succ]; ring
    have h1d : ∀ s : ℂ, 0 < s.re →
        HasSum (fun m : ℕ ↦ ((1 - (p : ℂ)⁻¹) * ((p : ℂ)⁻¹) ^ m) * (p : ℂ) ^ (-(m : ℂ) * s))
          ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s))) := by
      intro s hs
      have hratio : ∀ m : ℕ, ((p : ℂ)⁻¹) ^ m * (p : ℂ) ^ (-(m : ℂ) * s) =
          ((p : ℂ) ^ (-(1 : ℂ) - s)) ^ m := fun m ↦ by
        rw [← Complex.cpow_nat_mul, show (p : ℂ)⁻¹ = (p : ℂ) ^ (-(1 : ℂ)) by rw [Complex.cpow_neg_one],
          ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ p_ne_zeroC]
        congr 1; ring
      have hnorm_lt : ‖(p : ℂ) ^ (-(1 : ℂ) - s)‖ < 1 := by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos (p_pos (p := p))]
        exact Real.rpow_lt_one_of_one_lt_of_neg p_gt_one (by simp; linarith)
      have hg := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left (1 - (p : ℂ)⁻¹)
      refine (hg.congr_fun fun m ↦ by rw [mul_assoc, hratio m]).trans_eq ?_
      ring
    have hsum_coord : Summable (fun m : ℕ × ℕ ↦
        (stratum2 p n (MvPolynomial.X j0) (MvPolynomial.X j1) m.1 m.2 : ℂ) *
          ((p : ℂ) ^ (-(m.1 : ℂ) * s₁) * (p : ℂ) ^ (-(m.2 : ℂ) * s₂))) := by
      have hg := (summable_geom_p (p := p) hs1).mul_of_nonneg (summable_geom_p (p := p) hs2)
        (fun _ ↦ pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
        (fun _ ↦ pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
      refine Summable.of_norm_bounded hg fun m ↦ ?_
      rw [hstr_coord m.1 m.2, norm_mul, norm_mul, Complex.norm_real,
        norm_p_cpow_neg m.1 hs1, norm_p_cpow_neg m.2 hs2]
      have hbd : |(1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.1 * ((1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.2)| ≤ 1 := by
        have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (p_gt_one (p := p)).le
        have h1 : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.1 := mul_nonneg (by linarith) (by positivity)
        have h2 : (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.1 ≤ 1 := by
          have := pow_le_one₀ (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹) hinv (n := m.1)
          nlinarith [inv_nonneg.mpr (p_pos (p := p)).le]
        have h3 : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.2 := mul_nonneg (by linarith) (by positivity)
        have h4 : (1 - (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ m.2 ≤ 1 := by
          have := pow_le_one₀ (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹) hinv (n := m.2)
          nlinarith [inv_nonneg.mpr (p_pos (p := p)).le]
        rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
      have hnn_g : 0 ≤ ((p : ℝ) ^ (-s₁.re)) ^ m.1 * ((p : ℝ) ^ (-s₂.re)) ^ m.2 :=
        mul_nonneg (pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
          (pow_nonneg (Real.rpow_nonneg (p_pos (p := p)).le _) _)
      rw [mul_assoc]
      exact mul_le_of_le_one_left hnn_g (by rwa [Real.norm_eq_abs, ← mul_assoc])
    rw [multiIgusaZeta2]
    change ∑' m : ℕ × ℕ, (stratum2 p n (MvPolynomial.X j0) (MvPolynomial.X j1) m.1 m.2 : ℂ) * _ = _
    rw [hsum_coord.tsum_prod]
    have hfac : ∀ m₁ : ℕ,
        (∑' m₂ : ℕ, (stratum2 p n (MvPolynomial.X j0) (MvPolynomial.X j1) m₁ m₂ : ℂ) *
          ((p : ℂ) ^ (-(m₁ : ℂ) * s₁) * (p : ℂ) ^ (-(m₂ : ℂ) * s₂))) =
        (((1 - (p : ℂ)⁻¹) * ((p : ℂ)⁻¹) ^ m₁) * (p : ℂ) ^ (-(m₁ : ℂ) * s₁)) *
          ((1 - (p : ℂ)⁻¹) / (1 - (p : ℂ) ^ (-(1 : ℂ) - s₂))) := fun m₁ ↦ by
      rw [← (h1d s₂ hs2).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun m₂ ↦ ?_
      rw [hstr_coord m₁ m₂]; push_cast; ring
    simp_rw [hfac, tsum_mul_right, (h1d s₁ hs1).tsum_eq]
