import OMAReductions.R_oeis_a127081_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace Kissing23

section Fischer

variable {d : ℕ}

/-- The factorial weight of a multi-index. -/
def multiFact (α : Fin d →₀ ℕ) : ℝ :=
  ∏ i : Fin d, ((α i).factorial : ℝ)

lemma multiFact_pos (α : Fin d →₀ ℕ) : 0 < multiFact α := by
  unfold multiFact
  refine Finset.prod_pos fun i _ => ?_
  exact_mod_cast Nat.factorial_pos (α i)

lemma multiFact_add_single (α : Fin d →₀ ℕ) (r : Fin d) :
    multiFact (α + Finsupp.single r (1 : ℕ)) = (α r + 1 : ℝ) * multiFact α := by
  unfold multiFact
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have h1 : (α + Finsupp.single r (1 : ℕ)) r = α r + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have hrest :
      ∏ x ∈ Finset.univ.erase r, (((α + Finsupp.single r (1 : ℕ)) x).factorial : ℝ) =
      ∏ x ∈ Finset.univ.erase r, ((α x).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ r := Finset.ne_of_mem_erase hx
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hrest, mul_assoc]

/-- The Fischer (Bombieri) inner product on real multivariate polynomials. -/
noncomputable def fischer (p q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ α ∈ p.support, multiFact α * p.coeff α * q.coeff α

lemma fischer_eq_sum_of_subset (p q : MvPolynomial (Fin d) ℝ)
    (s : Finset (Fin d →₀ ℕ)) (hs : p.support ⊆ s) :
    fischer p q = ∑ α ∈ s, multiFact α * p.coeff α * q.coeff α := by
  unfold fischer
  refine Finset.sum_subset hs fun α _ hα => ?_
  have hz : p.coeff α = 0 := notMem_support_iff.mp hα
  simp [hz]

lemma fischer_eq_sum_symm (p q : MvPolynomial (Fin d) ℝ)
    (s : Finset (Fin d →₀ ℕ)) (hs : q.support ⊆ s) :
    fischer p q = ∑ α ∈ s, multiFact α * p.coeff α * q.coeff α := by
  classical
  rw [fischer_eq_sum_of_subset p q (p.support ∪ s) Finset.subset_union_left]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_
  have hz : q.coeff α = 0 := by
    by_contra hne
    exact hα (hs (Finsupp.mem_support_iff.mpr hne))
  simp [hz]

lemma fischer_symm (p q : MvPolynomial (Fin d) ℝ) :
    fischer p q = fischer q p := by
  classical
  rw [fischer_eq_sum_of_subset p q (p.support ∪ q.support) Finset.subset_union_left,
      fischer_eq_sum_of_subset q p (p.support ∪ q.support) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma fischer_self_nonneg (p : MvPolynomial (Fin d) ℝ) : 0 ≤ fischer p p := by
  unfold fischer
  refine Finset.sum_nonneg fun α _ => ?_
  have h := le_of_lt (multiFact_pos α)
  rw [mul_assoc]
  exact mul_nonneg h (mul_self_nonneg _)

lemma fischer_zero_left (q : MvPolynomial (Fin d) ℝ) : fischer 0 q = 0 := by
  simp [fischer]

lemma fischer_zero_right (p : MvPolynomial (Fin d) ℝ) : fischer p 0 = 0 := by
  rw [fischer_symm, fischer_zero_left]

lemma fischer_add_left (p₁ p₂ q : MvPolynomial (Fin d) ℝ) :
    fischer (p₁ + p₂) q = fischer p₁ q + fischer p₂ q := by
  classical
  let s := p₁.support ∪ p₂.support
  have h12 : (p₁ + p₂).support ⊆ s := Finsupp.support_add
  rw [fischer_eq_sum_of_subset (p₁ + p₂) q s h12,
      fischer_eq_sum_of_subset p₁ q s Finset.subset_union_left,
      fischer_eq_sum_of_subset p₂ q s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_add]; ring

lemma fischer_add_right (p q₁ q₂ : MvPolynomial (Fin d) ℝ) :
    fischer p (q₁ + q₂) = fischer p q₁ + fischer p q₂ := by
  rw [fischer_symm, fischer_add_left, fischer_symm q₁ p, fischer_symm q₂ p]

lemma fischer_smul_left (c : ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    fischer (c • p) q = c * fischer p q := by
  classical
  rw [fischer_eq_sum_of_subset (c • p) q p.support Finsupp.support_smul,
      fischer_eq_sum_of_subset p q p.support Finset.Subset.rfl,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_smul, smul_eq_mul]; ring

lemma fischer_smul_right (c : ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    fischer p (c • q) = c * fischer p q := by
  rw [fischer_symm, fischer_smul_left, fischer_symm q p]

lemma fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (q : MvPolynomial (Fin d) ℝ) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, fischer_add_left, ih, Finset.sum_insert ha]

lemma fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin d) ℝ)
    (g : ι → MvPolynomial (Fin d) ℝ) :
    fischer p (∑ i ∈ s, g i) = ∑ i ∈ s, fischer p (g i) := by
  rw [fischer_symm, fischer_sum_left]
  refine Finset.sum_congr rfl fun i _ => fischer_symm _ _

lemma fischer_C_mul_left (c : ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    fischer (C c * p) q = c * fischer p q := by
  rw [C_mul', fischer_smul_left]

lemma fischer_C_mul_right (c : ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    fischer p (C c * q) = c * fischer p q := by
  rw [C_mul', fischer_smul_right]

lemma fischer_X_mul_adjoint (r : Fin d) (p q : MvPolynomial (Fin d) ℝ) :
    fischer (X r * p) q = fischer p (pderiv r q) := by
  classical
  let s := p.support
  have hsup : (X r * p).support ⊆ s.image (fun β => β + Finsupp.single r (1 : ℕ)) := by
    intro α hα
    have hne : (X r * p).coeff α ≠ 0 := mem_support_iff.mp hα
    rw [coeff_X_mul'] at hne
    split_ifs at hne with hr
    · refine Finset.mem_image.mpr ⟨α - Finsupp.single r (1 : ℕ), mem_support_iff.mpr hne, ?_⟩
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hj : j = r
      · subst hj
        rw [Finsupp.single_eq_same]
        have hpos : 0 < α j := Finsupp.mem_support_iff.mp hr |> Nat.pos_of_ne_zero
        omega
      · rw [Finsupp.single_eq_of_ne hj]; omega
    · exact absurd rfl hne
  rw [fischer_eq_sum_of_subset (X r * p) q _ hsup,
      fischer_eq_sum_of_subset p (pderiv r q) s Finset.Subset.rfl]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun β _ => ?_
    have hcoeff : (X r * p).coeff (β + Finsupp.single r (1 : ℕ)) = p.coeff β := by
      rw [coeff_X_mul']
      have hmem : r ∈ (β + Finsupp.single r (1 : ℕ)).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [if_pos hmem, add_tsub_cancel_right]
    rw [multiFact_add_single, hcoeff, coeff_pderiv]
    ring
  · intro a _ b _ hab
    exact add_right_cancel hab

/-- The Laplacian differential operator. -/
noncomputable def laplacian (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ r : Fin d, pderiv r (pderiv r p)

/-- Multiplication by the squared norm polynomial. -/
noncomputable def mulR2 (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  (∑ r : Fin d, (X r : MvPolynomial (Fin d) ℝ) ^ 2) * p

lemma fischer_mulR2_adjoint (p q : MvPolynomial (Fin d) ℝ) :
    fischer (mulR2 p) q = fischer p (laplacian q) := by
  unfold mulR2 laplacian
  rw [Finset.sum_mul, fischer_sum_left, fischer_sum_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, mul_assoc, fischer_X_mul_adjoint, fischer_X_mul_adjoint]

lemma fischer_mulR2_iterate_adjoint (m : ℕ) (p q : MvPolynomial (Fin d) ℝ) :
    fischer (mulR2^[m] p) q = fischer p (laplacian^[m] q) := by
  induction m generalizing p q with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, fischer_mulR2_adjoint, ih]

lemma laplacian_add (p q : MvPolynomial (Fin d) ℝ) :
    laplacian (p + q) = laplacian p + laplacian q := by
  unfold laplacian
  simp only [map_add, Finset.sum_add_distrib]

lemma laplacian_smul (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    laplacian (c • p) = c • laplacian p := by
  unfold laplacian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.map_smul, Derivation.map_smul]

lemma laplacian_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    laplacian (∑ i ∈ s, f i) = ∑ i ∈ s, laplacian (f i) := by
  unfold laplacian
  simp only [map_sum]
  exact Finset.sum_comm

lemma mulR2_add (p q : MvPolynomial (Fin d) ℝ) :
    mulR2 (p + q) = mulR2 p + mulR2 q := by
  unfold mulR2; ring

lemma mulR2_smul (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    mulR2 (c • p) = c • mulR2 p := by
  unfold mulR2
  rw [Algebra.smul_def, Algebra.smul_def]; ring

/-- Euler's identity for a homogeneous polynomial. -/
lemma euler_identity {j : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous j) :
    ∑ r : Fin d, X r * pderiv r p = (j : ℝ) • p := by
  ext α
  rw [coeff_sum, coeff_smul, smul_eq_mul]
  have hterm (r : Fin d) : (X r * pderiv r p).coeff α = (α r : ℝ) * p.coeff α := by
    rw [coeff_X_mul']
    split_ifs with hr
    · rw [coeff_pderiv]
      have hpos : 0 < α r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
      have heq : (α - Finsupp.single r (1 : ℕ)) + Finsupp.single r (1 : ℕ) = α := by
        ext i
        rw [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hi : i = r
        · subst hi; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hi]; omega
      have hval : (α - Finsupp.single r (1 : ℕ)) r + 1 = α r := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [heq]
      have hcast : ((α - Finsupp.single r (1 : ℕ)) r : ℝ) + 1 = (α r : ℝ) := by
        exact_mod_cast hval
      rw [hcast, mul_comm]
    · have h0 : α r = 0 := by
        by_contra hne
        exact hr (Finsupp.mem_support_iff.mpr hne)
      simp [h0]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hpc : p.coeff α = 0
  · simp [hpc]
  · have hdeg : α.sum (fun _ k => k) = j := by
      have := hp hpc
      simpa [Finsupp.weight_apply] using this
    have hsum : (∑ r : Fin d, (α r : ℝ)) = (j : ℝ) := by
      have hnat : ∑ r : Fin d, α r = j := by
        rw [← hdeg]
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact_mod_cast hnat
    rw [hsum]

lemma isHomogeneous_mulR2 {j : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous j) :
    (mulR2 p).IsHomogeneous (j + 2) := by
  unfold mulR2
  have hr2 : (∑ r : Fin d, (X r : MvPolynomial (Fin d) ℝ) ^ 2).IsHomogeneous 2 := by
    refine IsHomogeneous.sum _ _ _ fun r _ => ?_
    simpa [sq] using (isHomogeneous_X ℝ r).mul (isHomogeneous_X ℝ r)
  simpa [add_comm] using hr2.mul hp

lemma isHomogeneous_mulR2_iterate (m : ℕ) {j : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous j) :
    (mulR2^[m] p).IsHomogeneous (j + 2 * m) := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := isHomogeneous_mulR2 ih
    simpa [Nat.mul_succ, add_assoc] using this

/-- Commutator `[laplacian, mulR2]` on a homogeneous polynomial of degree `j`. -/
lemma laplacian_mulR2 {j : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous j) :
    laplacian (mulR2 p) = mulR2 (laplacian p) + (4 * (j : ℝ) + 2 * (d : ℝ)) • p := by
  have hp2 (r : Fin d) : pderiv r ((X r : MvPolynomial (Fin d) ℝ) ^ 2) = 2 * X r := by
    rw [sq, pderiv_mul, pderiv_X, Pi.single_eq_same]; ring
  have h1 (r s : Fin d) :
      pderiv r (pderiv r ((X s : MvPolynomial (Fin d) ℝ) ^ 2 * p)) =
      (if r = s then (2 : ℝ) • p + (4 : ℝ) • (X r * pderiv r p) else 0) +
      (X s) ^ 2 * pderiv r (pderiv r p) := by
    by_cases hrs : r = s
    · subst hrs
      simp only [if_true]
      have h2c : pderiv r (2 : MvPolynomial (Fin d) ℝ) = 0 := by
        change pderiv r (C (2 : ℝ)) = 0
        exact pderiv_C
      rw [pderiv_mul, hp2, map_add, pderiv_mul, pderiv_mul, h2c, pderiv_X, Pi.single_eq_same,
          pderiv_mul, hp2, Algebra.smul_def, Algebra.smul_def]
      simp only [map_ofNat]
      ring
    · simp only [if_neg hrs, zero_add]
      have hz : pderiv r ((X s : MvPolynomial (Fin d) ℝ) ^ 2) = 0 := by
        rw [sq, pderiv_mul, pderiv_X, Pi.single_eq_of_ne (Ne.symm hrs)]; ring
      rw [pderiv_mul, hz, zero_mul, zero_add, pderiv_mul, hz, zero_mul, zero_add]
  unfold laplacian mulR2
  have hsum :
      ∑ r : Fin d, pderiv r (pderiv r ((∑ s : Fin d, (X s : MvPolynomial (Fin d) ℝ) ^ 2) * p)) =
      ∑ r : Fin d, ∑ s : Fin d, pderiv r (pderiv r ((X s : MvPolynomial (Fin d) ℝ) ^ 2 * p)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, map_sum, map_sum]
  rw [hsum]
  simp_rw [h1, Finset.sum_add_distrib]
  have hleft :
      ∑ r : Fin d, ∑ s : Fin d, (if r = s then (2 : ℝ) • p + (4 : ℝ) • (X r * pderiv r p) else 0) =
      (4 * (j : ℝ) + 2 * (d : ℝ)) • p := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
    rw [euler_identity hp, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  have hright :
      ∑ r : Fin d, ∑ s : Fin d, (X s : MvPolynomial (Fin d) ℝ) ^ 2 * pderiv r (pderiv r p) =
      (∑ s : Fin d, (X s : MvPolynomial (Fin d) ℝ) ^ 2) * ∑ r : Fin d, pderiv r (pderiv r p) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [hleft, hright, add_comm]

lemma mulR2_iterate_smul (m : ℕ) (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    mulR2^[m] (c • p) = c • mulR2^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mulR2_smul]

lemma laplacian_mulR2_iterate (m : ℕ) {j : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous j) :
    laplacian (mulR2^[m] p) =
      mulR2^[m] (laplacian p) +
      (2 * (m : ℝ) * (2 * (j : ℝ) + (d : ℝ) + 2 * (m : ℝ) - 2)) • mulR2^[m - 1] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', laplacian_mulR2 (isHomogeneous_mulR2_iterate m hp), ih,
        mulR2_add, mulR2_smul]
    cases m with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, zero_mul, zero_smul,
        add_zero, Nat.add_sub_cancel]
      congr 2; ring
    | succ m =>
      have hmul_iter : mulR2 (mulR2^[m] p) = mulR2^[m + 1] p :=
        (Function.iterate_succ_apply' mulR2 m p).symm
      rw [Nat.add_sub_cancel, hmul_iter, add_assoc, ← add_smul]
      simp only [Function.iterate_succ_apply', Nat.add_sub_cancel]
      congr 2
      push_cast; ring

/-- Linear form associated to a vector. -/
noncomputable def linForm (u : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ r : Fin d, C (u r) * X r

lemma isHomogeneous_linForm (u : Fin d → ℝ) : (linForm u).IsHomogeneous 1 := by
  unfold linForm
  refine IsHomogeneous.sum _ _ _ fun r _ => ?_
  simpa using (isHomogeneous_C (Fin d) (u r)).mul (isHomogeneous_X ℝ r)

lemma isHomogeneous_linForm_pow (u : Fin d → ℝ) (k : ℕ) : (linForm u ^ k).IsHomogeneous k := by
  simpa using (isHomogeneous_linForm u).pow k

lemma pderiv_linForm (u : Fin d → ℝ) (r : Fin d) :
    pderiv r (linForm u) = C (u r) := by
  unfold linForm
  rw [map_sum]
  rw [Finset.sum_eq_single r]
  · rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X, Pi.single_eq_same, mul_one]
  · intro s _ hsr
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X,
      Pi.single_eq_of_ne hsr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma pderiv_linForm_pow (u : Fin d → ℝ) (r : Fin d) (k : ℕ) :
    pderiv r (linForm u ^ k) = (k : ℝ) • (C (u r) * linForm u ^ (k - 1)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pderiv_pow, pderiv_linForm]
    simp only [Nat.add_sub_cancel, Algebra.smul_def, map_natCast]
    ring

lemma laplacian_linForm_pow (u : Fin d → ℝ) (k : ℕ) :
    laplacian (linForm u ^ k) =
      ((k : ℝ) * ((k : ℝ) - 1) * ∑ r : Fin d, u r ^ 2) • linForm u ^ (k - 2) := by
  unfold laplacian
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [pderiv_linForm]
    | succ k =>
      have hterm (r : Fin d) :
          pderiv r (pderiv r (linForm u ^ (k + 2))) =
          ((k + 2 : ℝ) * (k + 1 : ℝ) * u r ^ 2) • linForm u ^ k := by
        rw [pderiv_linForm_pow]
        simp only [Derivation.map_smul, pderiv_mul, pderiv_C, zero_mul,
          zero_add, pderiv_linForm_pow]
        have hsub1 : k + 2 - 1 = k + 1 := by omega
        have hsub2 : k + 1 - 1 = k := by omega
        rw [hsub1, hsub2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        simp only [map_mul, map_add, map_natCast, map_one, map_ofNat, map_pow, algebraMap_eq]
        push_cast
        ring
      simp_rw [hterm, ← Finset.sum_smul]
      rw [← Finset.mul_sum]
      congr 1; push_cast; ring

lemma laplacian_linForm_pow_unit {u : Fin d → ℝ} (hu : ∑ r : Fin d, u r ^ 2 = 1) (k : ℕ) :
    laplacian (linForm u ^ k) = ((k : ℝ) * ((k : ℝ) - 1)) • linForm u ^ (k - 2) := by
  rw [laplacian_linForm_pow, hu, mul_one]

lemma laplacian_iterate_linForm_pow_unit {u : Fin d → ℝ} (hu : ∑ r : Fin d, u r ^ 2 = 1)
    (k m : ℕ) (hm : 2 * m ≤ k) :
    laplacian^[m] (linForm u ^ k) =
      ((k.factorial : ℝ) / ((k - 2 * m).factorial : ℝ)) • linForm u ^ (k - 2 * m) := by
  induction m with
  | zero =>
    have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    simp [div_self hf]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), laplacian_smul, laplacian_linForm_pow_unit hu,
        smul_smul]
    have hsub : k - 2 * m - 2 = k - 2 * (m + 1) := by omega
    rw [hsub]
    congr 1
    set r := k - 2 * (m + 1)
    have hr : k - 2 * m = r + 2 := by omega
    rw [hr, Nat.factorial_succ, Nat.factorial_succ]
    have hfr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    push_cast
    field_simp [hfr]
    ring

lemma fischer_linForm_pow (u v : Fin d → ℝ) (k : ℕ) :
    fischer (linForm u ^ k) (linForm v ^ k) =
      (k.factorial : ℝ) * (∑ r : Fin d, u r * v r) ^ k := by
  induction k with
  | zero =>
    simp [fischer, multiFact]
  | succ k ih =>
    rw [show linForm u ^ (k + 1) = (∑ r : Fin d, C (u r) * X r) * linForm u ^ k from by
          rw [pow_succ', linForm],
        Finset.sum_mul, fischer_sum_left]
    have hterm (r : Fin d) :
        fischer (C (u r) * X r * linForm u ^ k) (linForm v ^ (k + 1)) =
        (k + 1 : ℝ) * (u r * v r) * fischer (linForm u ^ k) (linForm v ^ k) := by
      rw [mul_assoc, fischer_C_mul_left, fischer_X_mul_adjoint, pderiv_linForm_pow,
          fischer_smul_right, fischer_C_mul_right, Nat.add_sub_cancel]
      push_cast
      ring
    have hsum_eq :
        ∑ r : Fin d, fischer (C (u r) * X r * linForm u ^ k) (linForm v ^ (k + 1)) =
        ∑ r : Fin d, (k + 1 : ℝ) * (u r * v r) * fischer (linForm u ^ k) (linForm v ^ k) :=
      Finset.sum_congr rfl fun r _ => hterm r
    rw [hsum_eq, ← Finset.sum_mul, ← Finset.mul_sum, ih, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- The harmonic projection coefficients for dimension `d` and degree `k`. -/
noncomputable def alpha (d k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    -((k - 2 * m : ℝ) * (k - 2 * m - 1 : ℝ)) /
      (2 * (m + 1 : ℝ) * (d + 2 * k - 2 * m - 4 : ℝ)) * alpha d k m

/-- The zonal polynomial of degree `k` in dimension `d`. -/
noncomputable def zonalPoly (d k : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), alpha d k m * t ^ (k - 2 * m)

/-- The harmonic projection of `linForm u ^ k`. -/
noncomputable def harmonicProj (d k : ℕ) (u : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ Finset.range (k / 2 + 1), alpha d k m • mulR2^[m] (linForm u ^ (k - 2 * m))

lemma laplacian_harmonicProj_eq_zero (hd : 1 ≤ d) (k : ℕ) {u : Fin d → ℝ}
    (hu : ∑ r : Fin d, u r ^ 2 = 1) :
    laplacian (harmonicProj d k u) = 0 := by
  unfold harmonicProj
  rw [laplacian_sum]
  let N := k / 2
  have hterm (m : ℕ) (hm : m ≤ N) :
      laplacian (alpha d k m • mulR2^[m] (linForm u ^ (k - 2 * m))) =
      (alpha d k m * ((k - 2 * m : ℝ) * (k - 2 * m - 1 : ℝ))) •
        mulR2^[m] (linForm u ^ (k - 2 * m - 2)) +
      (if m = 0 then 0 else
        (alpha d k m * (2 * (m : ℝ) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 2))) •
          mulR2^[m - 1] (linForm u ^ (k - 2 * m))) := by
    rw [laplacian_smul, laplacian_mulR2_iterate m (isHomogeneous_linForm_pow u (k - 2 * m)),
        laplacian_linForm_pow_unit hu, mulR2_iterate_smul, smul_add, smul_smul, smul_smul]
    have hcast : ((k - 2 * m : ℕ) : ℝ) = (k : ℝ) - 2 * (m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    congr 1
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, if_false]; congr 1; ring
  have hsum_eq :
      ∑ m ∈ Finset.range (N + 1),
        laplacian (alpha d k m • mulR2^[m] (linForm u ^ (k - 2 * m))) =
      ∑ m ∈ Finset.range (N + 1),
        (alpha d k m * ((k - 2 * m : ℝ) * (k - 2 * m - 1 : ℝ))) •
          mulR2^[m] (linForm u ^ (k - 2 * m - 2)) +
      ∑ m ∈ Finset.range N,
        (alpha d k (m + 1) * (2 * (m + 1 : ℝ) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4))) •
          mulR2^[m] (linForm u ^ (k - 2 * m - 2)) := by
    trans ∑ m ∈ Finset.range (N + 1),
        ((alpha d k m * ((k - 2 * m : ℝ) * (k - 2 * m - 1 : ℝ))) •
          mulR2^[m] (linForm u ^ (k - 2 * m - 2)) +
        (if m = 0 then 0 else
          (alpha d k m * (2 * (m : ℝ) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 2))) •
            mulR2^[m - 1] (linForm u ^ (k - 2 * m))))
    · refine Finset.sum_congr rfl fun m hm => hterm m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    · rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [if_true, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsub : k - 2 * (m + 1) = k - 2 * m - 2 := by omega
      rw [hsub]
      congr 1
      push_cast; ring
  rw [hsum_eq, Finset.sum_range_succ]
  have hlast : (k - 2 * N : ℝ) * (k - 2 * N - 1 : ℝ) = 0 := by
    have hlt : k - 2 * N ≤ 1 := by omega
    have : k - 2 * N = 0 ∨ k - 2 * N = 1 := by omega
    rcases this with h | h
    · have : (k : ℝ) - 2 * (N : ℝ) = 0 := by
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
      rw [this]; ring
    · have : (k : ℝ) - 2 * (N : ℝ) = 1 := by
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
      rw [this]; ring
  rw [hlast, mul_zero, zero_smul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_lt : m < N := Finset.mem_range.mp hm
  have hden1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
  have hden2 : ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4) ≠ 0 := by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hk' : 2 * (m : ℝ) + 2 ≤ (k : ℝ) := by
      have : 2 * (m + 1) ≤ k := by omega
      exact_mod_cast this
    linarith
  rw [← add_smul]
  suffices h0 :
      alpha d k m * (((k : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) - 2 * (m : ℝ) - 1)) +
      alpha d k (m + 1) * (2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4)) = 0 by
    rw [h0, zero_smul]
  rw [alpha]
  have hden : (2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4)) ≠ 0 :=
    mul_ne_zero hden1 hden2
  rw [show (d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4 =
    (d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4 from rfl]
  calc
    alpha d k m * (((k : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) - 2 * (m : ℝ) - 1)) +
      -(((k : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) - 2 * (m : ℝ) - 1)) /
        (2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4)) *
        alpha d k m *
        (2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4))
        = alpha d k m * (((k : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) - 2 * (m : ℝ) - 1)) +
          (-(((k : ℝ) - 2 * (m : ℝ)) * ((k : ℝ) - 2 * (m : ℝ) - 1)) * alpha d k m) *
          ((2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4)) /
            (2 * ((m : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (m : ℝ) - 4))) := by ring
    _ = 0 := by rw [div_self hden]; ring

lemma fischer_harmonicProj (hd : 1 ≤ d) (k : ℕ) {u v : Fin d → ℝ}
    (hu : ∑ r : Fin d, u r ^ 2 = 1) (hv : ∑ r : Fin d, v r ^ 2 = 1) :
    fischer (harmonicProj d k u) (harmonicProj d k v) =
      (k.factorial : ℝ) * zonalPoly d k (∑ r : Fin d, u r * v r) := by
  have hlapv : laplacian (harmonicProj d k v) = 0 := laplacian_harmonicProj_eq_zero hd k hv
  have hkill : fischer (harmonicProj d k u) (harmonicProj d k v) =
      fischer (linForm u ^ k) (harmonicProj d k v) := by
    unfold harmonicProj
    rw [fischer_sum_left, Finset.sum_range_succ']
    simp only [alpha, one_smul, Function.iterate_zero_apply, Nat.mul_zero, Nat.sub_zero]
    rw [Finset.sum_eq_zero]
    · ring
    · intro m _
      rw [fischer_smul_left, Function.iterate_succ_apply', fischer_mulR2_adjoint,
          show (∑ m ∈ Finset.range (k / 2 + 1),
            alpha d k m • mulR2^[m] (linForm v ^ (k - 2 * m))) = harmonicProj d k v from rfl,
          hlapv, fischer_zero_right, mul_zero]
  rw [hkill]
  unfold harmonicProj zonalPoly
  rw [fischer_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : 2 * m ≤ k := by
    have := Finset.mem_range.mp hm
    omega
  rw [fischer_smul_right, fischer_symm, fischer_mulR2_iterate_adjoint, fischer_symm,
      laplacian_iterate_linForm_pow_unit hu k m hm_le, fischer_smul_left,
      fischer_linForm_pow]
  have hfac : ((k - 2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [hfac]

/-- Positive definiteness of the zonal polynomial `zonalPoly d k` on the unit sphere. -/
theorem zonalPoly_psd (hd : 1 ≤ d) (k : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → Fin d → ℝ) (hu : ∀ i, ∑ r : Fin d, u i r ^ 2 = 1) :
    0 ≤ ∑ i : ι, ∑ j : ι, zonalPoly d k (∑ r : Fin d, u i r * u j r) := by
  have hnonneg :
      0 ≤ fischer (∑ i : ι, harmonicProj d k (u i)) (∑ i : ι, harmonicProj d k (u i)) :=
    fischer_self_nonneg _
  rw [fischer_sum_left] at hnonneg
  simp_rw [fischer_sum_right] at hnonneg
  have heq :
      ∑ i : ι, ∑ j : ι, fischer (harmonicProj d k (u i)) (harmonicProj d k (u j)) =
      (k.factorial : ℝ) * ∑ i : ι, ∑ j : ι, zonalPoly d k (∑ r : Fin d, u i r * u j r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact fischer_harmonicProj hd k (hu i) (hu j)
  rw [heq] at hnonneg
  have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact nonneg_of_mul_nonneg_right hnonneg hfk

end Fischer

section Dim23

/-- The Leech-type degree-10 Delsarte polynomial. -/
noncomputable def f10 (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 * (t - 1 / 2)

lemma f10_nonpos {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1 / 2) : f10 t ≤ 0 := by
  unfold f10
  have h1 : 0 ≤ t + 1 := by linarith
  have h2 : t - 1 / 2 ≤ 0 := by linarith
  have hs : 0 ≤ (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 := by positivity
  have h12 : (t + 1) * (t - 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
  nlinarith

/-- Explicit positive rational Delsarte coefficients for `d = 23`. -/
noncomputable def c23 (k : Fin 11) : ℝ :=
  match k.val with
  | 0 => 143447 / 9527961600
  | 1 => 14489 / 46028800
  | 2 => 1751 / 698368
  | 3 => 298293 / 20252672
  | 4 => 19737 / 349184
  | 5 => 5229 / 28160
  | 6 => 20561 / 47360
  | 7 => 531 / 592
  | 8 => 133 / 104
  | 9 => 3 / 2
  | _ => 1

lemma c23_nonneg (k : Fin 11) : 0 ≤ c23 k := by
  fin_cases k <;> norm_num [c23]

lemma f10_eq_zonal_sum (t : ℝ) :
    f10 t = ∑ k : Fin 11, c23 k * zonalPoly 23 k.val t := by
  unfold f10 zonalPoly
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ, add_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [c23, alpha]
  ring

/-- Delsarte upper bound: at most 144,855 unit vectors in `ℝ²³` with pairwise inner product ≤ 1/2. -/
theorem kissing23_bound (u : Fin 144856 → Fin 23 → ℝ)
    (hu : ∀ i, ∑ r : Fin 23, u i r ^ 2 = 1)
    (hsep : ∀ i j, i ≠ j → ∑ r : Fin 23, u i r * u j r ≤ 1 / 2) : False := by
  have hlo (i j : Fin 144856) : -1 ≤ ∑ r : Fin 23, u i r * u j r := by
    have hsq : 0 ≤ ∑ r : Fin 23, (u i r + u j r) ^ 2 :=
      Finset.sum_nonneg fun r _ => sq_nonneg _
    have hexp : ∑ r : Fin 23, (u i r + u j r) ^ 2 =
        (∑ r : Fin 23, u i r ^ 2) + 2 * (∑ r : Fin 23, u i r * u j r) +
        (∑ r : Fin 23, u j r ^ 2) := by
      simp_rw [add_sq, mul_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hu i, hu j]
  have hlower :
      (144856 : ℝ) ^ 2 * c23 0 ≤
        ∑ i : Fin 144856, ∑ j : Fin 144856, f10 (∑ r : Fin 23, u i r * u j r) := by
    simp_rw [f10_eq_zonal_sum]
    calc
      (144856 : ℝ) ^ 2 * c23 0
          = ∑ _i : Fin 144856, ∑ _j : Fin 144856, c23 0 * zonalPoly 23 0 0 := by
              simp [zonalPoly, alpha]; ring
      _ ≤ ∑ k : Fin 11, c23 k *
            ∑ i : Fin 144856, ∑ j : Fin 144856, zonalPoly 23 k.val (∑ r : Fin 23, u i r * u j r) := by
              have h0 :
                  c23 0 * ∑ i : Fin 144856, ∑ j : Fin 144856,
                    zonalPoly 23 0 (∑ r : Fin 23, u i r * u j r) =
                  ∑ _i : Fin 144856, ∑ _j : Fin 144856, c23 0 * zonalPoly 23 0 0 := by
                simp [zonalPoly, alpha]; ring
              conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, h0]
              have hrest :
                  0 ≤ ∑ k : Fin 10, c23 k.succ *
                    ∑ i : Fin 144856, ∑ j : Fin 144856,
                      zonalPoly 23 k.succ.val (∑ r : Fin 23, u i r * u j r) := by
                refine Finset.sum_nonneg fun k _ => ?_
                exact mul_nonneg (c23_nonneg k.succ)
                  (zonalPoly_psd (by norm_num) k.succ.val u hu)
              linarith
      _ = ∑ i : Fin 144856, ∑ j : Fin 144856,
            ∑ k : Fin 11, c23 k * zonalPoly 23 k.val (∑ r : Fin 23, u i r * u j r) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
  have hupper :
      ∑ i : Fin 144856, ∑ j : Fin 144856, f10 (∑ r : Fin 23, u i r * u j r) ≤
        (144856 : ℝ) * f10 1 := by
    calc
      ∑ i : Fin 144856, ∑ j : Fin 144856, f10 (∑ r : Fin 23, u i r * u j r)
          ≤ ∑ i : Fin 144856, f10 (∑ r : Fin 23, u i r * u i r) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              have hoff :
                  ∑ j ∈ Finset.univ.erase i, f10 (∑ r : Fin 23, u i r * u j r) ≤ 0 := by
                refine Finset.sum_nonpos fun j hj => ?_
                exact f10_nonpos (hlo i j) (hsep i j (Finset.ne_of_mem_erase hj).symm)
              linarith
      _ = (144856 : ℝ) * f10 1 := by
              have hdiag (i : Fin 144856) : ∑ r : Fin 23, u i r * u i r = 1 := by
                simpa only [sq] using hu i
              simp [hdiag]
  have hcomb : (144856 : ℝ) ^ 2 * c23 0 ≤ (144856 : ℝ) * f10 1 := le_trans hlower hupper
  norm_num [c23, f10] at hcomb

end Dim23

end Kissing23

theorem OMA.solution : OMA.R_oeis_a127081_R1_H2_R1.H2 := by
  rintro ⟨y, n, hy, hn, hflat⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 24)) := LinearMap.ker n
  have hdim : Module.finrank ℝ K = 23 := by
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range n) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      by_contra! hall
      apply hn
      ext x
      have hx : (⟨n x, ⟨x, rfl⟩⟩ : LinearMap.range n) = 0 := hall _
      exact congrArg Subtype.val hx
    have hrange_le : Module.finrank ℝ (LinearMap.range n) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range n)
    have hrange : Module.finrank ℝ (LinearMap.range n) = 1 := by omega
    have hrank := LinearMap.finrank_range_add_finrank_ker n
    have hfin24 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 24)) = 24 := finrank_euclideanSpace_fin
    change Module.finrank ℝ (LinearMap.range n) + Module.finrank ℝ K =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 24)) at hrank
    rw [hfin24, hrange] at hrank
    omega
  let e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 23) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hdim)).repr
  let u (i : Fin 144856) : Fin 23 → ℝ :=
    fun r => e ⟨(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23), by
      show n ((2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23)) = 0
      rw [map_smul, hflat i, smul_zero]⟩ r
  have hu (i : Fin 144856) : ∑ r : Fin 23, u i r ^ 2 = 1 := by
    have hnorm : ‖(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, (hy.1 i).2]
      norm_num
    have hnorm_e : ‖e ⟨(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23), by
        show n ((2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23)) = 0
        rw [map_smul, hflat i, smul_zero]⟩‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hnorm
    have hsq := EuclideanSpace.norm_sq_eq (e ⟨(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23), by
      show n ((2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23)) = 0
      rw [map_smul, hflat i, smul_zero]⟩)
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [hnorm_e, one_pow] at hsq
    exact hsq.symm
  have hsep (i j : Fin 144856) (hij : i ≠ j) :
      ∑ r : Fin 23, u i r * u j r ≤ 1 / 2 := by
    let vi : K := ⟨(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23), by
      show n ((2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23)) = 0
      rw [map_smul, hflat i, smul_zero]⟩
    let vj : K := ⟨(2 : ℝ)⁻¹ • (y j - OMA.S_oeis_a127081.c 23), by
      show n ((2 : ℝ)⁻¹ • (y j - OMA.S_oeis_a127081.c 23)) = 0
      rw [map_smul, hflat j, smul_zero]⟩
    have hdist : 1 ≤ ∑ r : Fin 23, (u i r - u j r) ^ 2 := by
      have hd : 1 ≤ dist (y i) (y j) / 2 := by linarith [hy.2 i j hij]
      have hnv : 1 ≤ ‖vi - vj‖ := by
        change 1 ≤ ‖(2 : ℝ)⁻¹ • (y i - OMA.S_oeis_a127081.c 23) -
          (2 : ℝ)⁻¹ • (y j - OMA.S_oeis_a127081.c 23)‖
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        linarith
      have hne : 1 ≤ ‖e vi - e vj‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hnv
      have hsq : 1 ≤ ‖e vi - e vj‖ ^ 2 := by nlinarith
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at hsq
      exact hsq
    have hexp : ∑ r : Fin 23, (u i r - u j r) ^ 2 =
        (∑ r : Fin 23, u i r ^ 2) - 2 * (∑ r : Fin 23, u i r * u j r) +
        (∑ r : Fin 23, u j r ^ 2) := by
      simp_rw [sub_sq, mul_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hu i, hu j]
  exact Kissing23.kissing23_bound u hu hsep
