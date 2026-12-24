import OMAReductions.R_Arxiv_id2303_01089_conjecture_1_3_R1

/-!
# The two dilation conjecture and growth of positive definite sequences

This reduction is for the Fourier step of the reduction by @IvanWest33.
It constructs the difference law of two independent points and applies
dominated convergence to the Cesaro means. The sequence of squared
Fourier magnitudes is positive definite, invariant under both dilations
and has zero mean. For a nonzero coefficient at k, exponential_mass
proves a power lower bound at every scale by a Riesz product on the
frequencies k, k p^2, k p^4, ... . Only p-invariance is needed for it.

H1 asks for a strict saving over the full interval length along a
subsequence. H2 asks to improve such a saving to arbitrarily small
exponents. Both concern real sequences on the integers. Neither uses
measures or assumes vanishing of individual coefficients.
-/

open MeasureTheory Filter AddCircle UnitAddCircle
open scoped Topology ComplexConjugate BigOperators
open Arxiv.id2303_01089
noncomputable section

namespace OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1_H2_R1

/-- Exclude maximal growth on all sufficiently large scales for a
Cesaro-null positive definite sequence with two dilations. -/
def H1 : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → Nat.MultiplicativelyIndependent p q →
    ∀ r : ℤ → ℝ, r 0 = 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
    (∀ i, r (-i) = r i) →
    (∀ s : Finset ℤ, ∀ w : ℤ → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * r (i-j)) →
    (∀ i, r ((p:ℤ)*i) = r i) → (∀ i, r ((q:ℤ)*i) = r i) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, r j) atTop (𝓝 0) →
    ∀ k : ℤ, 0 < k →
    let A := fun n : ℕ => ∑ j ∈ Finset.Icc (-(k*(p:ℤ)^(2*n))) (k*(p:ℤ)^(2*n)), r j
    ∃ c : ℝ, 1 ≤ c ∧ c < (p:ℝ)^2 ∧ ∀ N : ℕ, ∃ n ≥ N, A n ≤ c^n

/-- A growth gap for positive definite sequences invariant under two dilations.
A subsequential saving in the exponent allows arbitrarily small exponents. -/
def H2 : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → Nat.MultiplicativelyIndependent p q →
    ∀ r : ℤ → ℝ, r 0 = 1 → (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
    (∀ i, r (-i) = r i) →
    (∀ s : Finset ℤ, ∀ w : ℤ → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * r (i-j)) →
    (∀ i, r ((p:ℤ)*i) = r i) → (∀ i, r ((q:ℤ)*i) = r i) →
    ∀ k : ℤ, 0 < k →
    let A := fun n : ℕ => ∑ j ∈ Finset.Icc (-(k*(p:ℤ)^(2*n))) (k*(p:ℤ)^(2*n)), r j
    (∃ c : ℝ, 1 ≤ c ∧ c < (p:ℝ)^2 ∧ ∀ N : ℕ, ∃ n ≥ N, A n ≤ c^n) →
    ∀ b : ℝ, 1 < b → ∃ n : ℕ, A n < b^n

lemma cint {E : Type} [NormedAddCommGroup E] {ν : Measure UnitAddCircle}
    [IsFiniteMeasure ν] {f : UnitAddCircle → E} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

lemma cc (k : ℤ) : Continuous (fun x : UnitAddCircle => (fourier k x).re) :=
  Complex.continuous_re.comp (fourier k).continuous

lemma cb (k : ℤ) (x : UnitAddCircle) : |(fourier k x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

lemma char_mul (a b : ℤ) (x : UnitAddCircle) :
    (fourier (a+b) x).re + (fourier (a-b) x).re =
      2 * (fourier a x).re * (fourier b x).re := by
  rw [sub_eq_add_neg, fourier_add, fourier_add, fourier_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma invariant {μ : Measure UnitAddCircle} {p : ℕ}
    (h : MeasurePreserving (Tn p) μ μ) (k : ℤ) :
    (∫ x, fourier ((p:ℤ)*k) x ∂μ) = ∫ x, fourier k x ∂μ := by
  have he : (∫ x, fourier k (Tn p x) ∂μ) = ∫ x, fourier k x ∂μ := by
    rw [← integral_map h.measurable.aemeasurable (fourier k).continuous.aestronglyMeasurable,
      h.map_eq]
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm, fourier_apply, mul_zsmul]
  simp [Tn]

lemma separation {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    [Arxiv.id2303_01089.MeasureTheory.IsAtomLess μ] :
    ∃ ν : Measure UnitAddCircle, IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, x ≠ 0) ∧
      ∀ k : ℤ, (∫ x, (fourier k x).re ∂ν) = ‖∫ x, fourier k x ∂μ‖^2 := by
  have hs (x : UnitAddCircle) : μ {x} = 0 := by
    by_contra hn
    apply Arxiv.id2303_01089.MeasureTheory.IsAtomLess.NoAtoms (μ := μ) {x}
      (measurableSet_singleton x)
    refine ⟨pos_of_ne_zero hn, ?_⟩
    intro B hB _
    by_cases h : x ∈ B
    · exact Or.inr (congrArg μ (Set.Subset.antisymm hB (Set.singleton_subset_iff.mpr h)))
    · have h' : B = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
        obtain rfl : y = x := hB hy
        exact h hy
      exact Or.inl (by rw [h', measure_empty])
  let D : UnitAddCircle × UnitAddCircle → UnitAddCircle := fun z => z.1 - z.2
  have hd : Continuous D := continuous_fst.sub continuous_snd
  let ν := (μ.prod μ).map D
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hd.aemeasurable
  refine ⟨ν, inferInstance, ?_, ?_⟩
  · apply (ae_map_iff hd.aemeasurable (measurableSet_singleton 0).compl).mpr
    apply (Measure.ae_prod_iff_ae_ae (hd.measurable (measurableSet_singleton 0).compl)).mpr
    filter_upwards with x
    have hh : ∀ᵐ y ∂μ, y ≠ x := by simpa [ae_iff] using hs x
    filter_upwards [hh] with y hy
    exact sub_ne_zero.mpr (Ne.symm hy)
  · intro k
    change (∫ x, RCLike.re (fourier k x) ∂ν) = _
    rw [integral_re (cint (fourier k).continuous)]
    have he : (∫ x, fourier k x ∂ν) =
        (∫ x, fourier k x ∂μ) * conj (∫ x, fourier k x ∂μ) := by
      unfold ν
      rw [integral_map hd.aemeasurable (fourier k).continuous.aestronglyMeasurable,
        ← integral_conj, ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [D, fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
        AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]
    rw [he, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _

/- A biased family of bounded real observables has a large mean product.
The choice of the weight depends only on the common bias. -/

lemma factor_lower {t x : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hx : |x| ≤ 1) :
    (1 - t^2) * Real.exp (t*x) ≤ 1 + t*x := by
  have hh : |t*x| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hx
  have hs : (t*x)^2 ≤ t^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ht])
  have hn : 0 ≤ 1+t*x := by linarith [(abs_le.mp hh).1]
  rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t*x))) hn)
  nlinarith

lemma prod_bias {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (X : ℕ → UnitAddCircle → ℝ) (hc : ∀ i, Continuous (X i))
    (hb : ∀ i x, |X i x| ≤ 1) (b : ℝ) (hm : ∀ i, (∫ x, X i x ∂ν) = b)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    ((1-t^2)*Real.exp (t*b))^n ≤
      ∫ x, ∏ i ∈ Finset.range n, (1+t*X i x) ∂ν := by
  let S := fun x => ∑ i ∈ Finset.range n, t * X i x
  let m := (n : ℝ) * (t*b)
  let a := ((1-t^2)*Real.exp (t*b))^n
  have hw : 0 ≤ 1-t^2 := by nlinarith
  have ha : 0 ≤ a := pow_nonneg (mul_nonneg hw (Real.exp_pos _).le) _
  have cs : Continuous S := continuous_finsetSum _ (fun i _ => continuous_const.mul (hc i))
  have hs : (∫ x, S x ∂ν) = m := by
    unfold S m
    rw [integral_finsetSum (Finset.range n) (f := fun i x => t * X i x) (fun i _ => cint (continuous_const.mul (hc i)))]
    simp [integral_const_mul, hm]
  have he : (∫ x, a * ((S x - m) + 1) ∂ν) = a := by
    rw [integral_const_mul, integral_add (f := fun x => S x - m) (g := fun _ => (1:ℝ)) (cint (cs.sub continuous_const)) (integrable_const _),
      integral_sub (cint cs) (integrable_const _), hs]
    simp
  change a ≤ _
  rw [← he]
  refine integral_mono (cint (continuous_const.mul ((cs.sub continuous_const).add continuous_const)))
    (cint (continuous_finsetProd _ fun i _ => continuous_const.add (continuous_const.mul (hc i)))) ?_
  intro x
  apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (S x - m)) ha)
  have heq : a * Real.exp (S x - m) =
      ∏ i ∈ Finset.range n, ((1-t^2)*Real.exp (t*X i x)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
    unfold a m S
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, add_sub_cancel]
  rw [heq]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg hw (Real.exp_pos _).le)
    (fun i _ => factor_lower ht hu (hb i x))

/-- A direct Wiener estimate on the difference law, using only that zero is null. -/
lemma mean_zero {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ≠ 0) (r : ℤ → ℝ)
    (hr : ∀ k, (∫ x, (fourier k x).re ∂ν) = r k) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, r j) atTop (𝓝 0) := by
  let F := fun (n : ℕ) (x : UnitAddCircle) =>
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (fourier (j : ℤ) x).re
  have hc : ∀ n, Continuous (F n) := fun n =>
    continuous_const.mul (continuous_finsetSum _ fun i _ => cc i)
  have he (n : ℕ) : (∫ x, F n x ∂ν) = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, r j := by
    unfold F
    rw [integral_const_mul, integral_finsetSum (Finset.range n) (f := fun j x => (fourier (j:ℤ) x).re) (fun j _ => cint (cc j))]
    simp_rw [hr]
  have hb (n : ℕ) (x) : ‖F n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => cb j x))) (by positivity : 0 ≤ (n : ℝ)⁻¹)) ?_
    by_cases hn : n = 0
    · simp [hn]
    simp [hn]
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hν] with x hx
    let z := (x.toCircle : ℂ)
    have hz : z ≠ 1 := by
      intro h
      apply hx
      apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
      rw [AddCircle.toCircle_zero]
      exact Circle.coe_eq_one.mp h
    have hu : ‖z‖ = 1 := Circle.norm_coe _
    have hz' (j : ℕ) : fourier (j:ℤ) x = z^j := by
      simp [z, fourier_apply, AddCircle.toCircle_nsmul]
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hh := hi.mul_const (2 / ‖z - 1‖)
    rw [zero_mul] at hh
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => norm_nonneg _) ?_
    intro n
    change ‖(n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, (fourier (j:ℤ) x).re‖ ≤ _
    simp_rw [hz']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
      ← Complex.re_sum, geom_sum_eq hz]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (Complex.abs_re_le_norm _)
    rw [norm_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
      rw [norm_pow, hu, one_pow, norm_one]; norm_num)) (norm_nonneg _)
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := F)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (fun n => (hc n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hb n)) hl
  simp_rw [he, integral_zero] at h
  exact h

lemma pd {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν] (r : ℤ → ℝ)
    (hr : ∀ k, (∫ x, (fourier k x).re ∂ν) = r k)
    (s : Finset ℤ) (w : ℤ → ℝ) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * r (i-j) := by
  let G := fun (i j : ℤ) (x : UnitAddCircle) => w i * w j * (fourier (i-j) x).re
  have hg (i j) : Continuous (G i j) := continuous_const.mul (cc _)
  have h (x : UnitAddCircle) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j x := by
    have eq : (∑ i ∈ s, ∑ j ∈ s, G i j x) =
        (∑ i ∈ s, w i * (fourier i x).re)^2 + (∑ i ∈ s, w i * (fourier i x).im)^2 := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold G
      rw [sub_eq_add_neg, fourier_add, fourier_neg]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [eq]
    positivity
  have ha : 0 ≤ ∫ x, ∑ i ∈ s, ∑ j ∈ s, G i j x ∂ν := integral_nonneg (fun x => h x)
  rw [integral_finsetSum s (f := fun i x => ∑ j ∈ s, G i j x) (fun i _ => cint (continuous_finsetSum _ (fun j _ => hg i j)))] at ha
  have hi (i) : (∫ x, ∑ j ∈ s, G i j x ∂ν) = ∑ j ∈ s, w i * w j * r (i-j) := by
    rw [integral_finsetSum _ (fun j _ => cint (hg i j))]
    simp only [G, integral_const_mul, hr]
  simpa only [hi] using ha

/-- Three separate frequency windows can be charged to their convex hull. -/
lemma sum_three (r : ℤ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (j a R : ℤ) (ha : 2*R < a) :
    (∑ i ∈ Finset.Icc (j-R) (j+R), r i) +
      (∑ i ∈ Finset.Icc (j+a-R) (j+a+R), r i) +
      (∑ i ∈ Finset.Icc (j-a-R) (j-a+R), r i) ≤
      ∑ i ∈ Finset.Icc (j-(R+a)) (j+(R+a)), r i := by
  have hd : Disjoint (Finset.Icc (j-R) (j+R)) (Finset.Icc (j+a-R) (j+a+R)) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc]
    intro i hi hj
    omega
  have hd' : Disjoint (Finset.Icc (j-R) (j+R) ∪ Finset.Icc (j+a-R) (j+a+R))
      (Finset.Icc (j-a-R) (j-a+R)) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_Icc]
    intro i hi hj
    omega
  rw [← Finset.sum_union hd, ← Finset.sum_union hd']
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hr i)
  intro i hi
  simp only [Finset.mem_union, Finset.mem_Icc] at hi ⊢
  omega

/-- Riesz product estimate, keeping each frequency window separate. -/
lemma window_charge {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (r : ℤ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, (∫ x, (fourier i x).re ∂ν) = r i)
    (a : ℕ → ℤ) (ha : ∀ n, 2 * ∑ i ∈ Finset.range n, a i < a n)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) (j : ℤ) :
    (∫ x, (∏ i ∈ Finset.range n, (1+t*(fourier (a i) x).re)) * (fourier j x).re ∂ν) ≤
    ∑ i ∈ Finset.Icc (j - ∑ l ∈ Finset.range n, a l) (j + ∑ l ∈ Finset.range n, a l), r i := by
  induction n generalizing j with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
      sub_zero, add_zero, Finset.Icc_self, Finset.sum_singleton] using (he j).le
  | succ n ih =>
    let W := fun x : UnitAddCircle => ∏ i ∈ Finset.range n, (1+t*(fourier (a i) x).re)
    let G := fun (k : ℤ) (x : UnitAddCircle) => W x * (fourier k x).re
    have cw : Continuous W := continuous_finsetProd _ fun i _ =>
      continuous_const.add (continuous_const.mul (cc _))
    have ig (k) : Integrable (G k) ν := cint (cw.mul (cc k))
    have ie (k) : Integrable (fun x => t/2 * G k x) ν := (ig k).const_mul _
    have eq (x : UnitAddCircle) :
        (∏ i ∈ Finset.range (n+1), (1+t*(fourier (a i) x).re)) * (fourier j x).re =
        G j x + t/2 * G (j+a n) x + t/2 * G (j-a n) x := by
      rw [Finset.prod_range_succ]
      change W x * _ * _ = _
      unfold G
      linear_combination -(t/2 * W x) * char_mul j (a n) x
    simp_rw [eq]
    rw [integral_add (f := fun x => G j x + t/2 * G (j+a n) x)
      ((ig j).add (ie (j+a n))) (ie (j-a n)), integral_add (ig j) (ie (j+a n)),
      integral_const_mul, integral_const_mul, Finset.sum_range_succ]
    have hb (k) : t/2 * (∫ x, G k x ∂ν) ≤
        ∑ i ∈ Finset.Icc (k - ∑ l ∈ Finset.range n, a l) (k + ∑ l ∈ Finset.range n, a l), r i := by
      apply le_trans (mul_le_mul_of_nonneg_left (ih k) (by linarith : 0 ≤ t/2))
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => hr i) (by linarith)
    exact (add_le_add (add_le_add (ih j) (hb _)) (hb _)).trans (sum_three r hr _ _ _ (ha n))

lemma exponential_mass {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (r : ℤ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, (∫ x, (fourier i x).re ∂ν) = r i)
    {p : ℕ} (hp : 2 ≤ p) (hpr : ∀ j, r ((p:ℤ)*j) = r j)
    (k : ℤ) (hk : 0 < k) (hb : 0 < r k) (hb' : r k ≤ 1) :
    ∃ b : ℝ, 1 < b ∧ ∀ n : ℕ, b^n ≤
      ∑ j ∈ Finset.Icc (-(k*(p:ℤ)^(2*n))) (k*(p:ℤ)^(2*n)), r j := by
  let a := fun i : ℕ => k*(p:ℤ)^(2*i)
  have ha (n : ℕ) : 2 * ∑ i ∈ Finset.range n, a i < a n := by
    induction n with
    | zero => simpa [a] using hk
    | succ n ih =>
      have ep : a (n+1) = a n * (p:ℤ)^2 := by
        unfold a
        rw [Nat.mul_succ, pow_add, mul_assoc]
      have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
      have haf : 0 ≤ a n := by unfold a; positivity
      have hh := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ (p:ℤ)^2 by nlinarith) haf
      rw [Finset.sum_range_succ, ep]
      linarith
  have hinv (m : ℕ) : r (k*(p:ℤ)^m) = r k := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, mul_comm _ (p:ℤ), hpr, ih]
  let t := r k / 4
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1/4 := by unfold t; linarith
  refine ⟨(1-t^2)*Real.exp (t*r k), ?_, ?_⟩
  · have hh := Real.add_one_le_exp (t*r k)
    have hpos : 0 ≤ 1-t^2 := by nlinarith
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh hpos)
    have heq : r k = 4*t := by unfold t; ring
    rw [heq]
    nlinarith [mul_pos (pow_pos ht 2) (show 0 < 3 - 4*t^2 by nlinarith)]
  · intro n
    have hl := prod_bias (ν := ν) (fun i x => (fourier (a i) x).re)
      (fun i => cc _) (fun i x => cb _ _) (r k)
      (fun i => (he _).trans (hinv (2*i))) ht.le (by linarith : t ≤ 1) n
    have h := window_charge r hr he a ha ht.le (by linarith : t ≤ 1) n 0
    simp only [fourier_zero, Complex.one_re, mul_one] at h
    apply le_trans (hl.trans h)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hr i)
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    change -(a n) ≤ i ∧ i ≤ a n
    have h' := ha n
    omega

theorem main : H1 → H2 → OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1.H2 := by
  intro small gap p q hp hq hpq μ hμ hat hmp hmq
  let r := fun j : ℤ => ‖∫ x, fourier j x ∂μ‖^2
  obtain ⟨ν,hν,hzero,he⟩ := separation (μ := μ)
  have he' : ∀ i, (∫ x, (fourier i x).re ∂ν) = r i := he
  have hr0 : r 0 = 1 := by rw [← he']; simp
  have hr (i : ℤ) : 0 ≤ r i ∧ r i ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    rw [← he']
    have h := integral_mono (μ := ν) (cint (cc i)) (integrable_const (1:ℝ))
      (fun x => (le_abs_self _).trans (cb i x))
    simpa using h
  have hs (i : ℤ) : r (-i) = r i := by
    rw [← he', ← he']
    simp only [fourier_neg, Complex.conj_re]
  have hpd := pd r he'
  have hpr (i : ℤ) : r ((p:ℤ)*i) = r i := by unfold r; rw [invariant hmp]
  have hqr (i : ℤ) : r ((q:ℤ)*i) = r i := by unfold r; rw [invariant hmq]
  have hw := mean_zero hzero r he'
  have van (k : ℤ) (hk : 0 < k) : r k = 0 := by
    by_contra hn
    obtain ⟨b,hb,hb'⟩ := exponential_mass r (fun i => (hr i).1) he' hp hpr k hk
      (lt_of_le_of_ne (hr k).1 (Ne.symm hn)) (hr k).2
    have low := small hp hq hpq r hr0 hr hs hpd hpr hqr hw k hk
    obtain ⟨n,hn'⟩ := gap hp hq hpq r hr0 hr hs hpd hpr hqr k hk low b hb
    exact (hb' n).not_gt hn'
  intro k hk
  have hh : r k = 0 := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [← hs k]
      exact van _ (neg_pos.mpr h)
    · exact van k h
  apply norm_eq_zero.mp
  exact eq_zero_of_pow_eq_zero hh

end OMA.R_Arxiv_id2303_01089_conjecture_1_3_R1_H2_R1
end
