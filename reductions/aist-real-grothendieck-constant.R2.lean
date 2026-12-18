import OMAStatements.S_aist_real_grothendieck_constant
import Mathlib

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace OMA.R_aist_real_grothendieck_constant_R2

def H1 : Prop :=
  ∃ (D : ℕ) (f : ℝ → (Fin 4 → ℝ) → ℝ) (p : Fin D → ℝ) (c : ℕ → ℝ),
    Measurable (Function.uncurry f) ∧
    (∀ w x, f w x = 1 ∨ f w x = -1) ∧
    (∑ k : Fin D, |p k| ≤ 1) ∧
    Summable (fun n => |c n|) ∧
    (∀ t : ℝ, |t| ≤ 1 →
      (∫ ω : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ),
        f ω.1.1 (fun r => (ω.2 r).1) *
        f ((∑ k : Fin D, p k * t ^ (k.1 + 1)) * ω.1.1 +
            Real.sqrt (1 - (∑ k : Fin D, p k * t ^ (k.1 + 1)) ^ 2) * ω.1.2)
          (fun r => (-t) * (ω.2 r).1 + Real.sqrt (1 - (-t) ^ 2) * (ω.2 r).2)
        ∂(((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).prod
          (MeasureTheory.Measure.pi (fun _ : Fin 4 =>
            (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))))) =
        (2 / Real.pi) * ∑' n : ℕ, c (n + 1) * t ^ (n + 1)) ∧
    0 < c 1 - ∑' n : ℕ, |c (n + 2)| ∧
    Real.pi / (2 * (c 1 - ∑' n : ℕ, |c (n + 2)|)) < 177987164 / 100000000

def H2 : Prop :=
  ∃ (M : ℕ) (q : ℕ → ℝ) (vstar : ℝ),
    1 ≤ M ∧ q 1 = 1 ∧ 0 < vstar ∧ 1773 / 1000 ≤ 1 / vstar ∧
    ∀ (n : ℕ), 0 < n →
    ∀ (f g : (Fin n → ℝ) → ℝ),
      Measurable f → Measurable g →
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |∑ m ∈ Finset.range (M + 1), q m *
        ∑ α ∈ ((Finset.univ : Finset (Fin n → Fin (m + 1))).map
            ⟨fun f r => (f r : ℕ), fun _ _ h => funext fun r => Fin.ext (congrFun h r)⟩).filter
            (fun α => ∑ r : Fin n, α r = m),
          (∫ x, f x * (∏ r : Fin n,
            ((Polynomial.hermite (α r)).map (Int.castRingHom ℝ)).eval (x r) /
              Real.sqrt (Nat.factorial (α r) : ℝ))
            ∂(MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) *
          (∫ x, g x * (∏ r : Fin n,
            ((Polynomial.hermite (α r)).map (Int.castRingHom ℝ)).eval (x r) /
              Real.sqrt (Nat.factorial (α r) : ℝ))
            ∂(MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))| ≤ vstar

section
noncomputable section

-- ============================================================================
-- Part 1: Peng's 5-Variable Gaussian Kernel Transfer (H1 -> Upper Bound)
-- ============================================================================

/-- Any `m + n` vectors in `Fin d → ℝ` admit an isometric realization in `Fin (m + n) → ℝ`. -/
private lemma exists_isometric_embed {m n d : ℕ} (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ) :
    ∃ (u : Fin m → Fin (m + n) → ℝ) (v : Fin n → Fin (m + n) → ℝ),
      (∀ i i', ∑ k, u i k * u i' k = ∑ k, x i k * x i' k) ∧
      (∀ j j', ∑ k, v j k * v j' k = ∑ k, y j k * y j' k) ∧
      (∀ i j, ∑ k, u i k * v j k = ∑ k, x i k * y j k) := by
  classical
  let ex : Fin m → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (x i)
  let ey : Fin n → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 (y j)
  let all : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin d) := Sum.elim ex ey
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range all)
  have hdim : Module.finrank ℝ S ≤ m + n := by
    have h1 : Module.finrank ℝ S ≤ (Finset.univ.image all).card := by
      have hsr : Set.range all = ↑(Finset.univ.image all) := by ext z; simp
      have hEq : S = Submodule.span ℝ (↑(Finset.univ.image all) : Set (EuclideanSpace ℝ (Fin d))) := by
        dsimp only [S]; rw [hsr]
      rw [hEq]
      exact finrank_span_finset_le_card (Finset.univ.image all)
    have h2 : (Finset.univ.image all).card ≤ (Finset.univ : Finset (Fin m ⊕ Fin n)).card :=
      Finset.card_image_le
    simpa using h1.trans h2
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  have hmem_x : ∀ i : Fin m, ex i ∈ S := fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hmem_y : ∀ j : Fin n, ey j ∈ S := fun j => Submodule.subset_span ⟨Sum.inr j, rfl⟩
  let embed (w : S) (k : Fin (m + n)) : ℝ :=
    if hk : k.1 < Module.finrank ℝ S then b.repr w ⟨k.1, hk⟩ else 0
  have hinner : ∀ w1 w2 : S, ∑ k : Fin (m + n), embed w1 k * embed w2 k =
      ∑ k : Fin d, (w1 : EuclideanSpace ℝ (Fin d)) k * (w2 : EuclideanSpace ℝ (Fin d)) k := by
    intro w1 w2
    have h1 : ∑ k : Fin (m + n), embed w1 k * embed w2 k =
        ∑ k : Fin (Module.finrank ℝ S), b.repr w1 k * b.repr w2 k := by
      have hsub : Finset.univ.image (Fin.castLE hdim) ⊆ (Finset.univ : Finset (Fin (m + n))) :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hdim h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [embed, k.isLt]
      · intro k _ hk
        have hge : ¬ k.1 < Module.finrank ℝ S := by
          intro hlt
          apply hk
          exact Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
        simp [embed, hge]
    rw [h1]
    have h2 := b.repr.inner_map_map w1 w2
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h2
    have h3 : inner ℝ w1 w2 =
        ∑ k : Fin d, (w1 : EuclideanSpace ℝ (Fin d)) k * (w2 : EuclideanSpace ℝ (Fin d)) k := by
      change inner ℝ (w1 : EuclideanSpace ℝ (Fin d)) (w2 : EuclideanSpace ℝ (Fin d)) = _
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [← h3, ← h2]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun i => embed ⟨ex i, hmem_x i⟩, fun j => embed ⟨ey j, hmem_y j⟩, ?_, ?_, ?_⟩
  · intro i i'; exact hinner ⟨ex i, hmem_x i⟩ ⟨ex i', hmem_x i'⟩
  · intro j j'; exact hinner ⟨ey j, hmem_y j⟩ ⟨ey j', hmem_y j'⟩
  · intro i j; exact hinner ⟨ex i, hmem_x i⟩ ⟨ey j, hmem_y j⟩

/-- `k`-fold tensor power inner product identity: `∑ f : Fin k → Fin d, (∏ r, u (f r)) * (∏ r, v (f r)) = (∑ r, u r * v r) ^ k`. -/
private lemma tensor_pow_inner {d : ℕ} (k : ℕ) (u v : Fin d → ℝ) :
    ∑ f : Fin k → Fin d, (∏ r : Fin k, u (f r)) * (∏ r : Fin k, v (f r)) =
      (∑ r : Fin d, u r * v r) ^ k := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (r : Fin d) => u r * v r)]
  simp [Finset.prod_const]

/-- Finite-dimensional unit feature maps `L_P(u), R_P(v)` with `⟨L_P(u_i), R_P(v_j)⟩ = ∑ k, p k * ⟨u_i, v_j⟩^(k + 1)`. -/
private lemma feature_maps_exist {m n d D : ℕ} (p : Fin D → ℝ) (hp : ∑ k : Fin D, |p k| ≤ 1)
    (u : Fin m → Fin d → ℝ) (v : Fin n → Fin d → ℝ)
    (hu : ∀ i, ∑ r, u i r ^ 2 = 1) (hv : ∀ j, ∑ r, v j r ^ 2 = 1) :
    ∃ (N : ℕ) (L : Fin m → Fin N → ℝ) (R : Fin n → Fin N → ℝ),
      (∀ i, ∑ r, L i r ^ 2 = 1) ∧ (∀ j, ∑ r, R j r ^ 2 = 1) ∧
      ∀ i j, ∑ r, L i r * R j r = ∑ k : Fin D, p k * (∑ r, u i r * v j r) ^ (k.1 + 1) := by
  classical
  let ι := ((k : Fin D) × (Fin (k.1 + 1) → Fin d)) ⊕ Bool
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1m : 0 ≤ 1 - ∑ k : Fin D, |p k| := sub_nonneg.mpr hp
  let L0 (i : Fin m) : ι → ℝ
    | Sum.inl ⟨k, f⟩ => Real.sqrt |p k| * ∏ r : Fin (k.1 + 1), u i (f r)
    | Sum.inr false => Real.sqrt (1 - ∑ k : Fin D, |p k|)
    | Sum.inr true => 0
  let R0 (j : Fin n) : ι → ℝ
    | Sum.inl ⟨k, f⟩ => (if 0 ≤ p k then (1 : ℝ) else -1) * Real.sqrt |p k| * ∏ r : Fin (k.1 + 1), v j (f r)
    | Sum.inr false => 0
    | Sum.inr true => Real.sqrt (1 - ∑ k : Fin D, |p k|)
  refine ⟨Fintype.card ι, fun i r => L0 i (e.symm r), fun j r => R0 j (e.symm r), ?_, ?_, ?_⟩
  · intro i
    rw [e.symm.sum_comp (fun x => L0 i x ^ 2), Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hL_in : ∀ k : Fin D, ∑ f : Fin (k.1 + 1) → Fin d, L0 i (Sum.inl ⟨k, f⟩) ^ 2 = |p k| := fun k => by
      simp only [L0, mul_pow, Real.sq_sqrt (abs_nonneg _), ← Finset.mul_sum]
      have htp := tensor_pow_inner (k.1 + 1) (u i) (u i)
      simp only [← sq, hu i, one_pow] at htp
      rw [show (∑ f : Fin (k.1 + 1) → Fin d, (∏ r : Fin (k.1 + 1), u i (f r)) ^ 2) = 1 by
        simpa [sq] using htp, mul_one]
    simp_rw [hL_in]
    simp only [L0, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sq_sqrt h1m]
    ring
  · intro j
    rw [e.symm.sum_comp (fun x => R0 j x ^ 2), Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hR_in : ∀ k : Fin D, ∑ f : Fin (k.1 + 1) → Fin d, R0 j (Sum.inl ⟨k, f⟩) ^ 2 = |p k| := fun k => by
      have hsgn : (if 0 ≤ p k then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      simp only [R0, mul_pow, hsgn, one_mul, Real.sq_sqrt (abs_nonneg _), ← Finset.mul_sum]
      have htp := tensor_pow_inner (k.1 + 1) (v j) (v j)
      simp only [← sq, hv j, one_pow] at htp
      rw [show (∑ f : Fin (k.1 + 1) → Fin d, (∏ r : Fin (k.1 + 1), v j (f r)) ^ 2) = 1 by
        simpa [sq] using htp, mul_one]
    simp_rw [hR_in]
    simp only [R0, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sq_sqrt h1m]
    ring
  · intro i j
    rw [e.symm.sum_comp (fun x => L0 i x * R0 j x), Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hLR : ∀ k : Fin D, ∑ f : Fin (k.1 + 1) → Fin d, L0 i (Sum.inl ⟨k, f⟩) * R0 j (Sum.inl ⟨k, f⟩) =
        p k * (∑ r, u i r * v j r) ^ (k.1 + 1) := fun k => by
      have hmul : (if 0 ≤ p k then (1 : ℝ) else -1) * (Real.sqrt |p k| * Real.sqrt |p k|) = p k := by
        rw [Real.mul_self_sqrt (abs_nonneg _)]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      have hterm : ∀ f : Fin (k.1 + 1) → Fin d,
          L0 i (Sum.inl ⟨k, f⟩) * R0 j (Sum.inl ⟨k, f⟩) =
          p k * ((∏ r : Fin (k.1 + 1), u i (f r)) * (∏ r : Fin (k.1 + 1), v j (f r))) := fun f => by
        calc L0 i (Sum.inl ⟨k, f⟩) * R0 j (Sum.inl ⟨k, f⟩)
            = ((if 0 ≤ p k then (1 : ℝ) else -1) * (Real.sqrt |p k| * Real.sqrt |p k|)) *
                ((∏ r : Fin (k.1 + 1), u i (f r)) * (∏ r : Fin (k.1 + 1), v j (f r))) := by
              dsimp only [L0, R0]; ring
          _ = _ := by rw [hmul]
      simp_rw [hterm, ← Finset.mul_sum, tensor_pow_inner]
    simp_rw [hLR]
    simp [L0, R0]

private lemma series_ge_gamma (c sVal : ℕ → ℝ) (V : ℝ)
    (hc_sum : Summable (fun n => |c n|)) (hs0 : sVal 0 = V) (hpow : ∀ k, |sVal k| ≤ V) :
    (c 1 - ∑' k : ℕ, |c (k + 2)|) * V ≤ ∑' k : ℕ, c (k + 1) * sVal k := by
  have hsum_all : Summable (fun k : ℕ => c (k + 1) * sVal k) := by
    refine Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr hc_sum).mul_right V) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hpow k) (abs_nonneg _)
  rw [hsum_all.tsum_eq_zero_add, zero_add, hs0]
  have htail_sum : Summable (fun k : ℕ => |c (k + 2)| * V) :=
    ((summable_nat_add_iff 2).mpr hc_sum).mul_right V
  have htail_sum2 : Summable (fun k : ℕ => c (k + 1 + 1) * sVal (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_all
  have htail_ge : -(∑' k : ℕ, |c (k + 2)|) * V ≤ ∑' k : ℕ, c (k + 1 + 1) * sVal (k + 1) := by
    rw [neg_mul, ← tsum_mul_right, ← tsum_neg]
    refine Summable.tsum_le_tsum (fun k => ?_) htail_sum.neg htail_sum2
    have h2 : |c (k + 2) * sVal (k + 1)| ≤ |c (k + 2)| * V := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpow (k + 1)) (abs_nonneg _)
    have h3 := neg_abs_le (c (k + 2) * sVal (k + 1))
    linarith only [h2, h3]
  linarith only [htail_ge]


set_option maxHeartbeats 800000 in
private lemma upper_of_H1 (h1 : H1) :
    ∃ K : ℝ, K < 177987164 / 100000000 ∧ OMA.S_aist_real_grothendieck_constant.Works K := by
  rcases h1 with ⟨D, f, p, c, hf_meas, hf_sign, hp, hc_sum, hkernel, hΓ, hKlt⟩
  refine ⟨Real.pi / (2 * (c 1 - ∑' n : ℕ, |c (n + 2)|)), hKlt, ?_⟩
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let gauss2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let corrPair : ℝ → ℝ × ℝ → ℝ × ℝ := fun ρ z => (z.1, ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)
  let projPair : {d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ × ℝ :=
    fun u v g => (∑ k, g k * u k, ∑ k, g k * v k)
  let fiveVarKernel : (ℝ → (Fin 4 → ℝ) → ℝ) → ℝ → ℝ → ℝ := fun f a b =>
    ∫ ω : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ),
      f (corrPair a ω.1).1 (fun r => (corrPair b (ω.2 r)).1) *
      f (corrPair a ω.1).2 (fun r => (corrPair b (ω.2 r)).2)
      ∂(gauss2.prod (Measure.pi (fun _ : Fin 4 => gauss2)))
  have map_projPair_eq_map_corrPair {d : ℕ} (u v : Fin d → ℝ)
      (hu : ∑ k, u k ^ 2 = 1) (hv : ∑ k, v k ^ 2 = 1) :
      (gaussPi d).map (projPair u v) = gauss2.map (corrPair (∑ k, u k * v k)) := by
    set ρ := ∑ k, u k * v k
    have hρ_sq : ρ ^ 2 ≤ 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      rw [hu, hv, mul_one] at hcs
      exact hcs
    have h1mρ : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hρ_sq
    apply Measure.ext_of_charFunDual
    ext L
    have hmeas_proj : Measurable (projPair u v) := by dsimp only [projPair]; fun_prop
    have hmeas_corr : Measurable (corrPair ρ) := by dsimp only [corrPair]; fun_prop
    set t1 : ℝ := L (1, 0)
    set t2 : ℝ := L (0, 1)
    have hL : ∀ p : ℝ × ℝ, L p = t1 * p.1 + t2 * p.2 := fun p => by
      have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]; dsimp only [t1, t2]; ring
    have hcf1 : ∀ c : ℝ,
        ∫ x, Complex.exp (↑(c * x) * Complex.I) ∂(gaussianReal 0 1) =
        Complex.exp (-((c ^ 2 : ℝ) : ℂ) / 2) := fun c => by
      have hcf := charFun_gaussianReal (μ := 0) (v := 1) c
      rw [charFun_apply_real] at hcf
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
        one_mul, zero_sub] at hcf
      simpa [mul_comm, neg_div] using hcf
    have hLHS : charFunDual ((gaussPi d).map (projPair u v)) L =
        Complex.exp (-((t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 : ℝ) : ℂ) / 2) := by
      rw [charFunDual_apply, integral_map hmeas_proj.aemeasurable (by fun_prop)]
      have hfun : (fun g : Fin d → ℝ => Complex.exp (↑(L (projPair u v g)) * Complex.I)) =
          fun g => ∏ k : Fin d, Complex.exp (↑((t1 * u k + t2 * v k) * g k) * Complex.I) := by
        ext g
        rw [hL, ← Complex.exp_sum]
        congr 1
        simp only [projPair, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hfun]
      dsimp only [gaussPi]
      rw [integral_fintype_prod_eq_prod
        (f := fun k x => Complex.exp (↑((t1 * u k + t2 * v k) * x) * Complex.I))]
      simp_rw [hcf1, ← Complex.exp_sum, ← Finset.sum_div]
      congr 1; congr 1
      rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
      congr 1; congr 1
      have hsum : ∑ k : Fin d, (t1 * u k + t2 * v k) ^ 2 =
          t1 ^ 2 * (∑ k, u k ^ 2) + 2 * (∑ k, u k * v k) * t1 * t2 + t2 ^ 2 * (∑ k, v k ^ 2) := by
        simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmid : ∑ k : Fin d, 2 * (t1 * u k) * (t2 * v k) = 2 * (∑ k, u k * v k) * t1 * t2 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmid]
      rw [hsum, hu, hv]; dsimp only [ρ]; ring
    have hRHS : charFunDual (gauss2.map (corrPair ρ)) L =
        Complex.exp (-((t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 : ℝ) : ℂ) / 2) := by
      rw [charFunDual_apply, integral_map hmeas_corr.aemeasurable (by fun_prop)]
      have hfun : (fun z : ℝ × ℝ => Complex.exp (↑(L (corrPair ρ z)) * Complex.I)) =
          fun z => Complex.exp (↑((t1 + t2 * ρ) * z.1) * Complex.I) *
            Complex.exp (↑((t2 * Real.sqrt (1 - ρ ^ 2)) * z.2) * Complex.I) := by
        ext ⟨z1, z2⟩
        rw [hL, ← Complex.exp_add]
        congr 1
        dsimp only [corrPair]; push_cast; ring
      rw [hfun]
      dsimp only [gauss2]
      have hmul_int := integral_prod_mul
        (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (f := fun x : ℝ => Complex.exp (↑((t1 + t2 * ρ) * x) * Complex.I))
        (g := fun y : ℝ => Complex.exp (↑(t2 * Real.sqrt (1 - ρ ^ 2) * y) * Complex.I))
      have h2 : ∫ y, Complex.exp (↑(t2 * Real.sqrt (1 - ρ ^ 2) * y) * Complex.I) ∂(gaussianReal 0 1) =
          Complex.exp (-(((t2 * Real.sqrt (1 - ρ ^ 2)) ^ 2 : ℝ) : ℂ) / 2) := by
        simpa [mul_assoc] using hcf1 (t2 * Real.sqrt (1 - ρ ^ 2))
      rw [hmul_int, hcf1, h2, ← Complex.exp_add]
      congr 1
      have hsq : (t1 + t2 * ρ) ^ 2 + (t2 * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
          t1 ^ 2 + 2 * ρ * t1 * t2 + t2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mρ]; ring
      rw [← hsq]; push_cast; ring
    rw [hLHS, hRHS]
  have integral_fiveVar_proj {N d : ℕ}
      (f : ℝ → (Fin 4 → ℝ) → ℝ) (hf_meas : Measurable (Function.uncurry f))
      (L R : Fin N → ℝ) (hL : ∑ k, L k ^ 2 = 1) (hR : ∑ k, R k ^ 2 = 1)
      (u v : Fin d → ℝ) (hu : ∑ k, u k ^ 2 = 1) (hv : ∑ k, v k ^ 2 = 1) :
      ∫ ω : (Fin N → ℝ) × (Fin 4 → Fin d → ℝ),
        f (∑ k, ω.1 k * L k) (fun r => ∑ k, ω.2 r k * u k) *
        f (∑ k, ω.1 k * R k) (fun r => -(∑ k, ω.2 r k * v k))
        ∂((gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi d))) =
      fiveVarKernel f (∑ k, L k * R k) (-(∑ k, u k * v k)) := by
    have hv_neg : ∑ k, (-v k) ^ 2 = 1 := by simp [hv]
    have hρ_neg : ∑ k, u k * (-v k) = -(∑ k, u k * v k) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    have hmap0 := map_projPair_eq_map_corrPair L R hL hR
    have hmap1 : (gaussPi d).map (projPair u (fun k => -v k)) =
        gauss2.map (corrPair (-(∑ k, u k * v k))) := by
      rw [← hρ_neg]; exact map_projPair_eq_map_corrPair u (fun k => -v k) hu hv_neg
    let φ : (Fin N → ℝ) × (Fin 4 → Fin d → ℝ) → (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) :=
      fun ω => (projPair L R ω.1, fun r => projPair u (fun k => -v k) (ω.2 r))
    let ψ : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) → (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) :=
      fun ω => (corrPair (∑ k, L k * R k) ω.1, fun r => corrPair (-(∑ k, u k * v k)) (ω.2 r))
    let G : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) → ℝ :=
      fun z => f z.1.1 (fun r => (z.2 r).1) * f z.1.2 (fun r => (z.2 r).2)
    have hG_meas : Measurable G := by
      have h1 : Measurable (fun z : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) => f z.1.1 (fun r => (z.2 r).1)) :=
        hf_meas.comp (Measurable.prodMk (by fun_prop) (measurable_pi_lambda _ fun r => by fun_prop))
      have h2 : Measurable (fun z : (ℝ × ℝ) × (Fin 4 → ℝ × ℝ) => f z.1.2 (fun r => (z.2 r).2)) :=
        hf_meas.comp (Measurable.prodMk (by fun_prop) (measurable_pi_lambda _ fun r => by fun_prop))
      exact h1.mul h2
    have hφ_meas : Measurable φ :=
      Measurable.prodMk (by dsimp only [projPair]; fun_prop)
        (measurable_pi_lambda _ fun r => (by dsimp only [projPair]; fun_prop : Measurable (projPair u (fun k => -v k))).comp (measurable_pi_apply r |>.comp measurable_snd))
    have hψ_meas : Measurable ψ :=
      Measurable.prodMk (by dsimp only [corrPair]; fun_prop)
        (measurable_pi_lambda _ fun r => (by dsimp only [corrPair]; fun_prop : Measurable (corrPair (-(∑ k, u k * v k)))).comp (measurable_pi_apply r |>.comp measurable_snd))
    have hlaw : ((gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi d))).map φ =
        (gauss2.prod (Measure.pi (fun _ : Fin 4 => gauss2))).map ψ := by
      have hprod1 : ((gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi d))).map φ =
          ((gaussPi N).map (projPair L R)).prod
            ((Measure.pi (fun _ : Fin 4 => gaussPi d)).map (fun g r => projPair u (fun k => -v k) (g r))) := by
        exact (Measure.map_prod_map (gaussPi N) (Measure.pi (fun _ : Fin 4 => gaussPi d))
          (f := projPair L R) (g := fun g r => projPair u (fun k => -v k) (g r))
          (by dsimp only [projPair]; fun_prop)
          (measurable_pi_lambda _ fun r => by dsimp only [projPair]; fun_prop)).symm
      have hprod2 : (gauss2.prod (Measure.pi (fun _ : Fin 4 => gauss2))).map ψ =
          (gauss2.map (corrPair (∑ k, L k * R k))).prod
            ((Measure.pi (fun _ : Fin 4 => gauss2)).map (fun g r => corrPair (-(∑ k, u k * v k)) (g r))) := by
        exact (Measure.map_prod_map gauss2 (Measure.pi (fun _ : Fin 4 => gauss2))
          (f := corrPair (∑ k, L k * R k)) (g := fun g r => corrPair (-(∑ k, u k * v k)) (g r))
          (by dsimp only [corrPair]; fun_prop)
          (measurable_pi_lambda _ fun r => by dsimp only [corrPair]; fun_prop)).symm
      have hpi1 : (Measure.pi (fun _ : Fin 4 => gaussPi d)).map (fun g r => projPair u (fun k => -v k) (g r)) =
          Measure.pi (fun _ : Fin 4 => (gaussPi d).map (projPair u (fun k => -v k))) := by
        exact Measure.pi_map_pi (fun _ : Fin 4 => (by dsimp only [projPair]; fun_prop : Measurable (projPair u (fun k => -v k))).aemeasurable)
      have hpi2 : (Measure.pi (fun _ : Fin 4 => gauss2)).map (fun g r => corrPair (-(∑ k, u k * v k)) (g r)) =
          Measure.pi (fun _ : Fin 4 => gauss2.map (corrPair (-(∑ k, u k * v k)))) := by
        exact Measure.pi_map_pi (fun _ : Fin 4 => (by dsimp only [corrPair]; fun_prop : Measurable (corrPair (-(∑ k, u k * v k)))).aemeasurable)
      rw [hprod1, hprod2, hpi1, hpi2, hmap0, hmap1]
    have hLHS_eq :
        (∫ ω : (Fin N → ℝ) × (Fin 4 → Fin d → ℝ),
          f (∑ k, ω.1 k * L k) (fun r => ∑ k, ω.2 r k * u k) *
          f (∑ k, ω.1 k * R k) (fun r => -(∑ k, ω.2 r k * v k))
          ∂((gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi d)))) =
        ∫ z, G z ∂(((gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi d))).map φ) := by
      rw [integral_map hφ_meas.aemeasurable hG_meas.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [G, φ, projPair, mul_neg, Finset.sum_neg_distrib]
    have hRHS_eq : fiveVarKernel f (∑ k, L k * R k) (-(∑ k, u k * v k)) =
        ∫ z, G z ∂((gauss2.prod (Measure.pi (fun _ : Fin 4 => gauss2))).map ψ) := by
      rw [integral_map hψ_meas.aemeasurable hG_meas.aestronglyMeasurable]
    rw [hLHS_eq, hRHS_eq, hlaw]
  have hkernel' : ∀ t : ℝ, |t| ≤ 1 →
      fiveVarKernel f (∑ k : Fin D, p k * t ^ (k.1 + 1)) (-t) =
        (2 / Real.pi) * ∑' n : ℕ, c (n + 1) * t ^ (n + 1) := hkernel
  have hworks : OMA.S_aist_real_grothendieck_constant.Works (Real.pi / (2 * (c 1 - ∑' n : ℕ, |c (n + 2)|))) := by
    classical
    set Γ := c 1 - ∑' n : ℕ, |c (n + 2)|
    intro m n d a x y hx hy
    -- Handle `m = 0 ∨ n = 0` trivially (sum is 0)
    by_cases hmn : m = 0 ∨ n = 0
    · refine ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, ?_⟩
      rcases hmn with rfl | rfl <;> simp
    push Not at hmn
    have hm : 0 < m := Nat.pos_of_ne_zero hmn.1
    have hn : 0 < n := Nat.pos_of_ne_zero hmn.2
    -- Define the compact set `U` of unit vector pairs in `Fin (m + n) → ℝ`
    let U : Set ((Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ)) :=
      {uv | (∀ i, ∑ k, uv.1 i k ^ 2 = 1) ∧ (∀ j, ∑ k, uv.2 j k ^ 2 = 1)}
    let obj : (Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ) → ℝ :=
      fun uv => |∑ i, ∑ j, a i j * ∑ k, uv.1 i k * uv.2 j k|
    have hU_closed : IsClosed U := by
      have h1 : IsClosed {uv : (Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ) | ∀ i, ∑ k, uv.1 i k ^ 2 = 1} := by
        have : {uv : (Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ) | ∀ i, ∑ k, uv.1 i k ^ 2 = 1} =
            ⋂ i : Fin m, {uv | ∑ k, uv.1 i k ^ 2 = 1} := by ext uv; simp
        rw [this]; exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed {uv : (Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ) | ∀ j, ∑ k, uv.2 j k ^ 2 = 1} := by
        have : {uv : (Fin m → Fin (m + n) → ℝ) × (Fin n → Fin (m + n) → ℝ) | ∀ j, ∑ k, uv.2 j k ^ 2 = 1} =
            ⋂ j : Fin n, {uv | ∑ k, uv.2 j k ^ 2 = 1} := by ext uv; simp
        rw [this]; exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hU_bdd : Bornology.IsBounded U := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun uv huv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      constructor
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
        have hsq : uv.1 i k ^ 2 ≤ 1 := by
          calc uv.1 i k ^ 2 ≤ ∑ r, uv.1 i r ^ 2 :=
                Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ k)
            _ = 1 := huv.1 i
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (uv.1 i k), abs_nonneg (uv.1 i k)]
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
        have hsq : uv.2 j k ^ 2 ≤ 1 := by
          calc uv.2 j k ^ 2 ≤ ∑ r, uv.2 j r ^ 2 :=
                Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ k)
            _ = 1 := huv.2 j
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (uv.2 j k), abs_nonneg (uv.2 j k)]
    have hU_compact : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd
    -- Embed `(x, y)` into `U`, showing `U` is nonempty and `|∑ a_ij ⟨x_i, y_j⟩| ≤ obj (ux, vy)`
    rcases exists_isometric_embed x y with ⟨ux, vy, hux, hvy, hxy_eq⟩
    have hux_vy_mem : (ux, vy) ∈ U :=
      ⟨fun i => by simpa [sq] using (hux i i).trans (by simpa [sq] using hx i),
       fun j => by simpa [sq] using (hvy j j).trans (by simpa [sq] using hy j)⟩
    have hobj_cont : ContinuousOn obj U := (by unfold obj; fun_prop : Continuous obj).continuousOn
    rcases hU_compact.exists_isMaxOn ⟨(ux, vy), hux_vy_mem⟩ hobj_cont with ⟨⟨u0, v0⟩, h0_mem, h0_max⟩
    -- Possibly negate `u0` so that `∑ a_ij ⟨u*, v*⟩ = obj (u0, v0) = V`
    set V := obj (u0, v0)
    have hV_ge_xy : |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ V := by
      have heq : |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| = obj (ux, vy) := by
        dsimp only [obj]; simp_rw [hxy_eq]
      rw [heq]; exact h0_max hux_vy_mem
    have hV_ge_any : ∀ {d' : ℕ} (u' : Fin m → Fin d' → ℝ) (v' : Fin n → Fin d' → ℝ),
        (∀ i, ∑ k, u' i k ^ 2 = 1) → (∀ j, ∑ k, v' j k ^ 2 = 1) →
        |∑ i, ∑ j, a i j * ∑ k, u' i k * v' j k| ≤ V := by
      intro d' u' v' hu' hv'
      rcases exists_isometric_embed u' v' with ⟨u'', v'', hu'', hv'', huv''⟩
      have hmem'' : (u'', v'') ∈ U :=
        ⟨fun i => by simpa [sq] using (hu'' i i).trans (by simpa [sq] using hu' i),
         fun j => by simpa [sq] using (hv'' j j).trans (by simpa [sq] using hv' j)⟩
      have heq : |∑ i, ∑ j, a i j * ∑ k, u' i k * v' j k| = obj (u'', v'') := by
        dsimp only [obj]; simp_rw [huv'']
      rw [heq]; exact h0_max hmem''
    -- Choose `(u*, v*)` with `∑ a_ij ⟨u*_i, v*_j⟩ = V`
    let sgnV : ℝ := if 0 ≤ ∑ i, ∑ j, a i j * ∑ k, u0 i k * v0 j k then 1 else -1
    let uStar : Fin m → Fin (m + n) → ℝ := fun i k => sgnV * u0 i k
    let vStar : Fin n → Fin (m + n) → ℝ := v0
    have huStar : ∀ i, ∑ k, uStar i k ^ 2 = 1 := fun i => by
      have hs : sgnV ^ 2 = 1 := by dsimp only [sgnV]; split_ifs <;> norm_num
      simp only [uStar, mul_pow, hs, one_mul]; exact h0_mem.1 i
    have hvStar : ∀ j, ∑ k, vStar j k ^ 2 = 1 := h0_mem.2
    set t : Fin m → Fin n → ℝ := fun i j => ∑ k, uStar i k * vStar j k
    have hsum_t1 : ∑ i, ∑ j, a i j * t i j = V := by
      have h1 : ∑ i, ∑ j, a i j * t i j = sgnV * ∑ i, ∑ j, a i j * ∑ k, u0 i k * v0 j k := by
        simp only [t, uStar, vStar, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]; dsimp only [V, obj, sgnV]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    -- Tensor power bound: for every `k ≥ 1`, `|∑ a_ij t_ij^k| ≤ V`
    have hpow_le : ∀ k : ℕ, |∑ i, ∑ j, a i j * t i j ^ (k + 1)| ≤ V := fun k => by
      let e : (Fin (k + 1) → Fin (m + n)) ≃ Fin (Fintype.card (Fin (k + 1) → Fin (m + n))) :=
        Fintype.equivFin _
      let uT (i : Fin m) (r : Fin (Fintype.card (Fin (k + 1) → Fin (m + n)))) : ℝ :=
        ∏ s : Fin (k + 1), uStar i (e.symm r s)
      let vT (j : Fin n) (r : Fin (Fintype.card (Fin (k + 1) → Fin (m + n)))) : ℝ :=
        ∏ s : Fin (k + 1), vStar j (e.symm r s)
      have huT : ∀ i, ∑ r, uT i r ^ 2 = 1 := fun i => by
        rw [e.symm.sum_comp (fun g => (∏ s : Fin (k + 1), uStar i (g s)) ^ 2)]
        have htp := tensor_pow_inner (k + 1) (uStar i) (uStar i)
        simp only [← sq, huStar i, one_pow] at htp
        simpa [sq] using htp
      have hvT : ∀ j, ∑ r, vT j r ^ 2 = 1 := fun j => by
        rw [e.symm.sum_comp (fun g => (∏ s : Fin (k + 1), vStar j (g s)) ^ 2)]
        have htp := tensor_pow_inner (k + 1) (vStar j) (vStar j)
        simp only [← sq, hvStar j, one_pow] at htp
        simpa [sq] using htp
      have hinnerT : ∀ i j, ∑ r, uT i r * vT j r = t i j ^ (k + 1) := fun i j => by
        rw [e.symm.sum_comp (fun g => (∏ s : Fin (k + 1), uStar i (g s)) * (∏ s : Fin (k + 1), vStar j (g s)))]
        exact tensor_pow_inner (k + 1) (uStar i) (vStar j)
      have hle := hV_ge_any uT vT huT hvT
      simpa only [hinnerT] using hle
    -- Choose sign pair `(s*, t*)` maximizing `|∑ a_ij s_i t_j|` over finite `(Fin m → Bool) × (Fin n → Bool)`
    let toSign (b : Bool) : ℝ := if b then 1 else -1
    let sObj (st : (Fin m → Bool) × (Fin n → Bool)) : ℝ :=
      |∑ i, ∑ j, a i j * toSign (st.1 i) * toSign (st.2 j)|
    have hfin_ne : (Finset.univ : Finset ((Fin m → Bool) × (Fin n → Bool))).Nonempty :=
      ⟨(fun _ => true, fun _ => true), Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ sObj hfin_ne with ⟨⟨sB, tB⟩, _, hsB_max⟩
    set S := sObj (sB, tB)
    have hS_ge_any : ∀ (s : Fin m → ℝ) (t' : Fin n → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t' j = 1 ∨ t' j = -1) →
        ∑ i, ∑ j, a i j * s i * t' j ≤ S := by
      intro s t' hs ht'
      let sb : Fin m → Bool := fun i => decide (s i = 1)
      let tb : Fin n → Bool := fun j => decide (t' j = 1)
      have hsb : ∀ i, toSign (sb i) = s i := fun i => by
        rcases hs i with h | h
        · simp [toSign, sb, h]
        · simp [toSign, sb, h]; norm_num
      have htb : ∀ j, toSign (tb j) = t' j := fun j => by
        rcases ht' j with h | h
        · simp [toSign, tb, h]
        · simp [toSign, tb, h]; norm_num
      calc ∑ i, ∑ j, a i j * s i * t' j
          ≤ |∑ i, ∑ j, a i j * s i * t' j| := le_abs_self _
        _ = sObj (sb, tb) := by dsimp only [sObj]; simp_rw [hsb, htb]
        _ ≤ S := hsB_max (sb, tb) (Finset.mem_univ _)
    -- Build feature maps `(L, R)` for `P` on `(uStar, vStar)` and integrate over 5 Gaussian blocks!
    rcases feature_maps_exist p hp uStar vStar huStar hvStar with ⟨N, L, R, hL, hR, hLR⟩
    let μ : Measure ((Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ)) :=
      (gaussPi N).prod (Measure.pi (fun _ : Fin 4 => gaussPi (m + n)))
    have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    let eps (i : Fin m) (ω : (Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ)) : ℝ :=
      f (∑ k, ω.1 k * L i k) (fun r => ∑ k, ω.2 r k * uStar i k)
    let del (j : Fin n) (ω : (Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ)) : ℝ :=
      f (∑ k, ω.1 k * R j k) (fun r => -(∑ k, ω.2 r k * vStar j k))
    have heps_meas : ∀ i, Measurable (eps i) := fun i => by
      change Measurable (Function.uncurry f ∘ fun ω : (Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ) =>
        (∑ k, ω.1 k * L i k, fun r => ∑ k, ω.2 r k * uStar i k))
      refine hf_meas.comp (Measurable.prodMk ?_ ?_)
      · exact Finset.measurable_sum Finset.univ fun k _ => by fun_prop
      · exact measurable_pi_lambda _ fun r => Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    have hdel_meas : ∀ j, Measurable (del j) := fun j => by
      change Measurable (Function.uncurry f ∘ fun ω : (Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ) =>
        (∑ k, ω.1 k * R j k, fun r => -(∑ k, ω.2 r k * vStar j k)))
      refine hf_meas.comp (Measurable.prodMk ?_ ?_)
      · exact Finset.measurable_sum Finset.univ fun k _ => by fun_prop
      · exact measurable_pi_lambda _ fun r => (Finset.measurable_sum Finset.univ fun k _ => by fun_prop).neg
    have hprod_int : ∀ i j, Integrable (fun ω => a i j * (eps i ω * del j ω)) μ := fun i j => by
      refine Integrable.of_bound ((heps_meas i).mul (hdel_meas j) |>.const_mul (a i j)).aestronglyMeasurable
        |a i j| (Filter.Eventually.of_forall fun ω => ?_)
      have h1 : |eps i ω| = 1 := by
        rcases hf_sign (∑ k, ω.1 k * L i k) (fun r => ∑ k, ω.2 r k * uStar i k) with h | h <;>
          simp [eps, h]
      have h2 : |del j ω| = 1 := by
        rcases hf_sign (∑ k, ω.1 k * R j k) (fun r => -(∑ k, ω.2 r k * vStar j k)) with h | h <;>
          simp [del, h]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, h1, h2, mul_one, mul_one]
    -- Pointwise bound: `∑ i j, a i j * eps i ω * del j ω ≤ S`
    have hpt : ∀ ω, ∑ i, ∑ j, a i j * (eps i ω * del j ω) ≤ S := fun ω => by
      have h := hS_ge_any (fun i => eps i ω) (fun j => del j ω) (fun i => hf_sign _ _) (fun j => hf_sign _ _)
      simpa [mul_assoc] using h
    -- Integrate pointwise bound over `μ`
    have hint_le : ∫ ω, (∑ i, ∑ j, a i j * (eps i ω * del j ω)) ∂μ ≤ S := by
      calc ∫ ω, (∑ i, ∑ j, a i j * (eps i ω * del j ω)) ∂μ
          ≤ ∫ _ : (Fin N → ℝ) × (Fin 4 → Fin (m + n) → ℝ), S ∂μ := by
            refine integral_mono ?_ (integrable_const S) hpt
            exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j
        _ = S := by simp
    -- Evaluate the integral term-by-term via `integral_fiveVar_proj` and `hkernel`
    have hint_eq : ∫ ω, (∑ i, ∑ j, a i j * (eps i ω * del j ω)) ∂μ =
        (2 / Real.pi) * ∑' k : ℕ, c (k + 1) * (∑ i, ∑ j, a i j * t i j ^ (k + 1)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
      have hinner_eval : ∀ i : Fin m,
          ∫ ω, (∑ j, a i j * (eps i ω * del j ω)) ∂μ =
          ∑ j, a i j * ((2 / Real.pi) * ∑' k : ℕ, c (k + 1) * t i j ^ (k + 1)) := fun i => by
        rw [integral_finsetSum _ fun j _ => hprod_int i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        congr 1
        have hproj := integral_fiveVar_proj f hf_meas (L i) (R j) (hL i) (hR j) (uStar i) (vStar j) (huStar i) (hvStar j)
        have ht_abs : |t i j| ≤ 1 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (uStar i) (vStar j)
          rw [huStar i, hvStar j, mul_one] at hcs
          nlinarith [sq_abs (t i j), abs_nonneg (t i j)]
        rw [hproj, hLR i j]
        exact hkernel' (t i j) ht_abs
      simp_rw [hinner_eval]
      -- Pull `(2 / π)` out and swap finite double sum with `tsum`
      have hterm_sum : ∀ i j, Summable (fun k : ℕ => a i j * (c (k + 1) * t i j ^ (k + 1))) := fun i j => by
        have ht_abs : |t i j| ≤ 1 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (uStar i) (vStar j)
          rw [huStar i, hvStar j, mul_one] at hcs
          nlinarith [sq_abs (t i j), abs_nonneg (t i j)]
        have hshift : Summable (fun k : ℕ => |a i j| * |c (k + 1)|) :=
          ((summable_nat_add_iff 1).mpr hc_sum).mul_left |a i j|
        refine Summable.of_norm_bounded hshift fun k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hpow1 : |t i j| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht_abs
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hpow1) (abs_nonneg _)
      have hpull : (∑ i, ∑ j, a i j * ((2 / Real.pi) * ∑' k : ℕ, c (k + 1) * t i j ^ (k + 1))) =
          (2 / Real.pi) * ∑ i, ∑ j, ∑' k : ℕ, a i j * (c (k + 1) * t i j ^ (k + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (a i j) (2 / Real.pi), mul_assoc, ← tsum_mul_left]
      rw [hpull]; congr 1
      have hswap : ∀ i : Fin m, (∑ j : Fin n, ∑' k : ℕ, a i j * (c (k + 1) * t i j ^ (k + 1))) =
          ∑' k : ℕ, ∑ j : Fin n, a i j * (c (k + 1) * t i j ^ (k + 1)) := fun i =>
        (Summable.tsum_finsetSum fun j _ => hterm_sum i j).symm
      trans (∑' k : ℕ, ∑ i : Fin m, ∑ j : Fin n, a i j * (c (k + 1) * t i j ^ (k + 1)))
      · simp_rw [hswap]
        exact (Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hterm_sum i j).symm
      · refine tsum_congr fun k => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    -- Lower bound the series by `Γ * V`!
    have hseries_ge : Γ * V ≤ ∑' k : ℕ, c (k + 1) * (∑ i, ∑ j, a i j * t i j ^ (k + 1)) :=
      series_ge_gamma c (fun k => ∑ i, ∑ j, a i j * t i j ^ (k + 1)) V hc_sum
        (by simp [hsum_t1]) hpow_le
    -- Conclude `Works (π / (2 * Γ))`!
    refine ⟨fun i => toSign (sB i), fun j => toSign (tB j),
      fun i => by dsimp only [toSign]; split_ifs <;> simp,
      fun j => by dsimp only [toSign]; split_ifs <;> simp, ?_⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
    have hSV : (2 / Real.pi) * (Γ * V) ≤ S := by
      calc (2 / Real.pi) * (Γ * V)
          ≤ (2 / Real.pi) * ∑' k : ℕ, c (k + 1) * (∑ i, ∑ j, a i j * t i j ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hseries_ge (le_of_lt h2pi)
        _ = ∫ ω, (∑ i, ∑ j, a i j * (eps i ω * del j ω)) ∂μ := hint_eq.symm
        _ ≤ S := hint_le
    have hV_le_KS : V ≤ Real.pi / (2 * Γ) * S := by
      have hmul := mul_le_mul_of_nonneg_left hSV (le_of_lt (div_pos hpi (mul_pos (by norm_num : (0 : ℝ) < 2) hΓ)))
      have hsimp : Real.pi / (2 * Γ) * (2 / Real.pi * (Γ * V)) = V := by
        field_simp [ne_of_gt hpi, ne_of_gt hΓ]
      linarith
    exact hV_ge_xy.trans hV_le_KS
  exact hworks

-- ============================================================================
-- Part 2: Gaussian IBP, Hermite Orthogonality & Lower Bound Transfer (H2 -> Lower Bound)
-- ============================================================================

private lemma stdPDF_eq (x : ℝ) : (gaussianPDFReal 0 1) x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

private lemma hasDerivAt_stdPDF (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * (gaussianPDFReal 0 1) x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have h0 := ((hasDerivAt_pow 2 x).neg).div_const 2
    have heq : -((2 : ℕ) * x ^ (2 - 1)) / 2 = -x := by norm_num; ring
    exact heq ▸ h0
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-x))) x :=
    (h1.exp).const_mul _
  have heq : (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) = (gaussianPDFReal 0 1) := by
    ext t; exact (stdPDF_eq t).symm
  rw [heq] at h2
  convert h2 using 1
  rw [stdPDF_eq]; ring

/-- Exponential decay beats any power: `|x|^k * exp(-x^2 / 2) → 0` at `±∞`. -/
private lemma tendsto_pow_mul_stdPDF_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hsq : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have hcomp := hpow.comp hsq
    refine squeeze_zero_norm' (a := fun x : ℝ => (2 : ℝ) ^ k * ((x ^ 2 / 2) ^ k * Real.exp (-(x ^ 2 / 2)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) k),
        abs_of_pos (Real.exp_pos _)]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hpow_le : x ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (by linarith) hx2 k
      have h2k : (2 : ℝ) ^ k * (x ^ 2 / 2) ^ k = (x ^ 2) ^ k := by
        rw [div_pow, mul_div_cancel₀ _ (by positivity)]
      rw [← mul_assoc, h2k, neg_div]
      exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
    · simpa using hcomp.const_mul ((2 : ℝ) ^ k)
  have heq : (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
    ext x; rw [stdPDF_eq]; ring
  rw [heq]
  simpa using h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma tendsto_pow_mul_stdPDF_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_stdPDF_atTop k).comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) =
      fun x => (-1 : ℝ) ^ k * ((-x) ^ k * (gaussianPDFReal 0 1) (-x)) := by
    ext x; rw [stdPDF_eq, stdPDF_eq, neg_sq]
    have h1 : (-1 : ℝ) ^ k * (-x) ^ k = x ^ k := by rw [← mul_pow]; simp
    rw [← h1]; ring
  rw [heq]
  simpa using h.const_mul ((-1 : ℝ) ^ k)

private lemma integrable_pow_mul_stdPDF (k : ℕ) : Integrable (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) := by
  have hcont : Continuous (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) := by
    have : (fun x : ℝ => x ^ k * (gaussianPDFReal 0 1) x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
      ext x; rw [stdPDF_eq]; ring
    rw [this]; fun_prop
  have hdom : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have htop : Tendsto (fun x : ℝ => (1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_stdPDF_atTop k
    have h2 := tendsto_pow_mul_stdPDF_atTop (k + 2)
    have heq : (fun x : ℝ => (1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x)) =
        fun x => x ^ k * (gaussianPDFReal 0 1) x + x ^ (k + 2) * (gaussianPDFReal 0 1) x := by
      ext x; rw [pow_add]; ring
    rw [heq]; simpa using h0.add h2
  have hbot : Tendsto (fun x : ℝ => (1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x)) atBot (𝓝 0) := by
    have h0 := tendsto_pow_mul_stdPDF_atBot k
    have h2 := tendsto_pow_mul_stdPDF_atBot (k + 2)
    have heq : (fun x : ℝ => (1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x)) =
        fun x => x ^ k * (gaussianPDFReal 0 1) x + x ^ (k + 2) * (gaussianPDFReal 0 1) x := by
      ext x; rw [pow_add]; ring
    rw [heq]; simpa using h0.add h2
  obtain ⟨M1, hM1⟩ := (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  obtain ⟨M2, hM2⟩ := (hbot.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atBot
  let R := max (max (|M1|) (|M2|)) 1
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (Continuous.continuousOn (by fun_prop : Continuous (fun x : ℝ => (1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x))))
  refine Integrable.mono' (hdom.const_mul (max C 1)) hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  have hbd : |(1 + x ^ 2) * (x ^ k * (gaussianPDFReal 0 1) x)| ≤ max C 1 := by
    by_cases h1 : M1 ≤ x
    · have := hM1 x h1; rw [Real.dist_eq, sub_zero] at this
      exact le_trans (le_of_lt this) (le_max_right _ _)
    · by_cases h2 : x ≤ M2
      · have := hM2 x h2; rw [Real.dist_eq, sub_zero] at this
        exact le_trans (le_of_lt this) (le_max_right _ _)
      · have hxmem : x ∈ Set.Icc (-R) R := by
          constructor
          · have : -R ≤ -|M2| := neg_le_neg (le_trans (le_max_right _ _) (le_max_left _ _))
            linarith [neg_abs_le M2]
          · have : |M1| ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
            linarith [le_abs_self M1]
        exact le_trans (by simpa [Real.norm_eq_abs] using hC x hxmem) (le_max_left _ _)
  rw [abs_mul, abs_of_pos hpos] at hbd
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

private lemma integrable_mul_stdPDF_eval (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => (gaussianPDFReal 0 1) x * P.eval x) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have heq : (fun x => (gaussianPDFReal 0 1) x * (p + q).eval x) =
        fun x => (gaussianPDFReal 0 1) x * p.eval x + (gaussianPDFReal 0 1) x * q.eval x := by
      ext x; simp [mul_add]
    rw [heq]; exact hp.add hq
  · intro n a
    have heq : (fun x => (gaussianPDFReal 0 1) x * (Polynomial.monomial n a).eval x) =
        fun x => a * (x ^ n * (gaussianPDFReal 0 1) x) := by
      ext x; simp [Polynomial.eval_monomial]; ring
    rw [heq]; exact (integrable_pow_mul_stdPDF n).const_mul a

private lemma integrable_eval_gaussianReal (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : NNReal) ≠ 0)]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h1 := integrable_mul_stdPDF_eval P
  have heq : (fun x : ℝ => P.eval x * (gaussianPDF 0 1 x).toReal) =
      fun x => (gaussianPDFReal 0 1) x * P.eval x := by
    ext x; rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  rw [heq]; exact h1

private lemma tendsto_eval_mul_stdPDF_atTop (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x * (gaussianPDFReal 0 1) x) atTop (𝓝 0) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have heq : (fun x => (p + q).eval x * (gaussianPDFReal 0 1) x) =
        fun x => p.eval x * (gaussianPDFReal 0 1) x + q.eval x * (gaussianPDFReal 0 1) x := by
      ext x; simp [add_mul]
    rw [heq]; simpa using hp.add hq
  · intro n a
    have heq : (fun x => (Polynomial.monomial n a).eval x * (gaussianPDFReal 0 1) x) =
        fun x => a * (x ^ n * (gaussianPDFReal 0 1) x) := by
      ext x; simp [Polynomial.eval_monomial]; ring
    rw [heq]; simpa using (tendsto_pow_mul_stdPDF_atTop n).const_mul a

private lemma tendsto_eval_mul_stdPDF_atBot (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x * (gaussianPDFReal 0 1) x) atBot (𝓝 0) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have heq : (fun x => (p + q).eval x * (gaussianPDFReal 0 1) x) =
        fun x => p.eval x * (gaussianPDFReal 0 1) x + q.eval x * (gaussianPDFReal 0 1) x := by
      ext x; simp [add_mul]
    rw [heq]; simpa using hp.add hq
  · intro n a
    have heq : (fun x => (Polynomial.monomial n a).eval x * (gaussianPDFReal 0 1) x) =
        fun x => a * (x ^ n * (gaussianPDFReal 0 1) x) := by
      ext x; simp [Polynomial.eval_monomial]; ring
    rw [heq]; simpa using (tendsto_pow_mul_stdPDF_atBot n).const_mul a

/-- Gaussian integration by parts for polynomials: `E[X P(X)] = E[P'(X)]`. -/
private lemma integral_mul_eval_gaussianReal (P : Polynomial ℝ) :
    ∫ x, x * P.eval x ∂(gaussianReal 0 1) = ∫ x, P.derivative.eval x ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => P.eval t * (gaussianPDFReal 0 1) t)
      ((gaussianPDFReal 0 1) x * P.derivative.eval x - (gaussianPDFReal 0 1) x * (x * P.eval x)) x := fun x => by
    have h1 := (P.hasDerivAt x).mul (hasDerivAt_stdPDF x)
    have heq : P.derivative.eval x * (gaussianPDFReal 0 1) x + P.eval x * (-x * (gaussianPDFReal 0 1) x) =
        (gaussianPDFReal 0 1) x * P.derivative.eval x - (gaussianPDFReal 0 1) x * (x * P.eval x) := by ring
    exact heq ▸ h1
  have h1 : Integrable (fun x : ℝ => (gaussianPDFReal 0 1) x * P.derivative.eval x) :=
    integrable_mul_stdPDF_eval P.derivative
  have h2 : Integrable (fun x : ℝ => (gaussianPDFReal 0 1) x * (x * P.eval x)) := by
    have := integrable_mul_stdPDF_eval (Polynomial.X * P)
    have heq : (fun x : ℝ => (gaussianPDFReal 0 1) x * (Polynomial.X * P).eval x) =
        fun x => (gaussianPDFReal 0 1) x * (x * P.eval x) := by
      ext x; simp [Polynomial.eval_mul, Polynomial.eval_X]
    rwa [heq] at this
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv (h1.sub h2)
    (tendsto_eval_mul_stdPDF_atBot P) (tendsto_eval_mul_stdPDF_atTop P)
  rw [sub_self, integral_sub h1 h2] at hzero
  have : ∫ x : ℝ, (gaussianPDFReal 0 1) x * (x * P.eval x) = ∫ x : ℝ, (gaussianPDFReal 0 1) x * P.derivative.eval x := by
    linarith
  exact this

private lemma integral_sq_gauss1 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := integral_mul_eval_gaussianReal Polynomial.X
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one, integral_const,
    probReal_univ, one_smul] at h
  simpa [sq] using h

private lemma integral_pow_four_gauss1 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := integral_mul_eval_gaussianReal (Polynomial.X ^ 3)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.cast_ofNat] at h
  have h3 : ∫ x : ℝ, (3 : ℝ) * x ^ 2 ∂(gaussianReal 0 1) = 3 := by
    rw [integral_const_mul, integral_sq_gauss1, mul_one]
  have heq : (fun x : ℝ => x ^ 4) = fun x => x * x ^ 3 := by ext x; ring
  have heq2 : (fun x : ℝ => (3 : ℝ) * x ^ (3 - 1)) = fun x => (3 : ℝ) * x ^ 2 := by ext x; norm_num
  rw [heq, h, heq2, h3]


private lemma integral_hermiteR_mul (j k : ℕ) :
    ∫ x, ((Polynomial.hermite j).map (Int.castRingHom ℝ)).eval x *
      ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval x ∂(gaussianReal 0 1) =
    if j = k then (Nat.factorial j : ℝ) else 0 := by
  let gauss1 : Measure ℝ := gaussianReal 0 1
  let hermiteR : ℕ → Polynomial ℝ := fun m => (Polynomial.hermite m).map (Int.castRingHom ℝ)
  have hermiteR_zero : hermiteR 0 = 1 := by
    simp [hermiteR, Polynomial.hermite_zero]
  have hermiteR_one : hermiteR 1 = Polynomial.X := by
    simp [hermiteR]
  have hermiteR_succ (k : ℕ) :
      hermiteR (k + 1) = Polynomial.X * hermiteR k - (hermiteR k).derivative := by
    simp [hermiteR, Polynomial.hermite_succ, Polynomial.derivative_map]
  have integral_eval_mul_hermiteR_succ (P : Polynomial ℝ) (k : ℕ) :
      ∫ x, P.eval x * (hermiteR (k + 1)).eval x ∂gauss1 =
      ∫ x, P.derivative.eval x * (hermiteR k).eval x ∂gauss1 := by
    have h1 := integral_mul_eval_gaussianReal (P * hermiteR k)
    simp only [Polynomial.eval_mul, Polynomial.derivative_mul, Polynomial.eval_add] at h1
    have hsub : (fun x => P.eval x * (hermiteR (k + 1)).eval x) =
        fun x => x * (P.eval x * (hermiteR k).eval x) - P.eval x * (hermiteR k).derivative.eval x := by
      ext x; rw [hermiteR_succ]; simp; ring
    rw [hsub]
    have hint1 : Integrable (fun x => x * (P.eval x * (hermiteR k).eval x)) gauss1 := by
      have := integrable_eval_gaussianReal (Polynomial.X * (P * hermiteR k))
      have heq : (fun x => (Polynomial.X * (P * hermiteR k)).eval x) =
          fun x => x * (P.eval x * (hermiteR k).eval x) := by
        ext x; simp [Polynomial.eval_mul, Polynomial.eval_X]
      rwa [heq] at this
    have hint2 : Integrable (fun x => P.eval x * (hermiteR k).derivative.eval x) gauss1 := by
      simpa [Polynomial.eval_mul] using integrable_eval_gaussianReal (P * (hermiteR k).derivative)
    have hint3 : Integrable (fun x => P.derivative.eval x * (hermiteR k).eval x) gauss1 := by
      simpa [Polynomial.eval_mul] using integrable_eval_gaussianReal (P.derivative * hermiteR k)
    rw [integral_sub hint1 hint2, h1, integral_add hint3 hint2]
    ring
  have hermiteR_derivative_eq (k : ℕ) :
      (hermiteR (k + 1)).derivative = Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteR k := by
    induction k with
    | zero => simp [hermiteR_one, hermiteR_zero]
    | succ k ih =>
      rw [hermiteR_succ (k + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      rw [hermiteR_succ k]
      have hC : Polynomial.C ((k + 1 + 1 : ℕ) : ℝ) = Polynomial.C ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; rw [Polynomial.C_add, Polynomial.C_1]
      rw [hC]; ring
  change ∫ x, (hermiteR j).eval x * (hermiteR k).eval x ∂gauss1 = if j = k then (Nat.factorial j : ℝ) else 0
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [hermiteR_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h := integral_eval_mul_hermiteR_succ 1 j
      simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, Polynomial.eval_zero,
        zero_mul, integral_zero] at h
      simpa [hermiteR_zero, mul_comm] using h
  | succ k ih =>
    rw [integral_eval_mul_hermiteR_succ]
    cases j with
    | zero =>
      simp [hermiteR_zero]
    | succ j =>
      rw [hermiteR_derivative_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, integral_const_mul]
      rw [ih j]
      by_cases hjk : j = k
      · subst hjk; simp [Nat.factorial_succ]
      · simp [hjk]

private lemma sq_integral_sqrt_normSq_ge (n : ℕ) (hn : 0 < n) :
    (n : ℝ) - 2 ≤ (∫ x : Fin n → ℝ, Real.sqrt (∑ r : Fin n, x r ^ 2)
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) ^ 2 := by
  let gauss1 : Measure ℝ := gaussianReal 0 1
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let normSq : {n : ℕ} → (Fin n → ℝ) → ℝ := fun x => ∑ r, x r ^ 2
  have normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have integral_coord_pow {n : ℕ} (r : Fin n) (k : ℕ) :
      ∫ x : Fin n → ℝ, x r ^ k ∂(gaussPi n) = ∫ y : ℝ, y ^ k ∂gauss1 := by
    have heq : (fun x : Fin n → ℝ => x r ^ k) =
        fun x => ∏ j : Fin n, (if j = r then x j ^ k else 1) := by
      ext x; rw [Finset.prod_ite_eq']; simp
    rw [heq]; dsimp only [gaussPi]; rw [integral_fintype_prod_eq_prod (f := fun j y => if j = r then y ^ k else 1)]
    have : ∀ j : Fin n, ∫ y : ℝ, (if j = r then y ^ k else 1) ∂gaussianReal 0 1 =
        if j = r then ∫ y : ℝ, y ^ k ∂gauss1 else 1 := fun j => by
      by_cases hj : j = r <;> simp [hj, gauss1]
    simp_rw [this, Finset.prod_ite_eq']; simp
  have integral_coord_sq_mul_sq {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
      ∫ x : Fin n → ℝ, x r ^ 2 * x s ^ 2 ∂(gaussPi n) = 1 := by
    have heq : (fun x : Fin n → ℝ => x r ^ 2 * x s ^ 2) =
        fun x => ∏ j : Fin n, (if j = r then x j ^ 2 else if j = s then x j ^ 2 else 1) := by
      ext x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      simp only [hrs.symm, ↓reduceIte]
      have hone : ∏ j ∈ (Finset.univ.erase r).erase s,
          (if j = r then x j ^ 2 else if j = s then x j ^ 2 else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
        have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [hjr, hjs]
      rw [hone, mul_one]
    rw [heq]; dsimp only [gaussPi]; rw [integral_fintype_prod_eq_prod (f := fun j y => if j = r then y ^ 2 else if j = s then y ^ 2 else 1)]
    have : ∀ j : Fin n, ∫ y : ℝ, (if j = r then y ^ 2 else if j = s then y ^ 2 else 1) ∂gaussianReal 0 1 = 1 := fun j => by
      by_cases hjr : j = r
      · simp only [hjr, ↓reduceIte]; exact integral_sq_gauss1
      · by_cases hjs : j = s
        · simp only [if_neg hjr, if_pos hjs]; exact integral_sq_gauss1
        · simp [hjr, hjs]
    simp_rw [this, Finset.prod_const_one]
  have integrable_coord_pow {n : ℕ} (r : Fin n) (k : ℕ) :
      Integrable (fun x : Fin n → ℝ => x r ^ k) (gaussPi n) := by
    have heq : (fun x : Fin n → ℝ => x r ^ k) =
        fun x => ∏ j : Fin n, (if j = r then x j ^ k else 1) := by
      ext x; rw [Finset.prod_ite_eq']; simp
    rw [heq]
    refine Integrable.fintype_prod (f := fun j y => if j = r then y ^ k else 1) fun j => ?_
    by_cases hj : j = r
    · simp only [hj, ↓reduceIte]
      simpa [Polynomial.eval_pow, Polynomial.eval_X] using integrable_eval_gaussianReal (Polynomial.X ^ k)
    · simp only [hj, ↓reduceIte]; exact integrable_const 1
  have integrable_coord_sq_mul_sq {n : ℕ} (r s : Fin n) :
      Integrable (fun x : Fin n → ℝ => x r ^ 2 * x s ^ 2) (gaussPi n) := by
    by_cases hrs : r = s
    · subst hrs
      have heq : (fun x : Fin n → ℝ => x r ^ 2 * x r ^ 2) = fun x => x r ^ 4 := by ext x; ring
      rw [heq]; exact integrable_coord_pow r 4
    · have heq : (fun x : Fin n → ℝ => x r ^ 2 * x s ^ 2) =
          fun x => ∏ j : Fin n, (if j = r then x j ^ 2 else if j = s then x j ^ 2 else 1) := by
        ext x
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩)]
        simp only [Ne.symm hrs, ↓reduceIte]
        have hone : ∏ j ∈ (Finset.univ.erase r).erase s,
            (if j = r then x j ^ 2 else if j = s then x j ^ 2 else 1) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
          have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hjr, hjs]
        rw [hone, mul_one]
      rw [heq]
      refine Integrable.fintype_prod (f := fun j y => if j = r then y ^ 2 else if j = s then y ^ 2 else 1) fun j => ?_
      by_cases hjr : j = r
      · simp only [hjr, ↓reduceIte]
        have : (fun y : ℝ => y ^ 2) = fun y => (Polynomial.X ^ 2).eval y := by ext y; simp
        rw [this]; exact integrable_eval_gaussianReal (Polynomial.X ^ 2)
      · by_cases hjs : j = s
        · simp only [if_neg hjr, if_pos hjs]
          have : (fun y : ℝ => y ^ 2) = fun y => (Polynomial.X ^ 2).eval y := by ext y; simp
          rw [this]; exact integrable_eval_gaussianReal (Polynomial.X ^ 2)
        · simp only [hjr, hjs, ↓reduceIte]; exact integrable_const 1
  have integral_normSq {n : ℕ} : ∫ x : Fin n → ℝ, normSq x ∂(gaussPi n) = n := by
    dsimp only [normSq]
    rw [integral_finsetSum _ fun r _ => integrable_coord_pow r 2]
    simp_rw [integral_coord_pow]; dsimp only [gauss1]; simp_rw [integral_sq_gauss1]; simp
  have integral_normSq_sub_sq {n : ℕ} :
      ∫ x : Fin n → ℝ, (normSq x - (n : ℝ)) ^ 2 ∂(gaussPi n) = 2 * (n : ℝ) := by
    have hint_ns : Integrable (normSq (n := n)) (gaussPi n) :=
      integrable_finsetSum _ fun r _ => integrable_coord_pow r 2
    have hint_ns2 : Integrable (fun x : Fin n → ℝ => normSq x ^ 2) (gaussPi n) := by
      have heq : (fun x : Fin n → ℝ => normSq x ^ 2) =
          fun x => ∑ r : Fin n, ∑ s : Fin n, x r ^ 2 * x s ^ 2 := by
        ext x; dsimp only [normSq]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [heq]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => integrable_coord_sq_mul_sq r s
    have hns2 : ∫ x : Fin n → ℝ, normSq x ^ 2 ∂(gaussPi n) = (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
      have heq : (fun x : Fin n → ℝ => normSq x ^ 2) =
          fun x => ∑ r : Fin n, ∑ s : Fin n, x r ^ 2 * x s ^ 2 := by
        ext x; dsimp only [normSq]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [heq, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => integrable_coord_sq_mul_sq r s]
      have hrow : ∀ r : Fin n, (∫ x : Fin n → ℝ, ∑ s : Fin n, x r ^ 2 * x s ^ 2 ∂(gaussPi n)) = (n : ℝ) + 2 := fun r => by
        rw [integral_finsetSum _ fun s _ => integrable_coord_sq_mul_sq r s]
        have hterm : ∀ s : Fin n, ∫ x : Fin n → ℝ, x r ^ 2 * x s ^ 2 ∂(gaussPi n) = if s = r then 3 else 1 := fun s => by
          by_cases hsr : s = r
          · subst hsr; simp only [↓reduceIte]
            have : (fun x : Fin n → ℝ => x s ^ 2 * x s ^ 2) = fun x => x s ^ 4 := by ext x; ring
            rw [this, integral_coord_pow, integral_pow_four_gauss1]
          · simp only [hsr, ↓reduceIte]; exact integral_coord_sq_mul_sq (Ne.symm hsr)
        simp_rw [hterm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        have hrest : ∑ s ∈ Finset.univ.erase r, (if s = r then (3 : ℝ) else 1) = (n : ℝ) - 1 := by
          have : ∀ s ∈ Finset.univ.erase r, (if s = r then (3 : ℝ) else 1) = 1 := fun s hs =>
            if_neg (Finset.mem_erase.mp hs).1
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 r)
          rw [Nat.cast_sub hn1, Nat.cast_one]
        rw [hrest]; ring
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexp : (fun x : Fin n → ℝ => (normSq x - (n : ℝ)) ^ 2) =
        fun x => normSq x ^ 2 - 2 * (n : ℝ) * normSq x + (n : ℝ) ^ 2 := by ext x; ring
    have hint1 : Integrable (fun x : Fin n → ℝ => normSq x ^ 2 - 2 * (n : ℝ) * normSq x) (gaussPi n) :=
      hint_ns2.sub (hint_ns.const_mul _)
    rw [hexp, integral_add hint1 (integrable_const _),
      integral_sub hint_ns2 (hint_ns.const_mul _), integral_const_mul, hns2, integral_normSq]
    simp only [integral_const, probReal_univ, one_smul]; ring
  change (n : ℝ) - 2 ≤ (∫ x : Fin n → ℝ, Real.sqrt (normSq x) ∂(gaussPi n)) ^ 2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_int : Integrable (fun x : Fin n → ℝ => Real.sqrt (normSq x)) (gaussPi n) := by
    have hint_ns : Integrable (normSq (n := n)) (gaussPi n) :=
      integrable_finsetSum _ fun r _ => integrable_coord_pow r 2
    refine Integrable.mono' (hint_ns.add (integrable_const (1 : ℝ)))
      (by dsimp only [normSq]; fun_prop : Measurable (fun x : Fin n → ℝ => Real.sqrt (normSq x))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hsq : Real.sqrt (normSq x) ^ 2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
    nlinarith [sq_nonneg (Real.sqrt (normSq x) - 1)]
  have hint_ns : Integrable (normSq (n := n)) (gaussPi n) :=
    integrable_finsetSum _ fun r _ => integrable_coord_pow r 2
  have hint_sub : Integrable (fun x : Fin n → ℝ => (normSq x - (n : ℝ)) ^ 2 / (n : ℝ)) (gaussPi n) := by
    have hexp : (fun x : Fin n → ℝ => (normSq x - (n : ℝ)) ^ 2) =
        fun x => normSq x ^ 2 - 2 * (n : ℝ) * normSq x + (n : ℝ) ^ 2 := by ext x; ring
    have hint_ns2 : Integrable (fun x : Fin n → ℝ => normSq x ^ 2) (gaussPi n) := by
      have : (fun x : Fin n → ℝ => normSq x ^ 2) = fun x => ∑ r, ∑ s, x r ^ 2 * x s ^ 2 := by
        ext x; dsimp only [normSq]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [this]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => integrable_coord_sq_mul_sq r s
    exact ((hint_ns2.sub (hint_ns.const_mul (2 * (n : ℝ)))).add (integrable_const ((n : ℝ) ^ 2))).congr
      (ae_of_all _ fun x => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) |>.div_const _
  have hint_lhs : Integrable (fun x : Fin n → ℝ => (Real.sqrt (normSq x) - Real.sqrt n) ^ 2) (gaussPi n) := by
    have heq : (fun x : Fin n → ℝ => (Real.sqrt (normSq x) - Real.sqrt n) ^ 2) =
        fun x => normSq x - 2 * Real.sqrt n * Real.sqrt (normSq x) + (n : ℝ) := by
      ext x; rw [sub_sq, Real.sq_sqrt (normSq_nonneg x), Real.sq_sqrt (le_of_lt hnR)]; ring
    rw [heq]; exact (hint_ns.sub (hsqrt_int.const_mul _)).add (integrable_const _)
  have hpt : ∀ x : Fin n → ℝ,
      (Real.sqrt (normSq x) - Real.sqrt n) ^ 2 ≤ (normSq x - (n : ℝ)) ^ 2 / (n : ℝ) := fun x => by
    rw [le_div_iff₀ hnR]
    have hdiff : normSq x - (n : ℝ) = (Real.sqrt (normSq x) - Real.sqrt n) * (Real.sqrt (normSq x) + Real.sqrt n) := by
      have h1 := Real.sq_sqrt (normSq_nonneg x)
      have h2 := Real.sq_sqrt (le_of_lt hnR)
      nlinarith
    rw [hdiff, mul_pow]
    have hge : (n : ℝ) ≤ (Real.sqrt (normSq x) + Real.sqrt n) ^ 2 := by
      have h1 := Real.sqrt_nonneg (normSq x)
      have h2 := Real.sqrt_nonneg (n : ℝ)
      have h3 := Real.sq_sqrt (le_of_lt hnR)
      nlinarith
    nlinarith [sq_nonneg (Real.sqrt (normSq x) - Real.sqrt n)]
  have hle : ∫ x, (Real.sqrt (normSq x) - Real.sqrt n) ^ 2 ∂(gaussPi n) ≤ 2 := by
    calc ∫ x, (Real.sqrt (normSq x) - Real.sqrt n) ^ 2 ∂(gaussPi n)
        ≤ ∫ x, (normSq x - (n : ℝ)) ^ 2 / (n : ℝ) ∂(gaussPi n) :=
          integral_mono hint_lhs hint_sub hpt
      _ = (∫ x, (normSq x - (n : ℝ)) ^ 2 ∂(gaussPi n)) / (n : ℝ) := integral_div _ _
      _ = (2 * (n : ℝ)) / (n : ℝ) := by rw [integral_normSq_sub_sq]
      _ = 2 := by field_simp
  set μ := ∫ x : Fin n → ℝ, Real.sqrt (normSq x) ∂(gaussPi n)
  have heq : ∫ x, (Real.sqrt (normSq x) - Real.sqrt n) ^ 2 ∂(gaussPi n) =
      (n : ℝ) - 2 * Real.sqrt n * μ + (n : ℝ) := by
    have hfun : (fun x : Fin n → ℝ => (Real.sqrt (normSq x) - Real.sqrt n) ^ 2) =
        fun x => normSq x - 2 * Real.sqrt n * Real.sqrt (normSq x) + (n : ℝ) := by
      ext x; rw [sub_sq, Real.sq_sqrt (normSq_nonneg x), Real.sq_sqrt (le_of_lt hnR)]; ring
    have hint1 : Integrable (fun x : Fin n → ℝ => normSq x - 2 * Real.sqrt n * Real.sqrt (normSq x)) (gaussPi n) :=
      hint_ns.sub (hsqrt_int.const_mul _)
    rw [hfun, integral_add hint1 (integrable_const _),
      integral_sub hint_ns (hsqrt_int.const_mul _), integral_const_mul, integral_normSq]
    simp only [integral_const, probReal_univ, one_smul]; rfl
  rw [heq] at hle
  -- `2n - 2√n * μ ≤ 2`, i.e., `n - 1 ≤ √n * μ`, and `μ² + (μ - √n)² ≥ ...`
  -- Even simpler: `(μ - √n)² = μ² - 2√n μ + n ≥ 0`, so `n - μ² ≤ 2n - 2√n μ ≤ 2`!
  nlinarith [sq_nonneg (μ - Real.sqrt n), Real.sq_sqrt (le_of_lt hnR)]

private lemma integrable_mul_psiMulti_aux {n : ℕ} {f : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) (α : Fin n → ℕ) :
    Integrable (fun x => f x * ∏ r : Fin n,
      ((Polynomial.hermite (α r)).map (Int.castRingHom ℝ)).eval (x r) /
        Real.sqrt (Nat.factorial (α r) : ℝ))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  let gauss1 : Measure ℝ := gaussianReal 0 1
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let hermiteR : ℕ → Polynomial ℝ := fun k => (Polynomial.hermite k).map (Int.castRingHom ℝ)
  let psi : ℕ → ℝ → ℝ := fun k x => (hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ)
  let psiMulti : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x => ∏ r, psi (α r) (x r)
  have hermiteR_zero : hermiteR 0 = 1 := by simp [hermiteR, Polynomial.hermite_zero]
  have hermiteR_one : hermiteR 1 = Polynomial.X := by simp [hermiteR]
  have psi_zero (x : ℝ) : psi 0 x = 1 := by simp [psi, hermiteR_zero]
  have psi_one (x : ℝ) : psi 1 x = x := by simp [psi, hermiteR_one]
  have psi_orthonormal (j k : ℕ) :
      ∫ x, psi j x * psi k x ∂gauss1 = if j = k then 1 else 0 := by
    dsimp only [psi]
    have heq : (fun x => (hermiteR j).eval x / Real.sqrt (Nat.factorial j : ℝ) *
        ((hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ))) =
        fun x => (Real.sqrt (Nat.factorial j : ℝ) * Real.sqrt (Nat.factorial k : ℝ))⁻¹ *
          ((hermiteR j).eval x * (hermiteR k).eval x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_hermiteR_mul]
    by_cases hjk : j = k
    · subst hjk
      have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      simp only [↓reduceIte, Real.mul_self_sqrt (le_of_lt hpos)]
      exact inv_mul_cancel₀ (ne_of_gt hpos)
    · simp [hjk]
  have psiMulti_orthonormal {n : ℕ} (α β : Fin n → ℕ) :
      ∫ x, psiMulti α x * psiMulti β x ∂(gaussPi n) = if α = β then 1 else 0 := by
    have heq : (fun x : Fin n → ℝ => psiMulti α x * psiMulti β x) =
        fun x => ∏ r : Fin n, (psi (α r) (x r) * psi (β r) (x r)) := by
      ext x; simp [psiMulti, Finset.prod_mul_distrib]
    rw [heq]; dsimp only [gaussPi]; rw [integral_fintype_prod_eq_prod (f := fun r y => psi (α r) y * psi (β r) y)]
    simp_rw [show ∀ r, ∫ y, psi (α r) y * psi (β r) y ∂gaussianReal 0 1 =
        if α r = β r then 1 else 0 from fun r => psi_orthonormal (α r) (β r)]
    by_cases h : α = β
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ r : Fin n, α r ≠ β r := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
  have integrable_psiMulti {n : ℕ} (α : Fin n → ℕ) :
      Integrable (psiMulti α) (gaussPi n) := by
    have h1 : ∀ r : Fin n, Integrable (fun y : ℝ => psi (α r) y) gauss1 := fun r => by
      dsimp only [psi]
      have : (fun y : ℝ => (hermiteR (α r)).eval y / Real.sqrt (Nat.factorial (α r) : ℝ)) =
          fun y => (Real.sqrt (Nat.factorial (α r) : ℝ))⁻¹ * (hermiteR (α r)).eval y := by
        ext y; ring
      rw [this]; exact (integrable_eval_gaussianReal (hermiteR (α r))).const_mul _
    exact Integrable.fintype_prod (f := fun r y => psi (α r) y) h1
  have integrable_psiMulti_sq {n : ℕ} (α : Fin n → ℕ) :
      Integrable (fun x => psiMulti α x ^ 2) (gaussPi n) := by
    have heq : (fun x : Fin n → ℝ => psiMulti α x ^ 2) =
        fun x => ∏ r : Fin n, (psi (α r) (x r) ^ 2) := by
      ext x; simp [psiMulti, Finset.prod_pow]
    rw [heq]
    have h1 : ∀ r : Fin n, Integrable (fun y : ℝ => psi (α r) y ^ 2) gauss1 := fun r => by
      dsimp only [psi]
      have : (fun y : ℝ => ((hermiteR (α r)).eval y / Real.sqrt (Nat.factorial (α r) : ℝ)) ^ 2) =
          fun y => ((Nat.factorial (α r) : ℝ))⁻¹ * ((hermiteR (α r) * hermiteR (α r)).eval y) := by
        ext y; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Polynomial.eval_mul]; ring
      rw [this]; exact (integrable_eval_gaussianReal _).const_mul _
    exact Integrable.fintype_prod (f := fun r y => psi (α r) y ^ 2) h1
  have integrable_mul_psiMulti_of_bdd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {C : ℝ}
      (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) (α : Fin n → ℕ) :
      Integrable (fun x => f x * psiMulti α x) (gaussPi n) := by
    have hC : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hbdd 0)
    have hpsi_meas : Measurable (psiMulti α) := by
      dsimp only [psiMulti, psi]; fun_prop
    refine Integrable.mono' ((integrable_psiMulti α).norm.const_mul C)
      (hf.mul hpsi_meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbdd x) (abs_nonneg _)

  exact integrable_mul_psiMulti_of_bdd hf hbdd α

private lemma bessel_hermite_aux {n : ℕ} (S : Finset (Fin n → ℕ)) {f : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) :
    ∑ α ∈ S, (∫ x, f x * (∏ r : Fin n,
      ((Polynomial.hermite (α r)).map (Int.castRingHom ℝ)).eval (x r) /
        Real.sqrt (Nat.factorial (α r) : ℝ))
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) ^ 2 ≤
    ∫ x, f x ^ 2 ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  let gauss1 : Measure ℝ := gaussianReal 0 1
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let hermiteR : ℕ → Polynomial ℝ := fun k => (Polynomial.hermite k).map (Int.castRingHom ℝ)
  let psi : ℕ → ℝ → ℝ := fun k x => (hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ)
  let psiMulti : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x => ∏ r, psi (α r) (x r)
  let hermiteCoeff {d : ℕ} (g : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) : ℝ :=
    ∫ x, g x * psiMulti α x ∂(gaussPi d)
  have hermiteR_zero : hermiteR 0 = 1 := by simp [hermiteR, Polynomial.hermite_zero]
  have hermiteR_one : hermiteR 1 = Polynomial.X := by simp [hermiteR]
  have psi_zero (x : ℝ) : psi 0 x = 1 := by simp [psi, hermiteR_zero]
  have psi_one (x : ℝ) : psi 1 x = x := by simp [psi, hermiteR_one]
  have psi_orthonormal (j k : ℕ) :
      ∫ x, psi j x * psi k x ∂gauss1 = if j = k then 1 else 0 := by
    dsimp only [psi]
    have heq : (fun x => (hermiteR j).eval x / Real.sqrt (Nat.factorial j : ℝ) *
        ((hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ))) =
        fun x => (Real.sqrt (Nat.factorial j : ℝ) * Real.sqrt (Nat.factorial k : ℝ))⁻¹ *
          ((hermiteR j).eval x * (hermiteR k).eval x) := by
      ext x; ring
    rw [heq, integral_const_mul, integral_hermiteR_mul]
    by_cases hjk : j = k
    · subst hjk
      have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      simp only [↓reduceIte, Real.mul_self_sqrt (le_of_lt hpos)]
      exact inv_mul_cancel₀ (ne_of_gt hpos)
    · simp [hjk]
  have psiMulti_orthonormal {n : ℕ} (α β : Fin n → ℕ) :
      ∫ x, psiMulti α x * psiMulti β x ∂(gaussPi n) = if α = β then 1 else 0 := by
    have heq : (fun x : Fin n → ℝ => psiMulti α x * psiMulti β x) =
        fun x => ∏ r : Fin n, (psi (α r) (x r) * psi (β r) (x r)) := by
      ext x; simp [psiMulti, Finset.prod_mul_distrib]
    rw [heq]; dsimp only [gaussPi]; rw [integral_fintype_prod_eq_prod (f := fun r y => psi (α r) y * psi (β r) y)]
    simp_rw [show ∀ r, ∫ y, psi (α r) y * psi (β r) y ∂gaussianReal 0 1 =
        if α r = β r then 1 else 0 from fun r => psi_orthonormal (α r) (β r)]
    by_cases h : α = β
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ r : Fin n, α r ≠ β r := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
  have integrable_psiMulti {n : ℕ} (α : Fin n → ℕ) :
      Integrable (psiMulti α) (gaussPi n) := by
    have h1 : ∀ r : Fin n, Integrable (fun y : ℝ => psi (α r) y) gauss1 := fun r => by
      dsimp only [psi]
      have : (fun y : ℝ => (hermiteR (α r)).eval y / Real.sqrt (Nat.factorial (α r) : ℝ)) =
          fun y => (Real.sqrt (Nat.factorial (α r) : ℝ))⁻¹ * (hermiteR (α r)).eval y := by
        ext y; ring
      rw [this]; exact (integrable_eval_gaussianReal (hermiteR (α r))).const_mul _
    exact Integrable.fintype_prod (f := fun r y => psi (α r) y) h1
  have integrable_psiMulti_sq {n : ℕ} (α : Fin n → ℕ) :
      Integrable (fun x => psiMulti α x ^ 2) (gaussPi n) := by
    have heq : (fun x : Fin n → ℝ => psiMulti α x ^ 2) =
        fun x => ∏ r : Fin n, (psi (α r) (x r) ^ 2) := by
      ext x; simp [psiMulti, Finset.prod_pow]
    rw [heq]
    have h1 : ∀ r : Fin n, Integrable (fun y : ℝ => psi (α r) y ^ 2) gauss1 := fun r => by
      dsimp only [psi]
      have : (fun y : ℝ => ((hermiteR (α r)).eval y / Real.sqrt (Nat.factorial (α r) : ℝ)) ^ 2) =
          fun y => ((Nat.factorial (α r) : ℝ))⁻¹ * ((hermiteR (α r) * hermiteR (α r)).eval y) := by
        ext y; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Polynomial.eval_mul]; ring
      rw [this]; exact (integrable_eval_gaussianReal _).const_mul _
    exact Integrable.fintype_prod (f := fun r y => psi (α r) y ^ 2) h1
  have integrable_mul_psiMulti_of_bdd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {C : ℝ}
      (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) (α : Fin n → ℕ) :
      Integrable (fun x => f x * psiMulti α x) (gaussPi n) := by
    have hC : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hbdd 0)
    have hpsi_meas : Measurable (psiMulti α) := by
      dsimp only [psiMulti, psi]; fun_prop
    refine Integrable.mono' ((integrable_psiMulti α).norm.const_mul C)
      (hf.mul hpsi_meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbdd x) (abs_nonneg _)
  have integrable_psiMulti_mul_psiMulti {n : ℕ} (α β : Fin n → ℕ) :
      Integrable (fun x => psiMulti α x * psiMulti β x) (gaussPi n) := by
    have hmeas : Measurable (fun x : Fin n → ℝ => psiMulti α x * psiMulti β x) := by
      dsimp only [psiMulti, psi]; fun_prop
    refine Integrable.mono' (((integrable_psiMulti_sq α).add (integrable_psiMulti_sq β)).const_mul (1/2 : ℝ))
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    have : 0 ≤ (|psiMulti α x| - |psiMulti β x|) ^ 2 := sq_nonneg _
    have h1 : |psiMulti α x| ^ 2 = psiMulti α x ^ 2 := sq_abs _
    have h2 : |psiMulti β x| ^ 2 = psiMulti β x ^ 2 := sq_abs _
    nlinarith
  have bessel_hermite {n : ℕ} (S : Finset (Fin n → ℕ)) {f : (Fin n → ℝ) → ℝ} {C : ℝ}
      (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) :
      ∑ α ∈ S, hermiteCoeff f α ^ 2 ≤ ∫ x, f x ^ 2 ∂(gaussPi n) := by
    have hC : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hbdd 0)
    have hf2 : Integrable (fun x => f x ^ 2) (gaussPi n) := by
      refine Integrable.mono' (integrable_const (C ^ 2)) (hf.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2
    have hcross : ∀ α ∈ S, Integrable (fun x => hermiteCoeff f α * (f x * psiMulti α x)) (gaussPi n) :=
      fun α _ => (integrable_mul_psiMulti_of_bdd hf hbdd α).const_mul _
    have hpair : ∀ α ∈ S, ∀ β ∈ S,
        Integrable (fun x => (hermiteCoeff f α * hermiteCoeff f β) * (psiMulti α x * psiMulti β x)) (gaussPi n) :=
      fun α _ β _ => (integrable_psiMulti_mul_psiMulti α β).const_mul _
    have hnn : 0 ≤ ∫ x, (f x - ∑ α ∈ S, hermiteCoeff f α * psiMulti α x) ^ 2 ∂(gaussPi n) :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : ∀ x : Fin n → ℝ,
        (f x - ∑ α ∈ S, hermiteCoeff f α * psiMulti α x) ^ 2 =
        f x ^ 2 - 2 * (∑ α ∈ S, hermiteCoeff f α * (f x * psiMulti α x)) +
        ∑ α ∈ S, ∑ β ∈ S, (hermiteCoeff f α * hermiteCoeff f β) * (psiMulti α x * psiMulti β x) := fun x => by
      rw [sub_sq, sq (∑ α ∈ S, hermiteCoeff f α * psiMulti α x), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun α _ => by ring
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hexp] at hnn
    have hint_sum1 : Integrable (fun x => 2 * ∑ α ∈ S, hermiteCoeff f α * (f x * psiMulti α x)) (gaussPi n) :=
      (integrable_finsetSum S hcross).const_mul 2
    have hint_sum2 : Integrable (fun x => ∑ α ∈ S, ∑ β ∈ S,
        (hermiteCoeff f α * hermiteCoeff f β) * (psiMulti α x * psiMulti β x)) (gaussPi n) :=
      integrable_finsetSum S fun α hα => integrable_finsetSum S fun β hβ => hpair α hα β hβ
    have hint_sub : Integrable (fun x => f x ^ 2 - 2 * ∑ α ∈ S, hermiteCoeff f α * (f x * psiMulti α x)) (gaussPi n) :=
      hf2.sub hint_sum1
    rw [integral_add hint_sub hint_sum2, integral_sub hf2 hint_sum1,
      integral_const_mul, integral_finsetSum S hcross] at hnn
    have hterm1 : ∑ α ∈ S, ∫ x, hermiteCoeff f α * (f x * psiMulti α x) ∂(gaussPi n) =
        ∑ α ∈ S, hermiteCoeff f α ^ 2 := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_const_mul]; dsimp only [hermiteCoeff]; ring
    have hterm2 : ∫ x, (∑ α ∈ S, ∑ β ∈ S,
        (hermiteCoeff f α * hermiteCoeff f β) * (psiMulti α x * psiMulti β x)) ∂(gaussPi n) =
        ∑ α ∈ S, hermiteCoeff f α ^ 2 := by
      rw [integral_finsetSum S fun α hα => integrable_finsetSum S fun β hβ => hpair α hα β hβ]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [integral_finsetSum S fun β hβ => hpair α hα β hβ]
      simp_rw [integral_const_mul, psiMulti_orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq S α]; simp [hα, sq]
    rw [hterm1, hterm2] at hnn
    linarith
  exact bessel_hermite S hf hbdd

private lemma sdp_unitVec_ge_aux {n M : ℕ} (hn : 0 < n) (hM : 1 ≤ M) (q : ℕ → ℝ) (hq1 : q 1 = 1) :
    let Qmax := ∑ m ∈ Finset.range (M + 1), |q m|
    let u : (Fin n → ℝ) → Fin n → ℝ := fun x =>
      if (∑ r : Fin n, x r ^ 2) = 0 then fun r => if r.1 = 0 then 1 else 0
      else fun r => x r / Real.sqrt (∑ r : Fin n, x r ^ 2)
    1 - 2 * (1 + Qmax) / (n : ℝ) ≤
      ∑ r : Fin n, ∑ m ∈ Finset.range (M + 1), q m *
        ∑ α ∈ ((Finset.univ : Finset (Fin n → Fin (m + 1))).map
            ⟨fun f r => (f r : ℕ), fun _ _ h => funext fun r => Fin.ext (congrFun h r)⟩).filter
            (fun α => ∑ r : Fin n, α r = m),
          (∫ x, u x r * (∏ j : Fin n,
            ((Polynomial.hermite (α j)).map (Int.castRingHom ℝ)).eval (x j) /
              Real.sqrt (Nat.factorial (α j) : ℝ))
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) *
          (∫ x, u x r * (∏ j : Fin n,
            ((Polynomial.hermite (α j)).map (Int.castRingHom ℝ)).eval (x j) /
              Real.sqrt (Nat.factorial (α j) : ℝ))
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  let gauss1 : Measure ℝ := gaussianReal 0 1
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let hermiteR : ℕ → Polynomial ℝ := fun k => (Polynomial.hermite k).map (Int.castRingHom ℝ)
  let psi : ℕ → ℝ → ℝ := fun k x => (hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ)
  let psiMulti : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x => ∏ r, psi (α r) (x r)
  let multiIdxDeg (d m : ℕ) : Finset (Fin d → ℕ) :=
    ((Finset.univ : Finset (Fin d → Fin (m + 1))).map
      ⟨fun f r => (f r : ℕ), fun _ _ h => funext fun r => Fin.ext (congrFun h r)⟩).filter
      (fun α => ∑ r : Fin d, α r = m)
  let hermiteCoeff {d : ℕ} (g : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) : ℝ :=
    ∫ x, g x * psiMulti α x ∂(gaussPi d)
  let hermiteProjInner {d : ℕ} (m : ℕ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
    ∑ α ∈ multiIdxDeg d m, hermiteCoeff f α * hermiteCoeff g α
  let hermiteGameVal {d : ℕ} (M' : ℕ) (q' : ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
    ∑ m ∈ Finset.range (M' + 1), q' m * hermiteProjInner m f g
  let normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ r, x r ^ 2
  have normSq_nonneg : ∀ {d : ℕ} (x : Fin d → ℝ), 0 ≤ normSq x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let unitVec (d : ℕ) (_hd : 0 < d) (x : Fin d → ℝ) : Fin d → ℝ :=
    if normSq x = 0 then fun r => if r.1 = 0 then 1 else 0
    else fun r => x r / Real.sqrt (normSq x)
  have hermiteR_zero : hermiteR 0 = 1 := by simp [hermiteR, Polynomial.hermite_zero]
  have hermiteR_one : hermiteR 1 = Polynomial.X := by simp [hermiteR]
  have psi_zero (x : ℝ) : psi 0 x = 1 := by simp [psi, hermiteR_zero]
  have psi_one (x : ℝ) : psi 1 x = x := by simp [psi, hermiteR_one]
  have mem_multiIdxDeg {n m : ℕ} {α : Fin n → ℕ} :
      α ∈ multiIdxDeg n m ↔ ∑ r : Fin n, α r = m := by
    simp only [multiIdxDeg, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro hsum
      refine ⟨⟨fun r => ⟨α r, Nat.lt_succ_of_le ?_⟩, ?_⟩, hsum⟩
      · calc α r ≤ ∑ j : Fin n, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          _ = m := hsum
      · rfl
  have multiIdxDeg_disjoint {n m₁ m₂ : ℕ} (h : m₁ ≠ m₂) :
      Disjoint (multiIdxDeg n m₁) (multiIdxDeg n m₂) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [mem_multiIdxDeg] at h1 h2
    exact h (h1.symm.trans h2)
  have unitVec_normSq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
      ∑ r : Fin n, unitVec n hn x r ^ 2 = 1 := by
    dsimp only [unitVec]
    split_ifs with h0
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [↓reduceIte, one_pow]
      have hrest : ∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          (if r.1 = 0 then (1 : ℝ) else 0) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne : r.1 ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [hne]
      rw [hrest, add_zero]
    · simp_rw [div_pow, Real.sq_sqrt (normSq_nonneg x), ← Finset.sum_div]
      exact div_self h0
  have unitVec_abs_le_one {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r : Fin n) :
      |unitVec n hn x r| ≤ 1 := by
    have h1 : unitVec n hn x r ^ 2 ≤ 1 := by
      calc unitVec n hn x r ^ 2
          ≤ ∑ j : Fin n, unitVec n hn x j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
        _ = 1 := unitVec_normSq hn x
    nlinarith [sq_abs (unitVec n hn x r), abs_nonneg (unitVec n hn x r)]
  have measurable_unitVec_coord {n : ℕ} (hn : 0 < n) (r : Fin n) :
      Measurable (fun x : Fin n → ℝ => unitVec n hn x r) := by
    have hns : Measurable (normSq (n := n)) := by dsimp only [normSq]; fun_prop
    have hset : MeasurableSet {x : Fin n → ℝ | normSq x = 0} := hns (measurableSet_singleton 0)
    have heq : (fun x : Fin n → ℝ => unitVec n hn x r) =
        fun x => if normSq x = 0 then (if r.1 = 0 then 1 else 0) else x r / Real.sqrt (normSq x) := by
      ext x; by_cases h0 : normSq x = 0 <;> simp [unitVec, h0]
    rw [heq]
    exact Measurable.ite hset measurable_const (by fun_prop)

  /- Continuous SDP lower bound for `Q = ∑_{m=0}^M q_m Π_m` with `q_1 = 1`:
  `∑_r ⟨u_r, Q u_r⟩ ≥ 1 - 2(1 + Qmax)/n`. -/
  have sdp_unitVec_ge {n M : ℕ} (hn : 0 < n) (hM : 1 ≤ M) (q : ℕ → ℝ) (hq1 : q 1 = 1) :
      let Qmax := ∑ m ∈ Finset.range (M + 1), |q m|
      1 - 2 * (1 + Qmax) / (n : ℝ) ≤
        ∑ r : Fin n, hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
    intro Qmax
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hQmax_nn : 0 ≤ Qmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- Step 1: degree-1 projection is at least `1 - 2/n`
    have hdeg1 : 1 - 2 / (n : ℝ) ≤
        ∑ r : Fin n, hermiteProjInner 1 (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
      have hdiag : ∀ r : Fin n,
          hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) ^ 2 ≤
          hermiteProjInner 1 (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := fun r => by
        dsimp only [hermiteProjInner]
        have hmem : (Pi.single r 1 : Fin n → ℕ) ∈ multiIdxDeg n 1 := by
          rw [mem_multiIdxDeg]; simp
        calc hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) ^ 2
            = hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) *
              hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) := sq _
          _ ≤ ∑ α ∈ multiIdxDeg n 1,
              hermiteCoeff (fun x => unitVec n hn x r) α * hermiteCoeff (fun x => unitVec n hn x r) α :=
              Finset.single_le_sum (fun α _ => mul_self_nonneg _) hmem
      have hsum_coeff : ∑ r : Fin n, hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) =
          ∫ x : Fin n → ℝ, Real.sqrt (normSq x) ∂(gaussPi n) := by
        dsimp only [hermiteCoeff]
        have hint : ∀ r : Fin n, Integrable (fun x => unitVec n hn x r * psiMulti (Pi.single r 1) x) (gaussPi n) :=
          fun r => integrable_mul_psiMulti_aux (measurable_unitVec_coord hn r) (fun x => unitVec_abs_le_one hn x r) _
        rw [← integral_finsetSum _ fun r _ => hint r]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hpsi : ∀ r : Fin n, psiMulti (Pi.single r 1) x = x r := fun r => by
          dsimp only [psiMulti]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
          simp only [Pi.single_eq_same, psi_one]
          have hone : ∏ j ∈ Finset.univ.erase r, psi ((Pi.single r 1 : Fin n → ℕ) j) (x j) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, psi_zero]
          rw [hone, mul_one]
        simp_rw [hpsi]
        dsimp only [unitVec]
        split_ifs with h0
        · have hxr : ∀ r : Fin n, x r = 0 := fun r => by
            have hle : x r ^ 2 ≤ 0 := by
              calc x r ^ 2 ≤ ∑ j : Fin n, x j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
                _ = normSq x := rfl
                _ = 0 := h0
            nlinarith [sq_nonneg (x r)]
          simp [hxr, h0]
        · simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
          have hpos : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x) (Ne.symm h0)
          rw [show (∑ r : Fin n, x r ^ 2) = normSq x from rfl, div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hpos)),
            Real.mul_self_sqrt (normSq_nonneg x)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun r : Fin n => hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hsum_coeff] at hcs
      have hsq := sq_integral_sqrt_normSq_ge n hn
      have hge_sum : (n : ℝ) - 2 ≤ (n : ℝ) * ∑ r : Fin n,
          hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) ^ 2 := le_trans hsq hcs
      have hge_div : 1 - 2 / (n : ℝ) ≤ ∑ r : Fin n,
          hermiteCoeff (fun x => unitVec n hn x r) (Pi.single r 1) ^ 2 := by
        have h1 : ((n : ℝ) - 2) / (n : ℝ) = 1 - 2 / (n : ℝ) := by field_simp
        rw [← h1, div_le_iff₀ hnR]; linarith
      exact le_trans hge_div (Finset.sum_le_sum fun r _ => hdiag r)
    -- Step 2: Bessel bounds the sum of all other degrees `m ≠ 1` by `2/n`
    have hother : ∑ m ∈ (Finset.range (M + 1)).erase 1,
        ∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) ≤ 2 / (n : ℝ) := by
      have hS : ∀ r : Fin n,
          ∑ m ∈ Finset.range (M + 1), hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) ≤
          ∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n) := fun r => by
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) (multiIdxDeg n) :=
          fun m₁ _ m₂ _ hne => multiIdxDeg_disjoint hne
        have hbi : ∑ α ∈ (Finset.range (M + 1)).biUnion (multiIdxDeg n),
            hermiteCoeff (fun x => unitVec n hn x r) α ^ 2 =
            ∑ m ∈ Finset.range (M + 1), hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [hermiteProjInner]; refine Finset.sum_congr rfl fun α _ => sq _
        rw [← hbi]
        exact bessel_hermite_aux _ (measurable_unitVec_coord hn r) (fun x => unitVec_abs_le_one hn x r)
      have hsum_all : ∑ m ∈ Finset.range (M + 1),
          ∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) ≤ 1 := by
        rw [Finset.sum_comm]
        calc ∑ r : Fin n, ∑ m ∈ Finset.range (M + 1),
                hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r)
            ≤ ∑ r : Fin n, ∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n) := Finset.sum_le_sum fun r _ => hS r
          _ = ∫ x, (∑ r : Fin n, unitVec n hn x r ^ 2) ∂(gaussPi n) := by
              rw [← integral_finsetSum]
              intro r _
              refine Integrable.mono' (integrable_const (1 : ℝ))
                ((measurable_unitVec_coord hn r).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              have := unitVec_abs_le_one hn x r; nlinarith [abs_nonneg (unitVec n hn x r)]
          _ = 1 := by simp_rw [unitVec_normSq hn]; simp
      have h1mem : 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h1mem] at hsum_all
      linarith
    -- Step 3: combine `q_1 = 1` with `|q_m| ≤ Qmax`
    dsimp only [hermiteGameVal]
    rw [Finset.sum_comm]
    have h1mem : 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp_rw [← Finset.mul_sum]
    rw [hq1, one_mul]
    have htail : -(Qmax * (2 / (n : ℝ))) ≤
        ∑ m ∈ (Finset.range (M + 1)).erase 1,
          q m * ∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
      have hterm : ∀ m ∈ (Finset.range (M + 1)).erase 1,
          -Qmax * (∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r)) ≤
          q m * (∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r)) := fun m hm => by
        have hnn : 0 ≤ ∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) :=
          Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun α _ => mul_self_nonneg _
        have hqle : |q m| ≤ Qmax :=
          Finset.single_le_sum (f := fun m => |q m|) (fun _ _ => abs_nonneg _) (Finset.mem_erase.mp hm).2
        have : -Qmax ≤ q m := by linarith [neg_abs_le (q m)]
        exact mul_le_mul_of_nonneg_right this hnn
      calc -(Qmax * (2 / (n : ℝ)))
          = -Qmax * (2 / (n : ℝ)) := by ring
        _ ≤ -Qmax * ∑ m ∈ (Finset.range (M + 1)).erase 1,
              ∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
              nlinarith
        _ = ∑ m ∈ (Finset.range (M + 1)).erase 1,
              -Qmax * (∑ r : Fin n, hermiteProjInner m (fun x => unitVec n hn x r) (fun x => unitVec n hn x r)) :=
              Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum hterm
    have hring : 1 - 2 * (1 + Qmax) / (n : ℝ) = (1 - 2 / (n : ℝ)) - Qmax * (2 / (n : ℝ)) := by ring
    linarith
  exact sdp_unitVec_ge hn hM q hq1

set_option maxHeartbeats 800000 in
private lemma lower_of_H2 (h2 : H2) :
    ∀ K : ℝ, K < 1773 / 1000 → ¬ OMA.S_aist_real_grothendieck_constant.Works K := by
  rcases h2 with ⟨M, q, vstar, hM, hq1, hvstar, hv_ge, hbound⟩
  let gaussPi : (d : ℕ) → Measure (Fin d → ℝ) := fun d => Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let hermiteR : ℕ → Polynomial ℝ := fun k => (Polynomial.hermite k).map (Int.castRingHom ℝ)
  let psi : ℕ → ℝ → ℝ := fun k x => (hermiteR k).eval x / Real.sqrt (Nat.factorial k : ℝ)
  let psiMulti : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x => ∏ r, psi (α r) (x r)
  let multiIdxDeg (d m : ℕ) : Finset (Fin d → ℕ) :=
    ((Finset.univ : Finset (Fin d → Fin (m + 1))).map
      ⟨fun f r => (f r : ℕ), fun _ _ h => funext fun r => Fin.ext (congrFun h r)⟩).filter
      (fun α => ∑ r : Fin d, α r = m)
  let hermiteCoeff {d : ℕ} (g : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) : ℝ :=
    ∫ x, g x * psiMulti α x ∂(gaussPi d)
  let hermiteProjInner {d : ℕ} (m : ℕ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
    ∑ α ∈ multiIdxDeg d m, hermiteCoeff f α * hermiteCoeff g α
  let hermiteGameVal {d : ℕ} (M' : ℕ) (q' : ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
    ∑ m ∈ Finset.range (M' + 1), q' m * hermiteProjInner m f g
  let normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ r, x r ^ 2
  have normSq_nonneg : ∀ {d : ℕ} (x : Fin d → ℝ), 0 ≤ normSq x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let unitVec (d : ℕ) (_hd : 0 < d) (x : Fin d → ℝ) : Fin d → ℝ :=
    if normSq x = 0 then fun r => if r.1 = 0 then 1 else 0
    else fun r => x r / Real.sqrt (normSq x)
  have integrable_mul_psiMulti_of_bdd : ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ} {C : ℝ},
      Measurable f → (∀ x, |f x| ≤ C) → ∀ (α : Fin d → ℕ), Integrable (fun x => f x * psiMulti α x) (gaussPi d) :=
    fun hf hbdd α => integrable_mul_psiMulti_aux hf hbdd α
  have unitVec_normSq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
      ∑ r : Fin n, unitVec n hn x r ^ 2 = 1 := by
    dsimp only [unitVec]
    split_ifs with h0
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [↓reduceIte, one_pow]
      have hrest : ∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          (if r.1 = 0 then (1 : ℝ) else 0) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne : r.1 ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        simp [hne]
      rw [hrest, add_zero]
    · simp_rw [div_pow, Real.sq_sqrt (normSq_nonneg x), ← Finset.sum_div]
      exact div_self h0
  have unitVec_abs_le_one {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r : Fin n) :
      |unitVec n hn x r| ≤ 1 := by
    have h1 : unitVec n hn x r ^ 2 ≤ 1 := by
      calc unitVec n hn x r ^ 2
          ≤ ∑ j : Fin n, unitVec n hn x j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
        _ = 1 := unitVec_normSq hn x
    nlinarith [sq_abs (unitVec n hn x r), abs_nonneg (unitVec n hn x r)]
  have measurable_unitVec_coord {n : ℕ} (hn : 0 < n) (r : Fin n) :
      Measurable (fun x : Fin n → ℝ => unitVec n hn x r) := by
    have hns : Measurable (normSq (n := n)) := by dsimp only [normSq]; fun_prop
    have hset : MeasurableSet {x : Fin n → ℝ | normSq x = 0} := hns (measurableSet_singleton 0)
    have heq : (fun x : Fin n → ℝ => unitVec n hn x r) =
        fun x => if normSq x = 0 then (if r.1 = 0 then 1 else 0) else x r / Real.sqrt (normSq x) := by
      ext x; by_cases h0 : normSq x = 0 <;> simp [unitVec, h0]
    rw [heq]
    exact Measurable.ite hset measurable_const (by fun_prop)

  have hermiteCoeff_finset_sum {n : ℕ} {ι : Type} (s : Finset ι)
      (c : ι → ℝ) (f : ι → (Fin n → ℝ) → ℝ)
      (hf : ∀ i ∈ s, Measurable (f i)) (hbdd : ∀ i ∈ s, ∃ C, ∀ x, |f i x| ≤ C) (α : Fin n → ℕ) :
      hermiteCoeff (fun x => ∑ i ∈ s, c i * f i x) α = ∑ i ∈ s, c i * hermiteCoeff (f i) α := by
    dsimp only [hermiteCoeff]
    have heq : (fun x => (∑ i ∈ s, c i * f i x) * psiMulti α x) =
        fun x => ∑ i ∈ s, c i * (f i x * psiMulti α x) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · intro i hi
      rcases hbdd i hi with ⟨C, hC⟩
      exact (integrable_mul_psiMulti_of_bdd (hf i hi) hC α).const_mul (c i)
  have hermiteGameVal_finset_sum {n M : ℕ} {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
      (q : ℕ → ℝ) (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ)
      (f : ι₁ → (Fin n → ℝ) → ℝ) (g : ι₂ → (Fin n → ℝ) → ℝ)
      (hf : ∀ i ∈ s₁, Measurable (f i)) (hb₁ : ∀ i ∈ s₁, ∃ C, ∀ x, |f i x| ≤ C)
      (hg : ∀ j ∈ s₂, Measurable (g j)) (hb₂ : ∀ j ∈ s₂, ∃ C, ∀ x, |g j x| ≤ C) :
      hermiteGameVal M q (fun x => ∑ i ∈ s₁, c₁ i * f i x) (fun x => ∑ j ∈ s₂, c₂ j * g j x) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, c₁ i * c₂ j * hermiteGameVal M q (f i) (g j) := by
    dsimp only [hermiteGameVal, hermiteProjInner]
    simp_rw [hermiteCoeff_finset_sum s₁ c₁ f hf hb₁, hermiteCoeff_finset_sum s₂ c₂ g hg hb₂]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ m ∈ Finset.range (M + 1), ∑ α ∈ multiIdxDeg n m, ∑ i ∈ s₁, ∑ j ∈ s₂,
            q m * (c₁ i * hermiteCoeff (f i) α * (c₂ j * hermiteCoeff (g j) α))
        = ∑ m ∈ Finset.range (M + 1), ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ α ∈ multiIdxDeg n m,
            q m * (c₁ i * hermiteCoeff (f i) α * (c₂ j * hermiteCoeff (g j) α)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ m ∈ Finset.range (M + 1), ∑ α ∈ multiIdxDeg n m,
            c₁ i * c₂ j * (q m * (hermiteCoeff (f i) α * hermiteCoeff (g j) α)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl
  have abs_hermiteGameVal_le {n M : ℕ} (q : ℕ → ℝ) {f g : (Fin n → ℝ) → ℝ} {Cf Cg : ℝ}
      (hf : Measurable f) (hbf : ∀ x, |f x| ≤ Cf)
      (hg : Measurable g) (hbg : ∀ x, |g x| ≤ Cg) :
      |hermiteGameVal M q f g| ≤
        (∑ m ∈ Finset.range (M + 1), |q m|) *
        Real.sqrt (∫ x, f x ^ 2 ∂(gaussPi n)) * Real.sqrt (∫ x, g x ^ 2 ∂(gaussPi n)) := by
    dsimp only [hermiteGameVal]
    calc |∑ m ∈ Finset.range (M + 1), q m * hermiteProjInner m f g|
        ≤ ∑ m ∈ Finset.range (M + 1), |q m * hermiteProjInner m f g| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range (M + 1), |q m| * |hermiteProjInner m f g| := by
          refine Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m ∈ Finset.range (M + 1), |q m| *
            (Real.sqrt (∫ x, f x ^ 2 ∂(gaussPi n)) * Real.sqrt (∫ x, g x ^ 2 ∂(gaussPi n))) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          dsimp only [hermiteProjInner]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (multiIdxDeg n m)
            (fun α => |hermiteCoeff f α|) (fun α => |hermiteCoeff g α|)
          simp_rw [sq_abs] at hcs
          have hbf' := bessel_hermite_aux (multiIdxDeg n m) hf hbf
          have hbg' := bessel_hermite_aux (multiIdxDeg n m) hg hbg
          have h1 : |∑ α ∈ multiIdxDeg n m, hermiteCoeff f α * hermiteCoeff g α| ≤
              ∑ α ∈ multiIdxDeg n m, |hermiteCoeff f α| * |hermiteCoeff g α| := by
            calc |∑ α ∈ multiIdxDeg n m, hermiteCoeff f α * hermiteCoeff g α|
                ≤ ∑ α ∈ multiIdxDeg n m, |hermiteCoeff f α * hermiteCoeff g α| := Finset.abs_sum_le_sum_abs _ _
              _ = _ := Finset.sum_congr rfl fun α _ => abs_mul _ _
          have hsq : (∑ α ∈ multiIdxDeg n m, |hermiteCoeff f α| * |hermiteCoeff g α|) ^ 2 ≤
              (∫ x, f x ^ 2 ∂(gaussPi n)) * (∫ x, g x ^ 2 ∂(gaussPi n)) :=
            le_trans hcs (mul_le_mul hbf' hbg' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (integral_nonneg fun _ => sq_nonneg _))
          have hsqrt : ∑ α ∈ multiIdxDeg n m, |hermiteCoeff f α| * |hermiteCoeff g α| ≤
              Real.sqrt (∫ x, f x ^ 2 ∂(gaussPi n)) * Real.sqrt (∫ x, g x ^ 2 ∂(gaussPi n)) := by
            rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
            exact Real.le_sqrt_of_sq_le hsq
          exact le_trans h1 hsqrt
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  have hbound' : ∀ (n : ℕ), 0 < n → ∀ (f g : (Fin n → ℝ) → ℝ),
      Measurable f → Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |hermiteGameVal M q f g| ≤ vstar := hbound
  intro K hK
  have hK' : K < 1 / vstar := lt_of_lt_of_le hK hv_ge
  have hnot : ∀ K : ℝ, K < 1 / vstar → ¬ OMA.S_aist_real_grothendieck_constant.Works K := by
    intro K hK hWorks
    have hKv : K * vstar < 1 := by
      have := mul_lt_mul_of_pos_right hK hvstar
      rwa [div_mul_cancel₀ _ (ne_of_gt hvstar)] at this
    set Qmax := ∑ m ∈ Finset.range (M + 1), |q m|
    have hQmax_nn : 0 ≤ Qmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- Choose `n` large enough that `2 * (1 + Qmax) / n < (1 - K * vstar) / 2`
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (4 * (1 + Qmax) / (1 - K * vstar))
    have hn : 0 < n := by
      by_contra h0; push Not at h0; have : n = 0 := Nat.eq_zero_of_le_zero h0
      subst this; simp at hn_gt
      have : 0 < 4 * (1 + Qmax) / (1 - K * vstar) := div_pos (by linarith) (by linarith)
      linarith
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hgap_n : 2 * (1 + Qmax) / (n : ℝ) < (1 - K * vstar) / 2 := by
      rw [div_lt_iff₀ hnR]
      have h1 : 4 * (1 + Qmax) < (n : ℝ) * (1 - K * vstar) := by
        rwa [div_lt_iff₀ (show 0 < 1 - K * vstar by linarith)] at hn_gt
      linarith
    -- Choose `δ > 0` small enough that `2 * Qmax * δ < (1 - K * vstar) / 2`
    set δ : ℝ := (1 - K * vstar) / (4 * (Qmax + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have hgap_δ : 2 * Qmax * δ < (1 - K * vstar) / 2 := by
      have : 2 * Qmax * δ = (1 - K * vstar) * (Qmax / (2 * (Qmax + 1))) := by
        dsimp [δ]; field_simp; ring
      rw [this]
      have hq_lt : Qmax / (2 * (Qmax + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      nlinarith
    -- Cover the compact unit sphere `S = {v : Fin n → ℝ | ∑ r, v r ^ 2 = 1}` by finitely many balls of radius `δ / √n`
    set S : Set (Fin n → ℝ) := {v | ∑ r : Fin n, v r ^ 2 = 1}
    have hS_compact : IsCompact S := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hclosed : IsClosed S := isClosed_eq (by fun_prop) continuous_const
      have hsub : S ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
        intro v hv r _
        have hr2 : v r ^ 2 ≤ 1 := by
          calc v r ^ 2 ≤ ∑ j : Fin n, v j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
            _ = 1 := hv
        constructor <;> nlinarith [sq_nonneg (v r)]
      exact hbox.of_isClosed_subset hclosed hsub
    set ε : ℝ := δ / Real.sqrt n
    have hε : 0 < ε := div_pos hδ (Real.sqrt_pos.mpr hnR)
    obtain ⟨Tset, hTsetS, hTfin, hTcov0⟩ := hS_compact.elim_finite_subcover_image
      (c := fun v : Fin n → ℝ => Metric.ball v ε)
      (fun _ _ => Metric.isOpen_ball)
      (fun v hv => Set.mem_biUnion hv (Metric.mem_ball_self hε))
    let T : Finset (Fin n → ℝ) := hTfin.toFinset
    have hTS : ∀ w ∈ T, w ∈ S := fun w hw => hTsetS (hTfin.mem_toFinset.mp hw)
    have hTcov : S ⊆ ⋃ w ∈ T, Metric.ball w ε := by
      intro w hw
      have := hTcov0 hw; rw [Set.mem_iUnion₂] at this ⊢
      rcases this with ⟨u, hu, hwu⟩
      exact ⟨u, hTfin.mem_toFinset.mpr hu, hwu⟩
    -- Index `T` by `Fin N`
    have hT_nonempty : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hv0 : unitVec n hn 0 ∈ S := unitVec_normSq hn 0
      have := hTcov hv0; simp [hemp] at this
    set N := T.card
    let eT : Fin N ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let v : Fin N → Fin n → ℝ := fun i => (eT i).1
    have hv_unit : ∀ i : Fin N, ∑ r : Fin n, v i r ^ 2 = 1 := fun i => hTS (eT i).1 (eT i).2
    -- Disjoint measurable partition `E : Fin N → Set (Fin n → ℝ)`
    let rawE : Fin N → Set (Fin n → ℝ) := fun i => (unitVec n hn) ⁻¹' Metric.ball (v i) ε
    have hrawE_meas : ∀ i : Fin N, MeasurableSet (rawE i) := fun i =>
      (measurable_pi_lambda _ (measurable_unitVec_coord hn)) Metric.isOpen_ball.measurableSet
    let E : Fin N → Set (Fin n → ℝ) := fun i => rawE i \ ⋃ (j : Fin N) (_ : j < i), rawE j
    have hE_meas : ∀ i : Fin N, MeasurableSet (E i) := fun i =>
      (hrawE_meas i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ => hrawE_meas j)
    have hE_disj : ∀ i j : Fin N, i ≠ j → Disjoint (E i) (E j) := fun i j hij => by
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (Set.mem_biUnion hlt hxi.1)
      · exact hxi.2 (Set.mem_biUnion hgt hxj.1)
    have hE_cover : ∀ x : Fin n → ℝ, ∃ i : Fin N, x ∈ E i := fun x => by
      have hxS : unitVec n hn x ∈ S := unitVec_normSq hn x
      have hcov := hTcov hxS
      rw [Set.mem_iUnion₂] at hcov
      rcases hcov with ⟨w, hwT, hxw⟩
      have hex : ∃ i : Fin N, x ∈ rawE i := ⟨eT.symm ⟨w, hwT⟩, by simpa [rawE, v] using hxw⟩
      classical
      let k := Nat.find (show ∃ m : ℕ, ∃ h : m < N, x ∈ rawE ⟨m, h⟩ from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      obtain ⟨hkN, hkx⟩ := Nat.find_spec (show ∃ m : ℕ, ∃ h : m < N, x ∈ rawE ⟨m, h⟩ from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
      refine ⟨⟨k, hkN⟩, hkx, ?_⟩
      intro hmem; rw [Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨j, hjk, hjx⟩
      exact Nat.find_min _ hjk ⟨j.2, hjx⟩
    -- Define finite matrix `A i j = hermiteGameVal M q (1_{E_i}) (1_{E_j})`
    let indE : Fin N → (Fin n → ℝ) → ℝ := fun i => (E i).indicator 1
    have hindE_meas : ∀ i : Fin N, Measurable (indE i) := fun i =>
      measurable_const.indicator (hE_meas i)
    have hindE_bdd : ∀ i : Fin N, ∃ C, ∀ x, |indE i x| ≤ C := fun i =>
      ⟨1, fun x => by unfold indE; by_cases hx : x ∈ E i <;> simp [hx]⟩
    let A : Fin N → Fin N → ℝ := fun i j => hermiteGameVal M q (indE i) (indE j)
    -- Apply `Works K` to `(N, N, n, A, v, v)`
    obtain ⟨s, t, hs, ht, hWork_ineq⟩ := hWorks N N n A v v hv_unit hv_unit
    -- Upper bound RHS: `|∑ i j, A i j * s i * t j| ≤ vstar`
    have hRHS : |∑ i : Fin N, ∑ j : Fin N, A i j * s i * t j| ≤ vstar := by
      let fs : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin N, s i * indE i x
      let gt : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin N, t j * indE j x
      have hfs_meas : Measurable fs := Finset.measurable_sum _ fun i _ => measurable_const.mul (hindE_meas i)
      have hgt_meas : Measurable gt := Finset.measurable_sum _ fun j _ => measurable_const.mul (hindE_meas j)
      have hfs_bdd : ∀ x, |fs x| ≤ 1 := fun x => by
        obtain ⟨i₀, hi₀⟩ := hE_cover x
        have hsum : fs x = s i₀ := by
          dsimp [fs]
          rw [Finset.sum_eq_single i₀]
          · simp [indE, hi₀]
          · intro i _ hne
            have hnot : x ∉ E i := fun h => Set.disjoint_left.mp (hE_disj i i₀ hne) h hi₀
            simp [indE, hnot]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hsum]; rcases hs i₀ with h1 | h1 <;> simp [h1]
      have hgt_bdd : ∀ x, |gt x| ≤ 1 := fun x => by
        obtain ⟨j₀, hj₀⟩ := hE_cover x
        have hsum : gt x = t j₀ := by
          dsimp [gt]
          rw [Finset.sum_eq_single j₀]
          · simp [indE, hj₀]
          · intro j _ hne
            have hnot : x ∉ E j := fun h => Set.disjoint_left.mp (hE_disj j j₀ hne) h hj₀
            simp [indE, hnot]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        rw [hsum]; rcases ht j₀ with h1 | h1 <;> simp [h1]
      have heq_form : ∑ i : Fin N, ∑ j : Fin N, A i j * s i * t j = hermiteGameVal M q fs gt := by
        rw [hermiteGameVal_finset_sum Finset.univ Finset.univ q s t indE indE
          (fun i _ => hindE_meas i) (fun i _ => hindE_bdd i)
          (fun j _ => hindE_meas j) (fun j _ => hindE_bdd j)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp [A]; ring
      rw [heq_form]
      exact hbound' n hn fs gt hfs_meas hgt_meas hfs_bdd hgt_bdd
    -- Lower bound LHS: `∑ i j, A i j * ⟨v i, v j⟩ ≥ 1 - 2(1+Qmax)/n - 2*Qmax*δ`
    let utilde : Fin n → (Fin n → ℝ) → ℝ := fun r x => ∑ i : Fin N, v i r * indE i x
    have hutilde_meas : ∀ r : Fin n, Measurable (utilde r) := fun r =>
      Finset.measurable_sum _ fun i _ => measurable_const.mul (hindE_meas i)
    have hutilde_bdd : ∀ r : Fin n, ∀ x, |utilde r x| ≤ 1 := fun r x => by
      obtain ⟨i₀, hi₀⟩ := hE_cover x
      have hsum : utilde r x = v i₀ r := by
        dsimp [utilde]
        rw [Finset.sum_eq_single i₀]
        · simp [indE, hi₀]
        · intro i _ hne
          have hnot : x ∉ E i := fun h => Set.disjoint_left.mp (hE_disj i i₀ hne) h hi₀
          simp [indE, hnot]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [hsum]
      have hr2 : v i₀ r ^ 2 ≤ 1 := by
        calc v i₀ r ^ 2 ≤ ∑ j : Fin n, v i₀ j ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
          _ = 1 := hv_unit i₀
      nlinarith [sq_abs (v i₀ r), abs_nonneg (v i₀ r)]
    have hLHS_eq : ∑ i : Fin N, ∑ j : Fin N, A i j * (∑ r : Fin n, v i r * v j r) =
        ∑ r : Fin n, hermiteGameVal M q (utilde r) (utilde r) := by
      have h1 : ∀ r : Fin n, hermiteGameVal M q (utilde r) (utilde r) =
          ∑ i : Fin N, ∑ j : Fin N, v i r * v j r * A i j := fun r =>
        hermiteGameVal_finset_sum Finset.univ Finset.univ q (fun i => v i r) (fun j => v j r) indE indE
          (fun i _ => hindE_meas i) (fun i _ => hindE_bdd i)
          (fun j _ => hindE_meas j) (fun j _ => hindE_bdd j)
      simp_rw [h1]
      rw [Finset.sum_comm (f := fun r i => ∑ j : Fin N, v i r * v j r * A i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (f := fun r j => v i r * v j r * A i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    -- Pointwise L2 closeness `∑ r, (utilde r x - unitVec n hn x r)^2 ≤ δ^2`
    have hdiff_pt : ∀ x : Fin n → ℝ, ∑ r : Fin n, (utilde r x - unitVec n hn x r) ^ 2 ≤ δ ^ 2 := fun x => by
      obtain ⟨i₀, hi₀⟩ := hE_cover x
      have hcoord : ∀ r : Fin n, utilde r x = v i₀ r := fun r => by
        dsimp [utilde]
        rw [Finset.sum_eq_single i₀]
        · simp [indE, hi₀]
        · intro i _ hne
          have hnot : x ∉ E i := fun h => Set.disjoint_left.mp (hE_disj i i₀ hne) h hi₀
          simp [indE, hnot]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      simp_rw [hcoord]
      have hball : dist (unitVec n hn x) (v i₀) < ε := hi₀.1
      have hle_coord : ∀ r : Fin n, (v i₀ r - unitVec n hn x r) ^ 2 ≤ ε ^ 2 := fun r => by
        have h1 : |v i₀ r - unitVec n hn x r| ≤ ε := by
          have := dist_le_pi_dist (unitVec n hn x) (v i₀) r
          rw [Real.dist_eq, abs_sub_comm] at this
          exact le_trans this (le_of_lt hball)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc ∑ r : Fin n, (v i₀ r - unitVec n hn x r) ^ 2
          ≤ ∑ _r : Fin n, ε ^ 2 := Finset.sum_le_sum fun r _ => hle_coord r
        _ = (n : ℝ) * ε ^ 2 := by simp
        _ = δ ^ 2 := by dsimp [ε]; rw [div_pow, Real.sq_sqrt (le_of_lt hnR)]; field_simp
    -- Compare `∑ r, hermiteGameVal M q (utilde r) (utilde r)` with `∑ r, hermiteGameVal M q (u r) (u r)`
    have hdiff_game : |∑ r : Fin n, hermiteGameVal M q (utilde r) (utilde r) -
        ∑ r : Fin n, hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => unitVec n hn x r)| ≤
        2 * Qmax * δ := by
      have hsplit : ∀ r : Fin n,
          hermiteGameVal M q (utilde r) (utilde r) -
            hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) =
          hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) +
          hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r) := fun r => by
        have h1 : hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) =
            hermiteGameVal M q (utilde r) (utilde r) -
            hermiteGameVal M q (fun x => unitVec n hn x r) (utilde r) := by
          have := hermiteGameVal_finset_sum (M := M) (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1)) q
            (fun b => if b = 0 then (1 : ℝ) else -1) (fun _ => (1 : ℝ))
            (fun b => if b = 0 then utilde r else fun x => unitVec n hn x r) (fun _ => utilde r)
            (fun b _ => by fin_cases b <;> [exact hutilde_meas r; exact measurable_unitVec_coord hn r])
            (fun b _ => by fin_cases b <;> [exact ⟨1, hutilde_bdd r⟩; exact ⟨1, fun x => unitVec_abs_le_one hn x r⟩])
            (fun _ _ => hutilde_meas r) (fun _ _ => ⟨1, hutilde_bdd r⟩)
          simp only [Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            one_mul, neg_mul] at this
          simpa only [← sub_eq_add_neg] using this
        have h2 : hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r) =
            hermiteGameVal M q (fun x => unitVec n hn x r) (utilde r) -
            hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => unitVec n hn x r) := by
          have := hermiteGameVal_finset_sum (M := M) (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 2)) q
            (fun _ => (1 : ℝ)) (fun b => if b = 0 then (1 : ℝ) else -1)
            (fun _ => fun x => unitVec n hn x r) (fun b => if b = 0 then utilde r else fun x => unitVec n hn x r)
            (fun _ _ => measurable_unitVec_coord hn r) (fun _ _ => ⟨1, fun x => unitVec_abs_le_one hn x r⟩)
            (fun b _ => by fin_cases b <;> [exact hutilde_meas r; exact measurable_unitVec_coord hn r])
            (fun b _ => by fin_cases b <;> [exact ⟨1, hutilde_bdd r⟩; exact ⟨1, fun x => unitVec_abs_le_one hn x r⟩])
          simp only [Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            one_mul, neg_mul] at this
          simpa only [← sub_eq_add_neg] using this
        linarith
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsplit]
      have hbd_each : ∀ r : Fin n,
          |hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) +
           hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r)| ≤
          Qmax * Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
            (Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n)) +
             Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n))) := fun r => by
        have hmeas_d : Measurable (fun x => utilde r x - unitVec n hn x r) :=
          (hutilde_meas r).sub (measurable_unitVec_coord hn r)
        have hbdd_d : ∀ x, |utilde r x - unitVec n hn x r| ≤ 2 := fun x => by
          calc |utilde r x - unitVec n hn x r|
              ≤ |utilde r x| + |unitVec n hn x r| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hutilde_bdd r x) (unitVec_abs_le_one hn x r)
            _ = 2 := by norm_num
        have h1 := abs_hermiteGameVal_le (M := M) q hmeas_d hbdd_d (hutilde_meas r) (hutilde_bdd r)
        have h2 := abs_hermiteGameVal_le (M := M) q (measurable_unitVec_coord hn r) (fun x => unitVec_abs_le_one hn x r)
          hmeas_d hbdd_d
        calc |hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) +
              hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r)|
            ≤ |hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r)| +
              |hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r)| := abs_add_le _ _
          _ ≤ Qmax * Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
                Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n)) +
              Qmax * Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n)) *
                Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) := add_le_add h1 h2
          _ = _ := by ring
      have hsum_d2 : ∑ r : Fin n, ∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n) ≤ δ ^ 2 := by
        have hint_d : ∀ r : Fin n, Integrable (fun x => (utilde r x - unitVec n hn x r) ^ 2) (gaussPi n) := fun r => by
          refine Integrable.mono' (integrable_const (4 : ℝ))
            (((hutilde_meas r).sub (measurable_unitVec_coord hn r)).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |utilde r x - unitVec n hn x r| ≤ 2 := by
            calc |utilde r x - unitVec n hn x r|
                ≤ |utilde r x| + |unitVec n hn x r| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hutilde_bdd r x) (unitVec_abs_le_one hn x r)
              _ = 2 := by norm_num
          nlinarith [abs_nonneg (utilde r x - unitVec n hn x r)]
        rw [← integral_finsetSum _ fun r _ => hint_d r]
        calc ∫ x, ∑ r : Fin n, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)
            ≤ ∫ _x : Fin n → ℝ, δ ^ 2 ∂(gaussPi n) :=
              integral_mono (integrable_finsetSum _ fun r _ => hint_d r) (integrable_const _) hdiff_pt
          _ = δ ^ 2 := by simp
      have hsum_u2 : ∑ r : Fin n, ∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n) = 1 := by
        have hint_u : ∀ r : Fin n, Integrable (fun x => unitVec n hn x r ^ 2) (gaussPi n) := fun r => by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            ((measurable_unitVec_coord hn r).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [unitVec_abs_le_one hn x r, abs_nonneg (unitVec n hn x r)]
        rw [← integral_finsetSum _ fun r _ => hint_u r]
        simp_rw [unitVec_normSq hn]; simp
      have hsum_ut2 : ∑ r : Fin n, ∫ x, utilde r x ^ 2 ∂(gaussPi n) = 1 := by
        have hint_ut : ∀ r : Fin n, Integrable (fun x => utilde r x ^ 2) (gaussPi n) := fun r => by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            ((hutilde_meas r).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [hutilde_bdd r x, abs_nonneg (utilde r x)]
        rw [← integral_finsetSum _ fun r _ => hint_ut r]
        have hut_norm : ∀ x, ∑ r : Fin n, utilde r x ^ 2 = 1 := fun x => by
          obtain ⟨i₀, hi₀⟩ := hE_cover x
          have hcoord : ∀ r : Fin n, utilde r x = v i₀ r := fun r => by
            dsimp [utilde]
            rw [Finset.sum_eq_single i₀]
            · simp [indE, hi₀]
            · intro i _ hne
              have hnot : x ∉ E i := fun h => Set.disjoint_left.mp (hE_disj i i₀ hne) h hi₀
              simp [indE, hnot]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
          simp_rw [hcoord]; exact hv_unit i₀
        simp_rw [hut_norm]; simp
      have hcs1 : ∑ r : Fin n,
          Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
          Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n)) ≤ δ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin n => Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)))
          (fun r : Fin n => Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n)))
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hcs
        rw [hsum_ut2, mul_one] at hcs
        have hle2 : (∑ r : Fin n, Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
            Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n))) ^ 2 ≤ δ ^ 2 := le_trans hcs hsum_d2
        nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) =>
          mul_nonneg (Real.sqrt_nonneg (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)))
            (Real.sqrt_nonneg (∫ x, utilde r x ^ 2 ∂(gaussPi n)))]
      have hcs2 : ∑ r : Fin n,
          Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
          Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n)) ≤ δ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin n => Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)))
          (fun r : Fin n => Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n)))
        simp_rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hcs
        rw [hsum_u2, mul_one] at hcs
        have hle2 : (∑ r : Fin n, Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
            Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n))) ^ 2 ≤ δ ^ 2 := le_trans hcs hsum_d2
        nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) =>
          mul_nonneg (Real.sqrt_nonneg (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)))
            (Real.sqrt_nonneg (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n)))]
      calc |∑ r : Fin n, (hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) +
              hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r))|
          ≤ ∑ r : Fin n, |hermiteGameVal M q (fun x => utilde r x - unitVec n hn x r) (utilde r) +
              hermiteGameVal M q (fun x => unitVec n hn x r) (fun x => utilde r x - unitVec n hn x r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin n, Qmax * Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
              (Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n)) +
               Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n))) :=
            Finset.sum_le_sum fun r _ => hbd_each r
        _ = Qmax * ((∑ r : Fin n, Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
                Real.sqrt (∫ x, utilde r x ^ 2 ∂(gaussPi n))) +
              (∑ r : Fin n, Real.sqrt (∫ x, (utilde r x - unitVec n hn x r) ^ 2 ∂(gaussPi n)) *
                Real.sqrt (∫ x, unitVec n hn x r ^ 2 ∂(gaussPi n)))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ Qmax * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) hQmax_nn
        _ = 2 * Qmax * δ := by ring
    have hsdp := sdp_unitVec_ge_aux hn hM q hq1
    have hLHS_ge : 1 - 2 * (1 + Qmax) / (n : ℝ) - 2 * Qmax * δ ≤
        |∑ i : Fin N, ∑ j : Fin N, A i j * (∑ r : Fin n, v i r * v j r)| := by
      rw [hLHS_eq]
      have h1 : 1 - 2 * (1 + Qmax) / (n : ℝ) - 2 * Qmax * δ ≤
          ∑ r : Fin n, hermiteGameVal M q (utilde r) (utilde r) := by
        have := (abs_sub_le_iff.mp hdiff_game).2
        linarith
      exact le_trans h1 (le_abs_self _)
    have hK_nn : 0 ≤ K := by
      obtain ⟨s1, t1, hs1, ht1, hineq1⟩ := hWorks 1 1 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
        (fun _ => by simp) (fun _ => by simp)
      simp only [Fin.sum_univ_one, one_mul, abs_one] at hineq1
      have hst : |s1 0 * t1 0| = 1 := by
        rcases hs1 0 with h1 | h1 <;> rcases ht1 0 with h2 | h2 <;> simp [h1, h2]
      rw [hst, mul_one] at hineq1; linarith
    have hfinal : 1 - 2 * (1 + Qmax) / (n : ℝ) - 2 * Qmax * δ ≤ K * vstar :=
      le_trans hLHS_ge (le_trans hWork_ineq (mul_le_mul_of_nonneg_left hRHS hK_nn))
    linarith
  exact hnot K hK'

end
end

theorem main : H1 → H2 → type_of% @OMA.S_aist_real_grothendieck_constant.main := by
  intro h1 h2
  exact ⟨upper_of_H1 h1, lower_of_H2 h2⟩

end OMA.R_aist_real_grothendieck_constant_R2
