import OMAStatements.S_mo_445349

open OMA.S_mo_445349
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace OMA.P_mo_445349

private lemma sigma_pos {n k : ℕ} (hkn : k ≤ n) {l : Fin n → ℝ}
    (hl : ∀ i, 0 < l i) : 0 < sigma k l := by
  unfold sigma
  apply Finset.sum_pos
  · intro s _
    exact Finset.prod_pos (fun i _ => hl i)
  · exact Finset.powersetCard_nonempty.mpr (by simpa using hkn)

private lemma gamma_of_positive {n k : ℕ} (hkn : k ≤ n) {l : Fin n → ℝ}
    (hl : ∀ i, 0 < l i) : l ∈ gamma n k := by
  let C : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hC : Convex ℝ C := convex_pi (fun _ _ => convex_Ioi _)
  have hone : (fun _ : Fin n => (1 : ℝ)) ∈ C := by
    intro i _
    exact (zero_lt_one : (0 : ℝ) < 1)
  have hsub : C ⊆ {z | 0 < sigma k z} := by
    intro z hz
    exact sigma_pos hkn (fun i => hz i (Set.mem_univ i))
  exact hC.isPreconnected.subset_connectedComponentIn hone hsub (fun i _ => hl i)

private lemma sigma_const (n k : ℕ) (a : ℝ) :
    sigma k (fun _ : Fin n => a) = (n.choose k : ℝ) * a ^ k := by
  unfold sigma
  calc
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, a) =
        ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, a ^ k := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

private noncomputable def constantEigenvalue (n : ℕ) (c : ℝ) : ℝ :=
  (1 / 2) / metricScale n c

private lemma scale_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < metricScale n c :=
  Real.rpow_pos_of_pos hc _

private lemma eigenvalue_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < constantEigenvalue n c :=
  div_pos (by norm_num) (scale_pos n hc)

private lemma schouten_const {n : ℕ} (p : Sphere n) (a b : Tangent p) (c : ℝ) :
    schouten (fun _ => c) p a b = inner ℝ a b / 2 := by
  simp only [schouten, fderiv_fun_const, fderiv_zero, Pi.zero_apply, zero_apply,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.opNorm_zero, zero_pow two_ne_zero, zero_mul, mul_zero,
    sub_zero, add_zero]

private lemma solves_const {n k : ℕ} (hkn : k ≤ n) {c : ℝ} (hc : 0 < c) :
    Solves (n := n) k (fun _ => sigma k (fun _ : Fin n => constantEigenvalue n c))
      (fun _ => c) := by
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, ?_⟩
  intro p
  have hp : (p : Ambient n) ≠ 0 := by
    have hnorm := mem_sphere_zero_iff_norm.mp p.property
    intro hz
    simp [hz] at hnorm
  let : Fact (Module.finrank ℝ (Ambient n) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hp
  refine ⟨b, fun _ => constantEigenvalue n c, ?_,
    gamma_of_positive hkn (fun _ => eigenvalue_pos n hc), rfl⟩
  intro i j
  have hscale : metricScale n c * constantEigenvalue n c = 1 / 2 := by
    unfold constantEigenvalue
    exact mul_div_cancel₀ _ (scale_pos n hc).ne'
  change schouten (fun _ => c) p (b i) (b j) =
    metricScale n c * constantEigenvalue n c * inner ℝ (b i) (b j)
  rw [schouten_const, hscale]
  simp only [div_eq_mul_inv, one_mul, mul_comm]

private lemma curvature_decreases {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    sigma k (fun _ : Fin n => constantEigenvalue n 2) <
      sigma k (fun _ : Fin n => constantEigenvalue n 1) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hscale : metricScale n 1 < metricScale n 2 := by
    have hpow : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (4 / ((n : ℝ) - 2)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_pos (by norm_num) (sub_pos.mpr hn'))
    simpa [metricScale] using hpow
  have heigen : constantEigenvalue n 2 < constantEigenvalue n 1 :=
    div_lt_div_of_pos_left (by norm_num) (scale_pos n zero_lt_one) hscale
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  simp only [sigma_const]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ heigen (eigenvalue_pos n (by norm_num)).le (by omega)) hchoose

theorem no_kernel (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (μ : Measure (Sphere n)) : ¬ HasKernel k μ := by
  rintro ⟨G, hG⟩
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : Ambient n))).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  let x : Sphere n := ⟨p, hp⟩
  let a := sigma k (fun _ : Fin n => constantEigenvalue n 1)
  let b := sigma k (fun _ : Fin n => constantEigenvalue n 2)
  let A := ∫ y, G x y ∂μ
  have ha : 0 < a := sigma_pos hkn (fun _ => eigenvalue_pos n zero_lt_one)
  have hba : b < a := curvature_decreases hn hk hkn
  have h1 : (1 : ℝ) = A * a := by
    simpa only [integral_mul_const] using
      (hG (fun _ => a) (fun _ => 1) (solves_const hkn zero_lt_one) x).2
  have h2 : (2 : ℝ) = A * b := by
    simpa only [integral_mul_const] using
      (hG (fun _ => b) (fun _ => 2) (solves_const hkn (by norm_num)) x).2
  have hA : 0 < A := pos_of_mul_pos_left (h1 ▸ zero_lt_one) ha.le
  have h := mul_lt_mul_of_pos_left hba hA
  rw [← h1, ← h2] at h
  norm_num at h

end OMA.P_mo_445349

theorem OMA.solution : type_of% @OMA.S_mo_445349.main :=
  OMA.P_mo_445349.no_kernel
