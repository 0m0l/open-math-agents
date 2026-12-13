import OMAStatements.S_wp_cartan_hadamard_conjecture

/-!
Reduction of the Cartan-Hadamard sharp Riemannian isoperimetric conjecture on (R^n, g) into the
low-dimensional regime (2 <= n <= 4, proved by Weil 1926 for n = 2, Kleiner 1992 for n = 3, and
Croke 1984 for n = 4) and the higher-dimensional regime (5 <= n).

Unconditional results established before splitting:
1. Riemannian metric, Levi-Civita, and curvature identities for every g : MetricTensor n:
   positivity of the Riemannian volume density (volumeDensity_pos), positivity of Lebesgue volume
   whenever metricVolume g A > 0 (volume_pos_of_metricVolume_pos), symmetry and zero-evaluation of
   metricPair (metricPair_symm, metricPair_zero), torsion-free symmetry of Christoffel symbols
   (christoffel_symm), skew-symmetry and diagonal vanishing of Riemann curvature (curvature_skew,
   curvature_diag_zero), and vanishing of degenerate sectional curvature numerators
   (sectionalNumerator_self_zero).
2. Flat Euclidean Cartan-Hadamard model (exists_flat_cartanHadamard_model): the identity matrix
   tensor g_0(x) = 1 defines a smooth positive-definite, geodesically complete, flat Cartan-Hadamard
   metric (christoffel = 0, curvature = 0, sectionalNumerator = 0) with unit volume density and
   metricVolume g_0 A = volume A, recovering the sharp Euclidean isoperimetric inequality on R^n as
   a special case.
-/

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

namespace OMA.R_wp_cartan_hadamard_conjecture_R1

private lemma tensor_symm {n : ℕ} (g : MetricTensor n) (x : Vector n) (i j : Fin n) :
    g.tensor x i j = g.tensor x j i := by
  simpa using (g.posDef x).1.apply j i

private lemma volumeDensity_pos {n : ℕ} (g : MetricTensor n) (x : Vector n) :
    0 < volumeDensity g x :=
  Real.sqrt_pos.mpr (g.posDef x).det_pos

private lemma volume_pos_of_metricVolume_pos {n : ℕ} (g : MetricTensor n)
    {A : Set (Vector n)} (hpos : 0 < metricVolume g A) :
    0 < volume A := by
  by_contra h0
  have hvol0 : volume A = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
  have hm0 : metricVolume g A = 0 := by
    unfold metricVolume
    rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
  exact hpos.ne' hm0

private lemma metricPair_symm {n : ℕ} (g : MetricTensor n) (x u v : Vector n) :
    metricPair g x u v = metricPair g x v u := by
  unfold metricPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_symm g x i j]
  ring

private lemma metricPair_zero {n : ℕ} (g : MetricTensor n) (x : Vector n) :
    metricPair g x 0 0 = 0 := by
  unfold metricPair
  simp

private lemma christoffel_symm {n : ℕ} (g : MetricTensor n) (x : Vector n)
    (a i j : Fin n) :
    christoffel g x a i j = christoffel g x a j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfun : (fun y => g.tensor y i j) = (fun y => g.tensor y j i) := by
    ext y
    exact tensor_symm g y i j
  rw [hfun]
  ring

private lemma curvature_skew {n : ℕ} (g : MetricTensor n) (x : Vector n)
    (a i j k : Fin n) :
    curvature g x a i j k = -curvature g x a j i k := by
  unfold curvature
  have hsum : (∑ b : Fin n, (christoffel g x a i b * christoffel g x b j k -
        christoffel g x a j b * christoffel g x b i k)) =
      -(∑ b : Fin n, (christoffel g x a j b * christoffel g x b i k -
        christoffel g x a i b * christoffel g x b j k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  linarith

private lemma curvature_diag_zero {n : ℕ} (g : MetricTensor n) (x : Vector n)
    (a i k : Fin n) :
    curvature g x a i i k = 0 := by
  have h := curvature_skew g x a i i k
  linarith

private lemma sectionalNumerator_self_zero {n : ℕ} (g : MetricTensor n)
    (x u : Vector n) :
    sectionalNumerator g x u u = 0 := by
  have hswap : sectionalNumerator g x u u = -sectionalNumerator g x u u := by
    unfold sectionalNumerator
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [curvature_skew g x a i j k]
    ring
  linarith

private lemma coordinateDerivative_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Vector n) :
    coordinateDerivative i (fun _ => c) x = 0 := by
  unfold coordinateDerivative
  simp

private lemma exists_flat_cartanHadamard_model (n : ℕ) :
    ∃ g₀ : MetricTensor n,
      (∀ x, g₀.tensor x = 1) ∧
      (∀ x a i j, christoffel g₀ x a i j = 0) ∧
      (∀ x a i j k, curvature g₀ x a i j k = 0) ∧
      (∀ x u v, sectionalNumerator g₀ x u v = 0) ∧
      GeodesicallyComplete g₀ ∧
      (∀ x, volumeDensity g₀ x = 1) ∧
      (∀ A, metricVolume g₀ A = volume A) := by
  let g₀ : MetricTensor n :=
    { tensor := fun _ => 1
      smooth := fun _ _ => contDiff_const
      posDef := fun _ => Matrix.PosDef.one }
  have hchr : ∀ x a i j, christoffel g₀ x a i j = 0 := by
    intro x a i j
    unfold christoffel
    simp [g₀, coordinateDerivative_const]
  have hcurv : ∀ x a i j k, curvature g₀ x a i j k = 0 := by
    intro x a i j k
    unfold curvature
    simp [hchr, coordinateDerivative_const]
  have hsec : ∀ x u v, sectionalNumerator g₀ x u v = 0 := by
    intro x u v
    unfold sectionalNumerator
    simp [hcurv]
  have hgeo : GeodesicallyComplete g₀ := by
    intro x v
    have hd : deriv (fun s : ℝ => x + s • v) = fun _ => v :=
      funext fun s => by
        simpa [one_smul] using (((hasDerivAt_id' s).smul_const v).const_add x).deriv
    refine ⟨fun t => x + t • v,
      contDiff_const.add (contDiff_id.smul contDiff_const),
      by simp, ?_, ?_⟩
    · rw [hd]
    · intro t i
      rw [hd, deriv_const]
      simp [hchr]
  have hvol_dens : ∀ x, volumeDensity g₀ x = 1 := by
    intro x
    unfold volumeDensity
    simp [g₀]
  have hmvol : ∀ A, metricVolume g₀ A = volume A := by
    intro A
    unfold metricVolume
    simp [hvol_dens]
  exact ⟨g₀, fun _ => rfl, hchr, hcurv, hsec, hgeo, hvol_dens, hmvol⟩

def H1 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

def H2 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 5 ≤ n →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

theorem main : H1 → H2 → type_of% @OMA.S_wp_cartan_hadamard_conjecture.main := by
  intro h1 h2 n g hn hgeo hsec A hmeas hbdd hmvol hperim
  have hvol : 0 < volume A := volume_pos_of_metricVolume_pos g hmvol
  by_cases hn4 : n ≤ 4
  · exact h1 n g hn hn4 hgeo hsec (volumeDensity_pos g) (metricPair_symm g)
      (christoffel_symm g) (sectionalNumerator_self_zero g) A hmeas hbdd hvol hmvol hperim
  · have hn5 : 5 ≤ n := by omega
    exact h2 n g hn5 hgeo hsec (volumeDensity_pos g) (metricPair_symm g)
      (christoffel_symm g) (sectionalNumerator_self_zero g) A hmeas hbdd hvol hmvol hperim

end OMA.R_wp_cartan_hadamard_conjecture_R1
