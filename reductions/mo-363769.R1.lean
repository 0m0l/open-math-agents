import OMAStatements.S_mo_363769

namespace OMA.R_mo_363769_R1

open scoped ContDiff ComplexOrder Topology
open MeasureTheory OMA.S_mo_363769

/-- Nonvanishing: some positive multiple of the canonical bundle has a nonzero section. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (n m : ℕ) (e : Charts X n m), ComplexAtlas e →
  ∀ w h : Potentials n m, Kahler e w → CanonicalWeights e h → Nef e w h → ZeroTopIntegral e h →
  ∃ p : ℕ, 0 < p ∧ ∃ G : Fin m → Cn n → ℂ,
    (∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧ ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      G i z = G j (e j ((e i).symm z)) *
        LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) ∧
    ∃ i, ∃ z ∈ (e i).target, G i z ≠ 0

/-- Rigidity in Kodaira dimension zero. The canonical class need not be nef here. `K k` says that
the Kodaira dimension is at least `k`. If a nef class `a` differs from the canonical class by an
effective divisor (the zeros of a section `s` with pointwise norm `N`), then `a` is numerically
trivial. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (n m : ℕ) (e : Charts X n m),
  let K := fun k : ℕ => ∃ q : ℕ, 0 < q ∧ ∃ S : Fin (k + 1) → Fin m → Cn n → ℂ,
    (∀ l i, ContDiffOn ℂ ω (S l i) (e i).target ∧
      ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
        S l i z = S l j (e j ((e i).symm z)) *
          LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ q) ∧
    ∃ i, ∃ z ∈ (e i).target, S 0 i z ≠ 0 ∧
      LinearIndependent ℂ fun l : Fin k => fderiv ℂ (fun y => S l.succ i y / S 0 i y) z
  ComplexAtlas e → ∀ w h a : Potentials n m, Kahler e w → CanonicalWeights e h →
  Nef e w a → (∀ i, ContDiffOn ℝ ∞ (a i) (e i).target) →
  (∃ (s : Fin m → Cn n → ℂ) (N : X → ℝ), (∃ x, N x ≠ 0) ∧
    ∀ i, ContDiffOn ℂ ω (s i) (e i).target ∧ ∀ z ∈ (e i).target,
      N ((e i).symm z) = ‖s i z‖ * Real.exp (Real.pi * (a i z - h i z))) →
  K 0 → ¬ K 1 →
  ∃ u : X → ℝ, Smooth e u ∧
    ∀ i, ∀ z ∈ (e i).target, levi (a i) z + levi (u ∘ (e i).symm) z = 0

/-- Descent to the fibres of the Iitaka fibration. `K e k` says that the Kodaira dimension is at
least `k`. Suppose that `H2` holds in all dimensions `d < n`. If the canonical bundle is nef and
the Kodaira dimension is at least one, then it is at least the numerical dimension. -/
def H3 : Prop :=
  let K := fun {X : Type} [TopologicalSpace X] {n m : ℕ} (e : Charts X n m) (k : ℕ) =>
    ∃ q : ℕ, 0 < q ∧ ∃ S : Fin (k + 1) → Fin m → Cn n → ℂ,
      (∀ l i, ContDiffOn ℂ ω (S l i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          S l i z = S l j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ q) ∧
      ∃ i, ∃ z ∈ (e i).target, S 0 i z ≠ 0 ∧
        LinearIndependent ℂ fun l : Fin k => fderiv ℂ (fun y => S l.succ i y / S 0 i y) z
  ∀ n : ℕ,
  (∀ d < n, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (m : ℕ) (e : Charts X d m), ComplexAtlas e →
    ∀ w h a : Potentials d m, Kahler e w → CanonicalWeights e h →
    Nef e w a → (∀ i, ContDiffOn ℝ ∞ (a i) (e i).target) →
    (∃ (s : Fin m → Cn d → ℂ) (N : X → ℝ), (∃ x, N x ≠ 0) ∧
      ∀ i, ContDiffOn ℂ ω (s i) (e i).target ∧ ∀ z ∈ (e i).target,
        N ((e i).symm z) = ‖s i z‖ * Real.exp (Real.pi * (a i z - h i z))) →
    K e 0 → ¬ K e 1 → ∃ u : X → ℝ, Smooth e u ∧
      ∀ i, ∀ z ∈ (e i).target, levi (a i) z + levi (u ∘ (e i).symm) z = 0) →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (m : ℕ) (e : Charts X n m), ComplexAtlas e →
  ∀ w h : Potentials n m, Kahler e w → CanonicalWeights e h → Nef e w h → K e 1 →
  ∃ k : ℕ, K e k ∧ ∃ ρ : Fin m → X → ℝ,
    (∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source) ∧
    (∀ x, ∑ i, ρ i x = 1) ∧
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∑ i, (∫ z in (e i).target,
      ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re) ≤ C * ε ^ (n - k)

/-- Kawamata: if the Kodaira dimension is at least the numerical dimension, then the canonical
bundle is semiample. -/
def H4 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (n m : ℕ) (e : Charts X n m), ComplexAtlas e →
  ∀ w h : Potentials n m, Kahler e w → CanonicalWeights e h → Nef e w h →
  ∀ k : ℕ,
    (∃ q : ℕ, 0 < q ∧ ∃ S : Fin (k + 1) → Fin m → Cn n → ℂ,
      (∀ l i, ContDiffOn ℂ ω (S l i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          S l i z = S l j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ q) ∧
      ∃ i, ∃ z ∈ (e i).target, S 0 i z ≠ 0 ∧
        LinearIndependent ℂ fun l : Fin k => fderiv ℂ (fun y => S l.succ i y / S 0 i y) z) →
    (∃ ρ : Fin m → X → ℝ,
      (∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source) ∧
      (∀ x, ∑ i, ρ i x = 1) ∧
      ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∑ i, (∫ z in (e i).target,
          ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re) ≤ C * ε ^ (n - k)) →
  ∀ x : X, ∃ p : ℕ, 0 < p ∧ ∃ G : Fin m → Cn n → ℂ,
    (∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧ ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      G i z = G j (e j ((e i).symm z)) *
        LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) ∧
    ∀ i, x ∈ (e i).source → G i (e i x) ≠ 0


/-- The sesquilinear Levi form of a real bilinear form. -/
lemma exists_sesq {n : ℕ} (B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) :
    ∃ S : Cn n →ₗ[ℂ] Cn n →ₗ⋆[ℂ] ℂ, ∀ a b, S a b =
      (((B a b + B (Complex.I • a) (Complex.I • b) : ℝ) : ℂ) +
        Complex.I * ((B a (Complex.I • b) - B (Complex.I • a) b : ℝ) : ℂ)) / 4 := by
  have hc : ∀ (c : ℂ) (a : Cn n), c • a = c.re • a + c.im • (Complex.I • a) := by
    intro c a
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  have hIc : ∀ (c : ℂ) (a : Cn n), Complex.I • (c • a) = c.re • (Complex.I • a) - c.im • a := by
    intro c a
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    linear_combination (c.im : ℂ) * a i * Complex.I_mul_I
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b =>
      (((B a b + B (Complex.I • a) (Complex.I • b) : ℝ) : ℂ) +
        Complex.I * ((B a (Complex.I • b) - B (Complex.I • a) b : ℝ) : ℂ)) / 4) ?_ ?_ ?_ ?_, ?_⟩
  · intro a a' b
    simp only [smul_add, map_add, ContinuousLinearMap.add_apply]
    push_cast
    ring
  · intro c a b
    simp only [hIc, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hc c a]
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination (-(c.im : ℂ) * ((B a (Complex.I • b) : ℝ) - (B (Complex.I • a) b : ℝ) : ℂ) / 4) * Complex.I_mul_I
  · intro a b b'
    simp only [smul_add, map_add, ContinuousLinearMap.add_apply]
    push_cast
    ring
  · intro c a b
    simp only [hIc, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hc c b]
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have : (starRingEnd ℂ) c = (c.re : ℂ) - c.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [this]
    push_cast
    linear_combination ((c.im : ℂ) * ((B a (Complex.I • b) : ℝ) - (B (Complex.I • a) b : ℝ) : ℂ) / 4) * Complex.I_mul_I
  · intro a b
    rfl

lemma I_smul_single {n : ℕ} (i : Fin n) :
    Complex.I • (Pi.single i 1 : Cn n) = Pi.single i Complex.I := by
  rw [← Pi.single_smul]
  simp

/-- The Levi matrix computes the sesquilinear Levi form. -/
lemma sesq_eq_sum {n : ℕ} (u : Cn n → ℝ) (z a b : Cn n) :
    (((fderiv ℝ (fderiv ℝ u) z a b + fderiv ℝ (fderiv ℝ u) z (Complex.I • a) (Complex.I • b) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (fderiv ℝ u) z a (Complex.I • b) -
          fderiv ℝ (fderiv ℝ u) z (Complex.I • a) b : ℝ) : ℂ)) / 4 =
      ∑ i, ∑ j, a i * levi u z i j * (starRingEnd ℂ) (b j) := by
  obtain ⟨S, hS⟩ := exists_sesq (fderiv ℝ (fderiv ℝ u) z)
  rw [← hS]
  have ha : a = ∑ i, a i • (Pi.single i 1 : Cn n) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  have hb : b = ∑ i, b i • (Pi.single i 1 : Cn n) := by
    conv_lhs => rw [← Finset.univ_sum_single b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]
    simp
  conv_lhs => rw [ha, hb]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS]
  simp only [I_smul_single, levi, Matrix.of_apply]
  ring

lemma levi_congr {n : ℕ} {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) : levi u z = levi v z := by
  have : fderiv ℝ (fderiv ℝ u) z = fderiv ℝ (fderiv ℝ v) z := h.fderiv.fderiv_eq
  simp only [levi, this]

lemma hess_add {n : ℕ} {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) :
    fderiv ℝ (fderiv ℝ (u + v)) z = fderiv ℝ (fderiv ℝ u) z + fderiv ℝ (fderiv ℝ v) z := by
  have h1 : fderiv ℝ (u + v) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hy'
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [h1.fderiv_eq]
  exact fderiv_add ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

lemma levi_add {n : ℕ} {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) : levi (u + v) z = levi u z + levi v z := by
  ext i j
  simp only [levi, hess_add hu hv, Matrix.of_apply, Matrix.add_apply, ContinuousLinearMap.add_apply]
  push_cast
  ring

lemma hess_smul {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (c : ℝ) (hu : ContDiffAt ℝ 2 u z) :
    fderiv ℝ (fderiv ℝ (c • u)) z = c • fderiv ℝ (fderiv ℝ u) z := by
  have h1 : fderiv ℝ (c • u) =ᶠ[𝓝 z] c • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by norm_num)) c
  rw [h1.fderiv_eq]
  exact fderiv_const_smul ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) c

lemma levi_smul {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (c : ℝ) (hu : ContDiffAt ℝ 2 u z) :
    levi (c • u) z = c • levi u z := by
  ext i j
  simp only [levi, hess_smul c hu, Matrix.of_apply, Matrix.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

lemma levi_const {n : ℕ} (c : ℝ) (z : Cn n) : levi (fun _ => c) z = 0 := by
  ext i j
  simp [levi]

/-- Second derivative of a composition with a holomorphic map. -/
lemma hess_comp {n N : ℕ} {φ : Cn N → ℝ} {t : Cn n → Cn N} {z : Cn n}
    (hφ : ContDiffAt ℝ 2 φ (t z)) (ht : ContDiffAt ℂ 2 t z) (a b : Cn n) :
    fderiv ℝ (fderiv ℝ (φ ∘ t)) z a b =
      fderiv ℝ (fderiv ℝ φ) (t z) (fderiv ℂ t z a) (fderiv ℂ t z b) +
        fderiv ℝ φ (t z) (fderiv ℂ (fderiv ℂ t) z a b) := by
  have htc : ContinuousAt t z := ht.continuousAt
  have h1 : fderiv ℝ (φ ∘ t) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ φ (t y)).comp ((fderiv ℂ t y).restrictScalars ℝ) := by
    filter_upwards [htc.eventually (hφ.eventually (by simp)), ht.eventually (by simp)] with y hy hy'
    have hd : HasFDerivAt t (fderiv ℂ t y) y := (hy'.differentiableAt (by norm_num)).hasFDerivAt
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hd.restrictScalars ℝ)).fderiv
  rw [h1.fderiv_eq]
  have hd : HasFDerivAt t (fderiv ℂ t z) z := (ht.differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (fun y => fderiv ℝ φ (t y))
      ((fderiv ℝ (fderiv ℝ φ) (t z)).comp ((fderiv ℂ t z).restrictScalars ℝ)) z := by
    have := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact this.comp z (hd.restrictScalars ℝ)
  have hD : HasFDerivAt (fun y => (fderiv ℂ t y).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ (Cn n) (Cn N) ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ t) z).restrictScalars ℝ)) z := by
    have h2 : HasFDerivAt (fderiv ℂ t) (fderiv ℂ (fderiv ℂ t) z) z :=
      ((ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact (ContinuousLinearMap.restrictScalarsL ℂ (Cn n) (Cn N) ℝ ℝ).hasFDerivAt.comp z
      (h2.restrictScalars ℝ)
  have := (hc.clm_comp hD).fderiv
  rw [this]
  simp [add_comm]

/-- Complex Hessian terms cancel in the Levi form. -/
lemma sesq_comp {n N : ℕ} {φ : Cn N → ℝ} {t : Cn n → Cn N} {z : Cn n}
    (hφ : ContDiffAt ℝ 2 φ (t z)) (ht : ContDiffAt ℂ 2 t z) (a b : Cn n) :
    (fderiv ℝ (fderiv ℝ (φ ∘ t)) z a b +
        fderiv ℝ (fderiv ℝ (φ ∘ t)) z (Complex.I • a) (Complex.I • b) =
      fderiv ℝ (fderiv ℝ φ) (t z) (fderiv ℂ t z a) (fderiv ℂ t z b) +
        fderiv ℝ (fderiv ℝ φ) (t z) (Complex.I • fderiv ℂ t z a) (Complex.I • fderiv ℂ t z b)) ∧
    (fderiv ℝ (fderiv ℝ (φ ∘ t)) z a (Complex.I • b) -
        fderiv ℝ (fderiv ℝ (φ ∘ t)) z (Complex.I • a) b =
      fderiv ℝ (fderiv ℝ φ) (t z) (fderiv ℂ t z a) (Complex.I • fderiv ℂ t z b) -
        fderiv ℝ (fderiv ℝ φ) (t z) (Complex.I • fderiv ℂ t z a) (fderiv ℂ t z b)) := by
  simp only [hess_comp hφ ht, map_smul, ContinuousLinearMap.smul_apply]
  constructor
  · have : Complex.I • Complex.I • fderiv ℂ (fderiv ℂ t) z a b = -fderiv ℂ (fderiv ℂ t) z a b := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [this, map_neg]
    ring
  · ring

/-- Transformation rule of the Levi matrix under holomorphic maps. -/
lemma levi_comp {n N : ℕ} {φ : Cn N → ℝ} {t : Cn n → Cn N} {z : Cn n}
    (hφ : ContDiffAt ℝ 2 φ (t z)) (ht : ContDiffAt ℂ 2 t z) :
    levi (φ ∘ t) z =
      (LinearMap.toMatrix' (fderiv ℂ t z).toLinearMap).transpose * levi φ (t z) *
        (LinearMap.toMatrix' (fderiv ℂ t z).toLinearMap).transpose.conjTranspose := by
  ext i j
  have h1 := sesq_eq_sum (φ ∘ t) z (Pi.single i 1) (Pi.single j 1)
  have h2 := sesq_eq_sum φ (t z) (fderiv ℂ t z (Pi.single i 1)) (fderiv ℂ t z (Pi.single j 1))
  rw [(sesq_comp hφ ht _ _).1, (sesq_comp hφ ht _ _).2, h2] at h1
  have h3 : ∑ i', ∑ j', (Pi.single i 1 : Cn n) i' * levi (φ ∘ t) z i' j' *
      (starRingEnd ℂ) ((Pi.single j 1 : Cn n) j') = levi (φ ∘ t) z i j := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [h3] at h1
  rw [← h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    LinearMap.toMatrix'_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma det_levi_comp {n : ℕ} {φ : Cn n → ℝ} {t : Cn n → Cn n} {z : Cn n}
    (hφ : ContDiffAt ℝ 2 φ (t z)) (ht : ContDiffAt ℂ 2 t z) :
    (levi (φ ∘ t) z).det =
      (Complex.normSq (LinearMap.det (fderiv ℂ t z).toLinearMap) : ℂ) * (levi φ (t z)).det := by
  rw [levi_comp hφ ht, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_transpose, LinearMap.det_toMatrix', ← Complex.mul_conj]
  simp only [RCLike.star_def]
  ring

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by decide

lemma hess_symm {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (a b : Cn n) :
    fderiv ℝ (fderiv ℝ u) z a b = fderiv ℝ (fderiv ℝ u) z b a :=
  (hu.isSymmSndFDerivAt (by simp)).eq a b

lemma levi_isHermitian {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    (levi u z).IsHermitian := by
  ext i j
  simp only [levi, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_div₀, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hess_symm hu (Pi.single j 1) (Pi.single i 1),
    hess_symm hu (Pi.single j Complex.I) (Pi.single i Complex.I),
    hess_symm hu (Pi.single j 1) (Pi.single i Complex.I),
    hess_symm hu (Pi.single j Complex.I) (Pi.single i 1)]
  have : (starRingEnd ℂ) 4 = 4 := by
    simpa using Complex.conj_ofReal 4
  rw [this]
  push_cast
  ring

/-- Semipositivity of the Levi matrix in terms of the real Hessian. -/
lemma levi_posSemidef {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (h : ∀ a : Cn n, 0 ≤ fderiv ℝ (fderiv ℝ u) z a a +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • a) (Complex.I • a)) :
    (levi u z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (levi_isHermitian hu) fun x => ?_
  have h1 := sesq_eq_sum u z (star x) (star x)
  have h2 : star x ⬝ᵥ (levi u z).mulVec x =
      ∑ i, ∑ j, (star x) i * levi u z i j * (starRingEnd ℂ) ((star x) j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  rw [h2, ← h1, hess_symm hu (star x) (Complex.I • star x), sub_self]
  have := h (star x)
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have h4 : (0 : ℂ) ≤ ((fderiv ℝ (fderiv ℝ u) z (star x) (star x) +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • star x) (Complex.I • star x)) / 4 : ℝ) := by
    exact_mod_cast div_nonneg this (by norm_num)
  simpa using h4

lemma exists_normSq_bilin (N : ℕ) : ∃ L : Cn N →L[ℝ] Cn N →L[ℝ] ℝ, ∀ a b,
    L a b = 2 * ∑ k, ((a k).re * (b k).re + (a k).im * (b k).im) := by
  let L0 : Cn N →ₗ[ℝ] Cn N →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b => 2 * ∑ k, ((a k).re * (b k).re + (a k).im * (b k).im))
    (by
      intro a a' b
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
      ring)
    (by
      intro c a b
      rw [smul_eq_mul, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring)
    (by
      intro a b b'
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
      ring)
    (by
      intro c a b
      rw [smul_eq_mul, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring)
  exact ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Cn N) (F' := ℝ)).toLinearMap ∘ₗ L0),
    fun a b => rfl⟩

lemma contDiff_normSqSum (N : ℕ) : ContDiff ℝ ∞ (fun w : Cn N => ∑ k, Complex.normSq (w k)) := by
  refine ContDiff.sum fun k _ => ?_
  simp only [Complex.normSq_apply]
  have h1 : ContDiff ℝ ∞ (fun w : Cn N => (w k).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have h2 : ContDiff ℝ ∞ (fun w : Cn N => (w k).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  exact (h1.mul h1).add (h2.mul h2)

lemma normSqSum_pos {N : ℕ} {w : Cn N} (hw : w ≠ 0) : 0 < ∑ k, Complex.normSq (w k) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ _, Complex.normSq_pos.mpr hk⟩

lemma contDiffAt_logNormSq {N : ℕ} (c : ℝ) {w : Cn N} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Cn N => c * Real.log (∑ k, Complex.normSq (w k))) w :=
  contDiffAt_const.mul ((contDiff_normSqSum N).contDiffAt.log (normSqSum_pos hw).ne')

/-- Cauchy-Schwarz: the logarithm of a Hermitian norm is plurisubharmonic. -/
lemma levi_logNormSq {N : ℕ} {c : ℝ} (hc : 0 ≤ c) {w : Cn N} (hw : w ≠ 0) :
    (levi (fun w : Cn N => c * Real.log (∑ k, Complex.normSq (w k))) w).PosSemidef := by
  refine levi_posSemidef ((contDiffAt_logNormSq c hw).of_le two_le_infty) fun a => ?_
  obtain ⟨L, hL⟩ := exists_normSq_bilin N
  have hsymm : ∀ a b, L a b = L b a := by
    intro a b
    rw [hL, hL]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hN : ∀ w : Cn N, ∑ k, Complex.normSq (w k) = L w w / 2 := by
    intro w
    rw [hL]
    simp only [Complex.normSq_apply]
    ring
  have hdN : ∀ w : Cn N, HasFDerivAt (fun w : Cn N => ∑ k, Complex.normSq (w k)) (L w) w := by
    intro w
    have h1 : HasFDerivAt (fun w : Cn N => L w w) (L w + L.flip w) w := by
      have := (L.hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)
      exact this.congr_fderiv (by ext b; simp)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    have h3 : (1 / 2 : ℝ) • (L w + L.flip w) = L w := by
      ext b
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm b w]
      ring
    rw [h3] at h2
    have h4 : (fun w : Cn N => ∑ k, Complex.normSq (w k)) = fun y => 1 / 2 * L y y := by
      funext y
      rw [hN]
      ring
    rw [h4]
    exact h2
  have hd1 : ∀ w : Cn N, w ≠ 0 →
      HasFDerivAt (fun w : Cn N => c * Real.log (∑ k, Complex.normSq (w k)))
        ((c * (∑ k, Complex.normSq (w k))⁻¹) • L w) w := by
    intro w hw
    have := ((hdN w).log (normSqSum_pos hw).ne').const_mul c
    rwa [smul_smul] at this
  have hev : fderiv ℝ (fun w : Cn N => c * Real.log (∑ k, Complex.normSq (w k))) =ᶠ[𝓝 w]
      fun w => (c * (∑ k, Complex.normSq (w k))⁻¹) • L w := by
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    exact (hd1 y hy).fderiv
  have hpos := normSqSum_pos hw
  have hd2 : HasFDerivAt (fun w : Cn N => (c * (∑ k, Complex.normSq (w k))⁻¹) • L w)
      ((c * (∑ k, Complex.normSq (w k))⁻¹) • L +
        (c • (-((∑ k, Complex.normSq (w k)) ^ 2)⁻¹) • L w).smulRight (L w)) w := by
    have h1 : HasFDerivAt (fun w : Cn N => c * (∑ k, Complex.normSq (w k))⁻¹)
        (c • (-((∑ k, Complex.normSq (w k)) ^ 2)⁻¹) • L w) w :=
      ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt w (hdN w)).const_mul c
    exact h1.smul L.hasFDerivAt
  rw [hev.fderiv_eq, hd2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  set S := ∑ k, Complex.normSq (w k) with hS
  -- Cauchy-Schwarz
  have hI : L (Complex.I • a) (Complex.I • a) = L a a := by
    rw [hL, hL]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  have hCS : (L w a) ^ 2 + (L w (Complex.I • a)) ^ 2 ≤ 2 * S * L a a := by
    have e1 : L w a = 2 * (∑ k, (starRingEnd ℂ) (w k) * a k).re := by
      rw [hL, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have e2 : L w (Complex.I • a) = -(2 * (∑ k, (starRingEnd ℂ) (w k) * a k).im) := by
      rw [hL, Complex.im_sum, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
      ring
    have e3 : L a a = 2 * ∑ k, Complex.normSq (a k) := by
      rw [hN]
      ring
    have e4 : ‖∑ k, (starRingEnd ℂ) (w k) * a k‖ ^ 2 ≤ S * ∑ k, Complex.normSq (a k) := by
      have h1 : ‖∑ k, (starRingEnd ℂ) (w k) * a k‖ ≤ ∑ k, ‖w k‖ * ‖a k‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖w k‖) (fun k => ‖a k‖)
      simp only [hS, Complex.normSq_eq_norm_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e4
    rw [e1, e2, e3]
    nlinarith
  rw [hI]
  have h5 : c * S⁻¹ * L a a + c * (-(S ^ 2)⁻¹ * L w a) * L w a +
      (c * S⁻¹ * L a a + c * (-(S ^ 2)⁻¹ * L w (Complex.I • a)) * L w (Complex.I • a)) =
      c * (S ^ 2)⁻¹ * (2 * S * L a a - ((L w a) ^ 2 + (L w (Complex.I • a)) ^ 2)) := by
    field_simp
    ring
  rw [h5]
  exact mul_nonneg (mul_nonneg hc (by positivity)) (by linarith)


lemma integral_fderiv_zero {n : ℕ} {F : Cn n → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (v : Cn n) : Integrable (fun x => fderiv ℝ F x v) ∧ ∫ x, fderiv ℝ F x v = 0 := by
  have h1 : Continuous (fun x => fderiv ℝ F x v) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport (fun x => fderiv ℝ F x v) := hc.fderiv_apply (𝕜 := ℝ) v
  have h3 : Integrable (fun x => fderiv ℝ F x v) := h1.integrable_of_hasCompactSupport h2
  refine ⟨h3, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℂ)
    (f := fun _ : Cn n => (1 : ℂ)) (g := F) (v := v) (by simp) (by simpa using h3)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc) (by simp)
    (fun x _ => hF.differentiable (by simp) x)
  simpa using this

/-- Terms with a repeated symmetric derivative cancel in an alternating sum. -/
lemma alt_sum_zero {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → Fin n → ℂ)
    (hT : ∀ i j k, T i j k = T j i k) (w : Fin (n + 1) → Fin n → ℂ) (k : Fin n) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (T (σ 0) (σ k.succ) k * ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j) = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap 0 k.succ) ?_ ?_ ?_ ?_
  · intro σ _
    have h0 : (σ * Equiv.swap 0 k.succ) 0 = σ k.succ := by simp
    have hk : (σ * Equiv.swap 0 k.succ) k.succ = σ 0 := by simp
    have hj : ∏ j ∈ Finset.univ.erase k, w ((σ * Equiv.swap 0 k.succ) j.succ) j =
        ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have : Equiv.swap 0 k.succ j.succ = j.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
          (fun h => Finset.ne_of_mem_erase hj (Fin.succ_injective _ h))
      simp [this]
    have hs : ((Equiv.Perm.sign (σ * Equiv.swap 0 k.succ) : ℤ) : ℂ) =
        -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero k).symm]
      simp
    rw [h0, hk, hj, hs, hT (σ k.succ) (σ 0)]
    ring
  · intro σ _ _ h
    have h1 : Equiv.swap (0 : Fin (n + 1)) k.succ = 1 := by simpa using h
    have h2 : Equiv.swap (0 : Fin (n + 1)) k.succ 0 = 0 := by rw [h1]; rfl
    rw [Equiv.swap_apply_left] at h2
    exact Fin.succ_ne_zero k h2
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    simp [mul_assoc]

/-- Local Stokes formula: the Monge-Ampere mass of a compactly supported function is zero. -/
lemma integral_det_levi_zero {n : ℕ} {u : Cn (n + 1) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : ∫ x, (levi u x).det = 0 := by
  let x0 : Fin (n + 1) → Cn (n + 1) := fun j => Pi.single j 1
  let y0 : Fin (n + 1) → Cn (n + 1) := fun j => Pi.single j Complex.I
  obtain ⟨D, hD⟩ : ∃ D : Fin (n + 1) → (Cn (n + 1) →L[ℝ] ℂ) →L[ℝ] ℂ,
      ∀ i A, D i A = (A (x0 i) - Complex.I * A (y0 i)) / 2 := by
    refine ⟨fun i => (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (x0 i) -
      Complex.I • ContinuousLinearMap.apply ℝ ℂ (y0 i)), fun i A => ?_⟩
    simp
    ring
  have hDs : ∀ i (c : ℂ) (A : Cn (n + 1) →L[ℝ] ℂ), D i (c • A) = c * D i A := by
    intro i c A
    rw [hD, hD]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → Cn (n + 1) → ℂ, ∀ j x, v j x =
      ((fderiv ℝ u x (x0 j) : ℝ) + Complex.I * (fderiv ℝ u x (y0 j) : ℝ)) / 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hdu : ∀ a : Cn (n + 1), ContDiff ℝ ∞ (fun x => fderiv ℝ u x a) := fun a =>
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdu' : ∀ a : Cn (n + 1), ContDiff ℝ ∞ (fun x => ((fderiv ℝ u x a : ℝ) : ℂ)) := fun a =>
    Complex.ofRealCLM.contDiff.comp (hdu a)
  have hvs : ∀ j, ContDiff ℝ ∞ (v j) := by
    intro j
    have : v j = fun x => ((fderiv ℝ u x (x0 j) : ℝ) + Complex.I * (fderiv ℝ u x (y0 j) : ℝ)) / 2 :=
      funext (hv j)
    rw [this]
    exact ((hdu' _).add (contDiff_const.mul (hdu' _))).div_const _
  obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → Fin (n + 1) → Cn (n + 1) → ℂ,
      ∀ i j x, w i j x = D i (fderiv ℝ (v j) x) := ⟨_, fun _ _ _ => rfl⟩
  have hws : ∀ i j, ContDiff ℝ ∞ (w i j) := by
    intro i j
    have : w i j = fun x => D i (fderiv ℝ (v j) x) := funext (hw i j)
    rw [this]
    exact (D i).contDiff.comp ((hvs j).fderiv_right (m := ∞) (by simp))
  -- the Levi matrix
  have hL : ∀ x i j, levi u x i j = w i j x := by
    intro x i j
    have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    have h3 : ∀ a : Cn (n + 1), HasFDerivAt (fun x => ((fderiv ℝ u x a : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ a).comp
          (fderiv ℝ (fderiv ℝ u) x))) x := by
      intro a
      exact Complex.ofRealCLM.hasFDerivAt.comp x
        ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x h2)
    have h4 : HasFDerivAt (v j) ((1 / 2 : ℂ) • ((Complex.ofRealCLM.comp
        ((ContinuousLinearMap.apply ℝ ℝ (x0 j)).comp (fderiv ℝ (fderiv ℝ u) x))) +
        Complex.I • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (y0 j)).comp (fderiv ℝ (fderiv ℝ u) x))))) x := by
      have h5 := ((h3 (x0 j)).add ((h3 (y0 j)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
      refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp only [hv, Pi.add_apply]
      ring
    rw [hw, h4.fderiv, hD]
    simp only [levi, Matrix.of_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    push_cast
    linear_combination ((1 / 4 : ℂ) *
      (fderiv ℝ (fderiv ℝ u) x (Pi.single i Complex.I) (Pi.single j Complex.I) : ℝ)) *
        Complex.I_mul_I
  have hsymm : ∀ i i' j x, D i (fderiv ℝ (w i' j) x) = D i' (fderiv ℝ (w i j) x) := by
    have h1 : ∀ i j x a, fderiv ℝ (w i j) x a = D i (fderiv ℝ (fderiv ℝ (v j)) x a) := by
      intro i j x a
      have : w i j = fun x => D i (fderiv ℝ (v j) x) := funext (hw i j)
      rw [this]
      have h2 : HasFDerivAt (fderiv ℝ (v j)) (fderiv ℝ (fderiv ℝ (v j)) x) x :=
        (((hvs j).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have h3 := ((D i).hasFDerivAt.comp x h2).fderiv
      have h4 : fderiv ℝ (fun x => D i (fderiv ℝ (v j) x)) x =
        (D i).comp (fderiv ℝ (fderiv ℝ (v j)) x) := h3
      rw [h4]
      rfl
    intro i i' j x
    have hs : ∀ a b, fderiv ℝ (fderiv ℝ (v j)) x a b = fderiv ℝ (fderiv ℝ (v j)) x b a :=
      fun a b => (((hvs j).contDiffAt (x := x)).isSymmSndFDerivAt
        (by simpa using (by decide : (2 : WithTop ℕ∞) ≤ ∞))).eq a b
    rw [hD, hD, h1, h1, h1, h1, hD, hD, hD, hD, hs (x0 i') (x0 i), hs (x0 i') (y0 i),
      hs (y0 i') (x0 i), hs (y0 i') (y0 i)]
    ring
  obtain ⟨F, hF⟩ : ∃ F : Equiv.Perm (Fin (n + 1)) → Cn (n + 1) → ℂ, ∀ σ x, F σ x =
      v 0 x * ∏ j : Fin n, w (σ j.succ) j.succ x := ⟨_, fun _ _ => rfl⟩
  have hFe : ∀ σ, F σ = fun x => v 0 x * ∏ j : Fin n, w (σ j.succ) j.succ x :=
    fun σ => funext (hF σ)
  have hFs : ∀ σ, ContDiff ℝ ∞ (F σ) := by
    intro σ
    rw [hFe]
    exact (hvs 0).mul (contDiff_prod fun j _ => hws _ _)
  have hvc : HasCompactSupport (v 0) := by
    have h1 : HasCompactSupport (fderiv ℝ u) := hc.fderiv (𝕜 := ℝ)
    refine h1.mono' ?_
    refine Function.support_subset_iff'.mpr fun x hx => ?_
    have : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hv, this]
    simp
  have hFc : ∀ σ, HasCompactSupport (F σ) := by
    intro σ
    rw [hFe]
    exact hvc.mul_right
  have hdF : ∀ σ x, D (σ 0) (fderiv ℝ (F σ) x) =
      w (σ 0) 0 x * ∏ j : Fin n, w (σ j.succ) j.succ x +
        v 0 x * ∑ k : Fin n, D (σ 0) (fderiv ℝ (w (σ k.succ) k.succ) x) *
          ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j.succ x := by
    intro σ x
    have h1 : HasFDerivAt (v 0) (fderiv ℝ (v 0) x) x :=
      ((hvs 0).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => ∏ j : Fin n, w (σ j.succ) j.succ x)
        (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, w (σ j.succ) j.succ x) •
          fderiv ℝ (w (σ k.succ) k.succ) x) x :=
      HasFDerivAt.finsetProd fun k _ =>
        ((hws (σ k.succ) k.succ).differentiable (by simp) x).hasFDerivAt
    rw [hFe, (h1.fun_mul h2).fderiv, map_add, hDs, hDs, map_sum, hw (σ 0) 0]
    simp only [hDs]
    rw [add_comm, mul_comm (D (σ 0) _)]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have key : ∀ x, (levi u x).det =
      ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        D (σ 0) (fderiv ℝ (F σ) x) := by
    intro x
    rw [Matrix.det_apply']
    simp only [hdF, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (v 0 x * ∑ k : Fin n, D (σ 0) (fderiv ℝ (w (σ k.succ) k.succ) x) *
          ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j.succ x) = 0 := by
      have h2 : ∀ k : Fin n, ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (D (σ 0) (fderiv ℝ (w (σ k.succ) k.succ) x) *
            ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j.succ x) = 0 := fun k =>
        alt_sum_zero (fun i i' k => D i (fderiv ℝ (w i' k.succ) x))
          (fun i i' k => hsymm i i' k.succ x) (fun i j => w i j.succ x) k
      calc _ = v 0 x * ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (D (σ 0) (fderiv ℝ (w (σ k.succ) k.succ) x) *
                ∏ j ∈ Finset.univ.erase k, w (σ j.succ) j.succ x) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = 0 := by simp [h2]
    rw [h1, add_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [hL]
  have hint : ∀ i σ, Integrable (fun x => D i (fderiv ℝ (F σ) x)) ∧
      ∫ x, D i (fderiv ℝ (F σ) x) = 0 := by
    intro i σ
    have h1 := integral_fderiv_zero ((hFs σ).of_le (by simp)) (hFc σ) (x0 i)
    have h2 := integral_fderiv_zero ((hFs σ).of_le (by simp)) (hFc σ) (y0 i)
    simp only [hD]
    refine ⟨(h1.1.sub (h2.1.const_mul _)).div_const _, ?_⟩
    rw [integral_div, integral_sub h1.1 (h2.1.const_mul _), integral_const_mul, h1.2, h2.2]
    simp
  simp only [key]
  rw [integral_finsetSum _ fun σ _ => (hint (σ 0) σ).1.const_mul _]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_const_mul, (hint (σ 0) σ).2, mul_zero]

lemma levi_sub {n : ℕ} {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) : levi (u - v) z = levi u z - levi v z := by
  have h1 : u - v = u + (-1 : ℝ) • v := by
    ext x
    simp [sub_eq_add_neg]
  have h2 : ContDiffAt ℝ 2 ((-1 : ℝ) • v) z := contDiffAt_const.smul hv
  rw [h1, levi_add hu h2, levi_smul _ hv, neg_one_smul, sub_eq_add_neg]

lemma continuousOn_levi {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {u : Cn n → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (levi u) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) U := h1.continuousOn_fderiv_of_isOpen hU (by simp)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have h3 : ∀ a b : Cn n, ContinuousOn (fun z => fderiv ℝ (fderiv ℝ u) z a b) U := fun a b =>
    (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  simp only [levi, Matrix.of_apply]
  exact ((Complex.continuous_ofReal.comp_continuousOn ((h3 _ _).add (h3 _ _))).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((h3 _ _).sub (h3 _ _))))).div_const _

lemma continuousOn_det_levi {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {u : Cn n → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (fun z => (levi u z).det.re) U :=
  Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_det).comp_continuousOn (continuousOn_levi hU hu))

lemma integrable_det_levi {n : ℕ} {u : Cn (n + 1) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (fun x => (levi u x).det) := by
  have h1 : Continuous (fun x => (levi u x).det) := by
    have := continuousOn_levi isOpen_univ hu.contDiffOn
    exact (continuousOn_univ.1 this).matrix_det
  refine h1.integrable_of_hasCompactSupport (hc.mono' ?_)
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  have : u =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [levi_congr this, levi_const, Matrix.det_zero]

/-- Local Stokes formula on an open set for a compactly supported change of the potential. -/
lemma local_stokes {n : ℕ} {U : Set (Cn (n + 1))} (hU : IsOpen U) {g φ : Cn (n + 1) → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    ∫ z in U, ((levi (g + φ) z).det.re - (levi g z).det.re) = 0 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hc.isCompact hU hs
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (Cn (n + 1))) (n := (⊤ : ℕ∞)) (isClosed_tsupport φ) hKL
  have hχs : tsupport χ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hχ0 x h)) hL.isClosed
  have hχd : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let G : Cn (n + 1) → ℝ := fun z => χ z * g z
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχd.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hz))
    · have : G =ᶠ[𝓝 z] fun _ => 0 := by
        have h1 : z ∉ tsupport χ := fun h => hz (hLU (hχs h))
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with y hy
        simp [G, hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGc : HasCompactSupport G := HasCompactSupport.intro hL fun x hx => by simp [G, hχ0 x hx]
  have hGφ : HasCompactSupport (G + φ) := hGc.add hc
  have h1 : ∀ z, z ∈ tsupport φ → (levi (g + φ) z).det.re - (levi g z).det.re =
      (levi (G + φ) z).det.re - (levi G z).det.re := by
    intro z hzK
    have : G =ᶠ[𝓝 z] g := by
      have := hχ1.filter_mono (nhds_le_nhdsSet hzK)
      filter_upwards [this] with y hy
      simp [G, hy]
    rw [levi_congr this, levi_congr (this.add (Filter.EventuallyEq.refl _ φ))]
  have h0 : ∀ (H : Cn (n + 1) → ℝ) z, z ∉ tsupport φ →
      (levi (H + φ) z).det.re - (levi H z).det.re = 0 := by
    intro H z hzK
    have h0 := notMem_tsupport_iff_eventuallyEq.mp hzK
    have e1 : H + φ =ᶠ[𝓝 z] H := by
      filter_upwards [h0] with y hy
      simp [hy]
    rw [levi_congr e1, sub_self]
  have h2 : ∀ z, (levi (g + φ) z).det.re - (levi g z).det.re =
      (levi (G + φ) z).det.re - (levi G z).det.re := by
    intro z
    by_cases hz : z ∈ tsupport φ
    · exact h1 z hz
    · rw [h0 g z hz, h0 G z hz]
  simp only [h2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 G z fun h => hz (hs h)]
  have hGs : ContDiff ℝ ∞ (G + φ) := hG.add hφ
  have i1 := integrable_det_levi hGs hGφ
  have i2 := integrable_det_levi hG hGc
  have j1 : ∫ z, (levi (G + φ) z).det.re = 0 := by
    have := integral_re i1
    have h3 := integral_det_levi_zero hGs hGφ
    calc ∫ z, (levi (G + φ) z).det.re = (∫ z, (levi (G + φ) z).det).re := this
      _ = 0 := by rw [h3]; rfl
  have j2 : ∫ z, (levi G z).det.re = 0 := by
    have := integral_re i2
    have h3 := integral_det_levi_zero hG hGc
    calc ∫ z, (levi G z).det.re = (∫ z, (levi G z).det).re := this
      _ = 0 := by rw [h3]; rfl
  have k1 : Integrable fun z => (levi (G + φ) z).det.re := i1.re
  have k2 : Integrable fun z => (levi G z).det.re := i2.re
  rw [integral_sub k1 k2, j1, j2, sub_zero]

/-- Integrability in a chart of a continuous function vanishing off a closed subset of `X`. -/
lemma integrableOn_chart {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
    (e : OpenPartialHomeomorph X (Cn n)) {K : Set X} (hK : IsClosed K) (hKs : K ⊆ e.source)
    {F : Cn n → ℝ} (hF : ContinuousOn F e.target)
    (h0 : ∀ z ∈ e.target, e.symm z ∉ K → F z = 0) : IntegrableOn F e.target := by
  have hc : IsCompact (e '' K) := hK.isCompact.image_of_continuousOn (e.continuousOn.mono hKs)
  have hs : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  refine ((hF.mono hs).integrableOn_compact hc).of_forall_diff_eq_zero
    e.open_target.measurableSet ?_
  intro z hz
  exact h0 z hz.1 fun h => hz.2 ⟨e.symm z, h, e.right_inv hz.1⟩

lemma real_det_eq {n : ℕ} (A : Cn n →L[ℂ] Cn n) :
    (A.restrictScalars ℝ).det = Complex.normSq (LinearMap.det A.toLinearMap) := by
  have h1 : (A.restrictScalars ℝ).det = LinearMap.det (A.toLinearMap.restrictScalars ℝ) := rfl
  rw [h1, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  rfl

/-- Change of variables between two charts. -/
lemma chart_change {X : Type} [TopologicalSpace X] {n m : ℕ} (e : Charts X n m)
    (he : ComplexAtlas e) (i k : Fin m) {Fi Fk : Cn n → ℝ}
    (h : ∀ z ∈ (e i).target, (e i).symm z ∈ (e k).source →
      Fi z = Complex.normSq (LinearMap.det (fderiv ℂ (e k ∘ (e i).symm) z).toLinearMap) *
        Fk (e k ((e i).symm z)))
    (hi : ∀ z ∈ (e i).target, (e i).symm z ∉ (e k).source → Fi z = 0)
    (hk : ∀ z ∈ (e k).target, (e k).symm z ∉ (e i).source → Fk z = 0) :
    ∫ z in (e i).target, Fi z = ∫ z in (e k).target, Fk z := by
  have hSo : IsOpen ((e i).target ∩ (e i).symm ⁻¹' (e k).source) :=
    (e i).symm.isOpen_inter_preimage (e k).open_source
  have hT : (e k ∘ (e i).symm) '' ((e i).target ∩ (e i).symm ⁻¹' (e k).source) =
      (e k).target ∩ (e k).symm ⁻¹' (e i).source := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨(e k).map_source hz', ?_⟩
      simp only [Set.mem_preimage, Function.comp]
      rw [(e k).left_inv hz']
      exact (e i).map_target hz
    · rintro ⟨hw, hw'⟩
      refine ⟨e i ((e k).symm w), ⟨(e i).map_source hw', ?_⟩, ?_⟩
      · simp only [Set.mem_preimage]
        rw [(e i).left_inv hw']
        exact (e k).map_target hw
      · simp only [Function.comp]
        rw [(e i).left_inv hw', (e k).right_inv hw]
  have hinj : Set.InjOn (e k ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' (e k).source) := by
    intro z hz z' hz' h
    have h1 := (e k).injOn hz.2 hz'.2 h
    exact (e i).symm.injOn hz.1 hz'.1 h1
  have hd : ∀ z ∈ (e i).target ∩ (e i).symm ⁻¹' (e k).source,
      HasFDerivWithinAt (e k ∘ (e i).symm)
        ((fderiv ℂ (e k ∘ (e i).symm) z).restrictScalars ℝ)
        ((e i).target ∩ (e i).symm ⁻¹' (e k).source) z := by
    intro z hz
    have h1 : ContDiffAt ℂ ω (e k ∘ (e i).symm) z := (he.2 i k).contDiffAt (hSo.mem_nhds hz)
    exact ((h1.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h1 : ∫ z in (e i).target, Fi z =
      ∫ z in (e i).target ∩ (e i).symm ⁻¹' (e k).source, Fi z :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (e i).open_target.measurableSet
      Set.inter_subset_left fun z hz => hi z hz.1 fun h => hz.2 ⟨hz.1, h⟩
  have h2 : ∫ z in (e k).target, Fk z =
      ∫ z in (e k).target ∩ (e k).symm ⁻¹' (e i).source, Fk z :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (e k).open_target.measurableSet
      Set.inter_subset_left fun z hz => hk z hz.1 fun h => hz.2 ⟨hz.1, h⟩
  rw [h1, h2, ← hT, integral_image_eq_integral_abs_det_fderiv_smul volume hSo.measurableSet hd hinj]
  refine setIntegral_congr_fun hSo.measurableSet fun z hz => ?_
  simp only [real_det_eq, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul, Function.comp]
  exact h z hz.1 hz.2
lemma trans_contDiffAt {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target)
    (hz' : (e i).symm z ∈ (e j).source) : ContDiffAt ℂ ω (e j ∘ (e i).symm) z :=
  (he.2 i j).contDiffAt (((e i).symm.isOpen_inter_preimage (e j).open_source).mem_nhds ⟨hz, hz'⟩)

lemma trans_contDiffAt_real {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target)
    (hz' : (e i).symm z ∈ (e j).source) : ContDiffAt ℝ ∞ (e j ∘ (e i).symm) z :=
  ((trans_contDiffAt he hz hz').restrict_scalars ℝ).of_le le_top

/-- Nearby points stay in the overlap of two charts. -/
lemma eventually_overlap {X : Type} [TopologicalSpace X] {n m : ℕ} (e : Charts X n m)
    {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target) (hz' : (e i).symm z ∈ (e j).source) :
    ∀ᶠ y in 𝓝 z, y ∈ (e i).target ∧ (e i).symm y ∈ (e j).source :=
  ((e i).symm.isOpen_inter_preimage (e j).open_source).mem_nhds ⟨hz, hz'⟩

lemma levi_system {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {g : Potentials n m} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target) (hz' : (e i).symm z ∈ (e j).source) :
    levi (g i) z = levi (g j ∘ (e j ∘ (e i).symm)) z := by
  have h1 : ContDiffAt ℝ ∞ (g i) z := (hg i).contDiffAt ((e i).open_target.mem_nhds hz)
  have h2 : ContDiffAt ℝ ∞ (g j) ((e j ∘ (e i).symm) z) :=
    (hg j).contDiffAt ((e j).open_target.mem_nhds ((e j).map_source hz'))
  have h3 : ContDiffAt ℝ ∞ (g j ∘ (e j ∘ (e i).symm)) z :=
    h2.comp z (trans_contDiffAt_real he hz hz')
  have h4 := hgt i z hz j hz'
  rw [levi_sub (h1.of_le two_le_infty) (h3.of_le two_le_infty)] at h4
  exact sub_eq_zero.mp h4

lemma det_levi_system {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {g : Potentials n m} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target) (hz' : (e i).symm z ∈ (e j).source) :
    (levi (g i) z).det =
      (Complex.normSq (LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap) : ℂ) *
        (levi (g j) (e j ((e i).symm z))).det := by
  have h2 : ContDiffAt ℝ ∞ (g j) ((e j ∘ (e i).symm) z) :=
    (hg j).contDiffAt ((e j).open_target.mem_nhds ((e j).map_source hz'))
  rw [levi_system he hg hgt hz hz', det_levi_comp (h2.of_le two_le_infty)
    ((trans_contDiffAt he hz hz').of_le le_top)]
  rfl

/-- Adding a global smooth function preserves the compatibility of potentials. -/
lemma system_add {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {g : Potentials n m} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    {ψ : X → ℝ} (hψ : Smooth e ψ) :
    (∀ i, ContDiffOn ℝ ∞ (g i + ψ ∘ (e i).symm) (e i).target) ∧
    (∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi ((g i + ψ ∘ (e i).symm) - (g j + ψ ∘ (e j).symm) ∘ e j ∘ (e i).symm) z = 0) := by
  refine ⟨fun i => (hg i).add (hψ i), fun i z hz j hz' => ?_⟩
  have h : (g i + ψ ∘ (e i).symm) - (g j + ψ ∘ (e j).symm) ∘ e j ∘ (e i).symm =ᶠ[𝓝 z]
      g i - g j ∘ e j ∘ (e i).symm := by
    filter_upwards [eventually_overlap e hz hz'] with y hy
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp]
    rw [(e j).left_inv hy.2]
    ring
  rw [levi_congr h]
  exact hgt i z hz j hz'

lemma integrableOn_density {X : Type} [TopologicalSpace X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (i : Fin m) {c : Cn n → ℝ} (hc : ContinuousOn c (e i).target) :
    IntegrableOn (fun z => ρ i ((e i).symm z) * c z) (e i).target := by
  refine integrableOn_chart (e i) (isClosed_tsupport (ρ i)) (hρ i).2.2
    (((hρ i).1.comp_continuousOn (e i).continuousOn_symm).mul hc) fun z hz h => ?_
  rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

/-- Stokes formula for a change of the potentials supported in one chart. -/
lemma stokes_bump {X : Type} [TopologicalSpace X] [CompactSpace X] {n m : ℕ}
    {e : Charts X (n + 1) m} (he : ComplexAtlas e) {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (hρ1 : ∀ x, ∑ i, ρ i x = 1) {g : Potentials (n + 1) m}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    (k : Fin m) {ψ : X → ℝ} (hψ : Smooth e ψ) (hψs : tsupport ψ ⊆ (e k).source) :
    ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i + ψ ∘ (e i).symm) z).det.re =
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i) z).det.re := by
  obtain ⟨hg', hgt'⟩ := system_add hg hgt hψ
  have hzero : ∀ i, ∀ z ∈ (e i).target, (e i).symm z ∉ tsupport ψ →
      (levi (g i + ψ ∘ (e i).symm) z).det.re - (levi (g i) z).det.re = 0 := by
    intro i z hz hz'
    have h1 : ∀ᶠ y in 𝓝 z, ψ ((e i).symm y) = 0 :=
      ((e i).continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.mp hz')
    have h2 : g i + ψ ∘ (e i).symm =ᶠ[𝓝 z] g i := by
      filter_upwards [h1] with y hy
      simp [hy]
    rw [levi_congr h2, sub_self]
  have hΔ : ∀ i, (∫ z in (e i).target, ρ i ((e i).symm z) *
        (levi (g i + ψ ∘ (e i).symm) z).det.re) -
      ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i) z).det.re =
      ∫ z in (e k).target, ρ i ((e k).symm z) *
        ((levi (g k + ψ ∘ (e k).symm) z).det.re - (levi (g k) z).det.re) := by
    intro i
    rw [← integral_sub
      (integrableOn_density hρ i (continuousOn_det_levi (e i).open_target (hg' i)))
      (integrableOn_density hρ i (continuousOn_det_levi (e i).open_target (hg i)))]
    simp only [← mul_sub]
    refine chart_change e he i k ?_ ?_ ?_
    · intro z hz hz'
      have h1 := det_levi_system he hg' hgt' hz hz'
      have h2 := det_levi_system he hg hgt hz hz'
      rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, (e k).left_inv hz']
      ring
    · intro z hz hz'
      rw [hzero i z hz fun h => hz' (hψs h), mul_zero]
    · intro z hz hz'
      rw [image_eq_zero_of_notMem_tsupport fun h => hz' ((hρ i).2.2 h), zero_mul]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [hΔ]
  have hcont : ContinuousOn (fun z => (levi (g k + ψ ∘ (e k).symm) z).det.re -
      (levi (g k) z).det.re) (e k).target :=
    (continuousOn_det_levi (e k).open_target (hg' k)).sub
      (continuousOn_det_levi (e k).open_target (hg k))
  rw [← integral_finsetSum _ fun i _ => ?_]
  swap
  · refine integrableOn_chart (e k) (isClosed_tsupport ψ) hψs
      (((hρ i).1.comp_continuousOn (e k).continuousOn_symm).mul hcont) fun z hz h => ?_
    rw [hzero k z hz h, mul_zero]
  simp only [← Finset.sum_mul, hρ1, one_mul]
  -- the local formula in the chart `k`
  let φ : Cn (n + 1) → ℝ := (e k).target.indicator (ψ ∘ (e k).symm)
  have hKc : IsCompact (e k '' tsupport ψ) :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn ((e k).continuousOn.mono hψs)
  have hKs : e k '' tsupport ψ ⊆ (e k).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e k).map_source (hψs hx)
  have hφ0 : ∀ z, z ∉ e k '' tsupport ψ → φ z = 0 := by
    intro z hz
    by_cases h : z ∈ (e k).target
    · have h1 : (e k).symm z ∉ tsupport ψ := fun h' => hz ⟨_, h', (e k).right_inv h⟩
      simp only [φ, Set.indicator_of_mem h, Function.comp]
      exact image_eq_zero_of_notMem_tsupport h1
    · simp only [φ, Set.indicator_of_notMem h]
  have hφe : ∀ z ∈ (e k).target, φ =ᶠ[𝓝 z] ψ ∘ (e k).symm := by
    intro z hz
    filter_upwards [(e k).open_target.mem_nhds hz] with y hy
    simp only [φ, Set.indicator_of_mem hy]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ (e k).target
    · exact ((hψ k).contDiffAt ((e k).open_target.mem_nhds h)).congr_of_eventuallyEq (hφe z h)
    · have h1 : φ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h' => h (hKs h')] with y hy
        exact hφ0 y hy
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hKc hφ0
  have hφs' : tsupport φ ⊆ e k '' tsupport ψ :=
    closure_minimal (fun x hx => by_contra fun h => hx (hφ0 x h)) hKc.isClosed
  have hφs : tsupport φ ⊆ (e k).target := hφs'.trans hKs
  have := local_stokes (e k).open_target (hg k) hφ hφc hφs
  rw [← this]
  refine setIntegral_congr_fun (e k).open_target.measurableSet fun z hz => ?_
  have h1 : g k + φ =ᶠ[𝓝 z] g k + ψ ∘ (e k).symm := (Filter.EventuallyEq.refl _ (g k)).add (hφe z hz)
  rw [levi_congr h1]

/-- A smooth partition of unity subordinate to the charts. -/
lemma exists_partition {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e) :
    ∃ χ : Fin m → X → ℝ, (∀ j, Smooth e (χ j)) ∧ (∀ j, tsupport (χ j) ⊆ (e j).source) ∧
      ∀ x, ∑ j, χ j x = 1 := by
  choose c hc using he.1
  letI cs : ChartedSpace (Cn n) X :=
    { atlas := Set.range e
      chartAt := fun x => e (c x)
      mem_chart_source := hc
      chart_mem_atlas := fun x => ⟨c x, rfl⟩ }
  haveI : IsManifold (modelWithCornersSelf ℝ (Cn n)) ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have h1 : ContDiffOn ℝ ∞ (e j ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' (e j).source) :=
      ((he.2 i j).restrict_scalars ℝ).of_le le_top
    simpa using h1
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Cn n))
    (isClosed_univ (X := X)) (fun j => (e j).source) (fun j => (e j).open_source)
    (fun x _ => Set.mem_iUnion.2 ⟨c x, hc x⟩)
  refine ⟨fun j => f j, fun j i => ?_, hf, fun x => ?_⟩
  · have h1 : e i ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Cn n)) ∞ X :=
      IsManifold.subset_maximalAtlas ⟨i, rfl⟩
    have h2 := contMDiffOn_symm_of_mem_maximalAtlas h1
    exact ((f j).contMDiff.comp_contMDiffOn h2).contDiffOn
  · have := f.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this

/-- Global Stokes formula for compatible potentials. -/
lemma stokes_global {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
    {e : Charts X (n + 1) m} (he : ComplexAtlas e) {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (hρ1 : ∀ x, ∑ i, ρ i x = 1) {g : Potentials (n + 1) m}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    {f : X → ℝ} (hf : Smooth e f) :
    ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i + f ∘ (e i).symm) z).det.re =
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i) z).det.re := by
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_partition he
  have hsm : ∀ s : Finset (Fin m), Smooth e (fun x => ∑ j ∈ s, χ j x * f x) := by
    intro s i
    exact ContDiffOn.sum fun j _ => (hχ j i).mul (hf i)
  have key : ∀ s : Finset (Fin m),
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) *
        (levi (g i + (fun x => ∑ j ∈ s, χ j x * f x) ∘ (e i).symm) z).det.re =
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i) z).det.re := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine Finset.sum_congr rfl fun i _ => ?_
      have : g i + (fun x => ∑ j ∈ (∅ : Finset (Fin m)), χ j x * f x) ∘ (e i).symm = g i := by
        ext z
        simp
      rw [this]
    | insert k s hk ih =>
      rw [← ih]
      obtain ⟨hg', hgt'⟩ := system_add hg hgt (hsm s)
      have hψ : Smooth e (fun x => χ k x * f x) := fun i => (hχ k i).mul (hf i)
      have hψs : tsupport (fun x => χ k x * f x) ⊆ (e k).source :=
        (tsupport_mul_subset_left (f := χ k) (g := f)).trans (hχs k)
      rw [← stokes_bump he hρ hρ1 hg' hgt' k hψ hψs]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : g i + (fun x => ∑ j ∈ insert k s, χ j x * f x) ∘ (e i).symm =
          g i + (fun x => ∑ j ∈ s, χ j x * f x) ∘ (e i).symm +
            (fun x => χ k x * f x) ∘ (e i).symm := by
        ext z
        simp only [Pi.add_apply, Function.comp, Finset.sum_insert hk]
        ring
      rw [this]
  have hf' : (fun x => ∑ j ∈ Finset.univ, χ j x * f x) = f := by
    funext x
    rw [← Finset.sum_mul, hχ1, one_mul]
  have := key Finset.univ
  rwa [hf'] at this
lemma det_trans_ne_zero {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {i j : Fin m} {z : Cn n} (hz : z ∈ (e i).target)
    (hz' : (e i).symm z ∈ (e j).source) :
    LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ≠ 0 := by
  have h1 : HasFDerivAt (e j ∘ (e i).symm) (fderiv ℂ (e j ∘ (e i).symm) z) z :=
    ((trans_contDiffAt he hz hz').differentiableAt (by simp)).hasFDerivAt
  have hw : (e j ∘ (e i).symm) z ∈ (e j).target := (e j).map_source hz'
  have hw' : (e j).symm ((e j ∘ (e i).symm) z) ∈ (e i).source := by
    simp only [Function.comp]
    rw [(e j).left_inv hz']
    exact (e i).map_target hz
  have h2 : HasFDerivAt (e i ∘ (e j).symm) (fderiv ℂ (e i ∘ (e j).symm) ((e j ∘ (e i).symm) z))
      ((e j ∘ (e i).symm) z) :=
    ((trans_contDiffAt he hw hw').differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp z h1
  have h4 : (e i ∘ (e j).symm) ∘ (e j ∘ (e i).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [eventually_overlap e hz hz'] with y hy
    simp only [Function.comp, id]
    rw [(e j).left_inv hy.2, (e i).right_inv hy.1]
  have h5 := h3.unique ((hasFDerivAt_id z).congr_of_eventuallyEq h4)
  have h6 : LinearMap.det ((fderiv ℂ (e i ∘ (e j).symm) ((e j ∘ (e i).symm) z)).toLinearMap ∘ₗ
      (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap) = 1 := by
    have h7 : (fderiv ℂ (e i ∘ (e j).symm) ((e j ∘ (e i).symm) z)).toLinearMap ∘ₗ
      (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap = LinearMap.id := by
      have := congrArg ContinuousLinearMap.toLinearMap h5
      simpa using this
    rw [h7, LinearMap.det_id]
  rw [LinearMap.det_comp] at h6
  exact right_ne_zero_of_mul (h6.trans_ne one_ne_zero)

lemma contDiffAt_det {n : ℕ} {t : Cn n → Cn n} {z : Cn n} (ht : ContDiffAt ℂ ω t z) :
    ContDiffAt ℂ ω (fun y => LinearMap.det (fderiv ℂ t y).toLinearMap) z := by
  have h1 : ContDiffAt ℂ ω (fderiv ℂ t) z := ht.fderiv_right (by simp)
  simp only [← LinearMap.det_toMatrix', Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  simp only [LinearMap.toMatrix'_apply]
  have h2 : ContDiffAt ℂ ω (fun y => fderiv ℂ t y (Pi.single i 1)) z :=
    h1.clm_apply contDiffAt_const
  have h3 := (contDiffAt_pi.1 h2) (σ i)
  simpa using h3

/-- The logarithm of the modulus of a nonvanishing holomorphic function is pluriharmonic. -/
lemma levi_log_normSq_holo {n : ℕ} {F : Cn n → ℂ} {z : Cn n} (hF : ContDiffAt ℂ ω F z)
    (h0 : F z ≠ 0) : levi (fun y => Real.log (Complex.normSq (F y))) z = 0 := by
  let t : Cn n → Cn 1 := fun y _ => Complex.log (F y * (F z)⁻¹)
  let φ : Cn 1 → ℝ := fun w => 2 * (w 0).re + Real.log (Complex.normSq (F z))
  have hs : F z * (F z)⁻¹ ∈ Complex.slitPlane := by
    rw [mul_inv_cancel₀ h0]
    exact Complex.one_mem_slitPlane
  have ht : ContDiffAt ℂ ω t z := by
    refine contDiffAt_pi.2 fun _ => ?_
    have h1 : ContDiffAt ℂ ω (fun y => F y * (F z)⁻¹) z := hF.mul contDiffAt_const
    exact ContDiffAt.comp z (f := fun y => F y * (F z)⁻¹) (g := Complex.log)
      (Complex.contDiffAt_log hs) h1
  have hev : (fun y => Real.log (Complex.normSq (F y))) =ᶠ[𝓝 z] φ ∘ t := by
    have hne : ∀ᶠ y in 𝓝 z, F y ≠ 0 := hF.continuousAt.eventually_ne h0
    filter_upwards [hne] with y hy
    simp only [φ, t, Function.comp, Complex.log_re]
    have h1 : ‖F y * (F z)⁻¹‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact mul_ne_zero hy (inv_ne_zero h0)
    have h2 : Complex.normSq (F y) = ‖F y * (F z)⁻¹‖ ^ 2 * Complex.normSq (F z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_mul, inv_mul_cancel_right₀ h0]
    rw [h2, Real.log_mul (pow_ne_zero 2 h1) (Complex.normSq_pos.2 h0).ne', Real.log_pow]
    push_cast
    ring
  have hφ1 : ∀ w, HasFDerivAt φ ((2 : ℝ) • (Complex.reCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))) w := by
    intro w
    have h1 : HasFDerivAt (fun w : Cn 1 => (w 0).re) (Complex.reCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)) w :=
      (Complex.reCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)).hasFDerivAt
    exact (h1.const_mul 2).add_const _
  have hφ2 : ContDiff ℝ ∞ φ := by
    have h1 : ContDiff ℝ ∞ (fun w : Cn 1 => (w 0).re) :=
      Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 1))
    exact (contDiff_const.mul h1).add contDiff_const
  have hφ3 : ∀ w, levi φ w = 0 := by
    intro w
    have h1 : fderiv ℝ φ = fun _ => (2 : ℝ) • (Complex.reCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)) :=
      funext fun w => (hφ1 w).fderiv
    ext i j
    simp only [levi, h1]
    simp
  rw [levi_congr hev, levi_comp (hφ2.contDiffAt.of_le two_le_infty) (ht.of_le le_top), hφ3]
  simp

/-- The canonical weights are compatible potentials. -/
lemma weights_system {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {h : Potentials n m} (hh : CanonicalWeights e h) :
    (∀ i, ContDiffOn ℝ ∞ (h i) (e i).target) ∧
    (∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (h i - h j ∘ e j ∘ (e i).symm) z = 0) := by
  refine ⟨fun i => (hh i).1, fun i z hz j hz' => ?_⟩
  have h1 : h i - h j ∘ e j ∘ (e i).symm =ᶠ[𝓝 z] (1 / (2 * Real.pi)) • fun y =>
      Real.log (Complex.normSq (LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) y).toLinearMap)) := by
    filter_upwards [eventually_overlap e hz hz'] with y hy
    have h2 := (hh i).2 y hy.1 j hy.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only at h2
    rw [h2]
    simp only [Function.comp]
    ring
  have h3 := contDiffAt_det (trans_contDiffAt he hz hz')
  have h4 := det_trans_ne_zero he hz hz'
  have h5 : ContDiffAt ℝ ∞ (fun y =>
      Real.log (Complex.normSq (LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) y).toLinearMap))) z := by
    have h6 : ContDiffAt ℝ ∞ (fun y =>
        LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) y).toLinearMap) z :=
      (h3.restrict_scalars ℝ).of_le le_top
    have h7 : ContDiffAt ℝ ∞ (fun y =>
        Complex.normSq (LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) y).toLinearMap)) z := by
      simp only [Complex.normSq_apply]
      have h8 := Complex.reCLM.contDiff.contDiffAt.comp z h6
      have h9 := Complex.imCLM.contDiff.contDiffAt.comp z h6
      exact (h8.mul h8).add (h9.mul h9)
    exact h7.log (Complex.normSq_pos.2 h4).ne'
  rw [levi_congr h1, levi_smul _ (h5.of_le two_le_infty), levi_log_normSq_holo h3 h4, smul_zero]
/-! Sections of multiples of the canonical bundle -/

lemma sec_pow {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m} {p : ℕ}
    {G : Fin m → Cn n → ℂ}
    (hG : ∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧
      ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
        G i z = G j (e j ((e i).symm z)) *
          LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) (q : ℕ) :
    ∀ i, ContDiffOn ℂ ω (fun z => G i z ^ q) (e i).target ∧
      ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
        G i z ^ q = G j (e j ((e i).symm z)) ^ q *
          LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ (p * q) := by
  intro i
  refine ⟨(hG i).1.pow q, fun z hz j hj => ?_⟩
  rw [(hG i).2 z hz j hj, mul_pow, pow_mul]

lemma sec_ne_zero {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {p : ℕ} {G : Fin m → Cn n → ℂ}
    (hG : ∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧
      ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
        G i z = G j (e j ((e i).symm z)) *
          LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p)
    {x : X} {i j : Fin m} (hi : x ∈ (e i).source) (hj : x ∈ (e j).source)
    (h : G j (e j x) ≠ 0) : G i (e i x) ≠ 0 := by
  have hz : e i x ∈ (e i).target := (e i).map_source hi
  have hs : (e i).symm (e i x) = x := (e i).left_inv hi
  have hj' : (e i).symm (e i x) ∈ (e j).source := by rw [hs]; exact hj
  rw [(hG i).2 (e i x) hz j hj', hs]
  exact mul_ne_zero h (pow_ne_zero _ (det_trans_ne_zero he hz hj'))

lemma semiample_uniform {X : Type} [TopologicalSpace X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e)
    (H : ∀ x : X, ∃ p : ℕ, 0 < p ∧ ∃ G : Fin m → Cn n → ℂ,
      (∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          G i z = G j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) ∧
      ∀ i, x ∈ (e i).source → G i (e i x) ≠ 0) :
    ∃ P : ℕ, 0 < P ∧ ∃ N : ℕ, ∃ S : Fin N → Fin m → Cn n → ℂ,
      (∀ l i, ContDiffOn ℂ ω (S l i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          S l i z = S l j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ P) ∧
      ∀ x : X, ∃ l, ∀ i, x ∈ (e i).source → S l i (e i x) ≠ 0 := by
  choose p hp G hG hne using H
  let V : X → Set X := fun x => {y | ∃ i, y ∈ (e i).source ∧ G x i (e i y) ≠ 0}
  have hV : ∀ x, V x ∈ 𝓝 x := by
    intro x
    obtain ⟨i, hi⟩ := he.1 x
    have h1 : ContinuousAt (fun y => G x i (e i y)) x := by
      have h0 := ((hG x i).1.continuousOn.continuousAt
        ((e i).open_target.mem_nhds ((e i).map_source hi)))
      exact ContinuousAt.comp (f := e i) (g := G x i) h0 ((e i).continuousAt hi)
    have h2 := h1.eventually_ne (hne x i hi)
    filter_upwards [h2, (e i).open_source.mem_nhds hi] with y hy hy'
    exact ⟨i, hy', hy⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  refine ⟨∏ x ∈ t, p x, Finset.prod_pos fun x _ => hp x, t.card,
    fun l i z => G (t.equivFin.symm l) i z ^ ((∏ x ∈ t, p x) / p (t.equivFin.symm l)), ?_, ?_⟩
  · intro l i
    have h1 := sec_pow (hG (t.equivFin.symm l)) ((∏ x ∈ t, p x) / p (t.equivFin.symm l)) i
    have h2 : p (t.equivFin.symm l) * ((∏ x ∈ t, p x) / p (t.equivFin.symm l)) = ∏ x ∈ t, p x :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (t.equivFin.symm l).2)
    rwa [h2] at h1
  · intro y
    have hy : y ∈ ⋃ x ∈ t, V x := by rw [ht]; trivial
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, j, hj, hj'⟩ := hy
    refine ⟨t.equivFin ⟨x, hx⟩, fun i hi => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact pow_ne_zero _ (sec_ne_zero he (hG x) hi hj hj')

lemma semipositive_of_sections {X : Type} [TopologicalSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e) {h : Potentials n m} (hh : CanonicalWeights e h)
    {P : ℕ} (hP : 0 < P) {N : ℕ} {S : Fin N → Fin m → Cn n → ℂ}
    (hS : ∀ l i, ContDiffOn ℂ ω (S l i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          S l i z = S l j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ P)
    (hne : ∀ x : X, ∃ l, ∀ i, x ∈ (e i).source → S l i (e i x) ≠ 0) :
    ∃ f : X → ℝ, Smooth e f ∧ ∀ i, ∀ z ∈ (e i).target,
      (levi (h i) z + levi (f ∘ (e i).symm) z).PosSemidef := by
  have hπ := Real.pi_pos
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * Real.pi * P) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  let σ : Fin m → Cn n → Cn N := fun i z l => S l i z
  let L : Cn N → ℝ := fun w => c * Real.log (∑ k, Complex.normSq (w k))
  let Φ : Fin m → Cn n → ℝ := fun i z => L (σ i z) - h i z
  have hσ0 : ∀ i, ∀ z ∈ (e i).target, σ i z ≠ 0 := by
    intro i z hz h0
    obtain ⟨l, hl⟩ := hne ((e i).symm z)
    have h1 := hl i ((e i).map_target hz)
    rw [(e i).right_inv hz] at h1
    exact h1 (congrFun h0 l)
  have hσ : ∀ i, ∀ z ∈ (e i).target, ContDiffAt ℂ ω (σ i) z := by
    intro i z hz
    exact contDiffAt_pi.2 fun l => (hS l i).1.contDiffAt ((e i).open_target.mem_nhds hz)
  have hΦt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      Φ i z = Φ j (e j ((e i).symm z)) := by
    intro i z hz j hj
    have hD0 := det_trans_ne_zero he hz hj
    have h4 := (hh i).2 z hz j hj
    simp only [Function.comp_apply] at h4
    have hz2 : e j ((e i).symm z) ∈ (e j).target := (e j).map_source hj
    have h1 : ∑ k, Complex.normSq (σ i z k) =
        (∑ k, Complex.normSq (σ j (e j ((e i).symm z)) k)) *
          Complex.normSq (LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap) ^ P := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      change Complex.normSq (S l i z) = Complex.normSq (S l j _) * _
      rw [(hS l i).2 z hz j hj, map_mul, map_pow]
    have h2 := normSqSum_pos (hσ0 j _ hz2)
    have h3 := Complex.normSq_pos.2 hD0
    change c * Real.log (∑ k, Complex.normSq (σ i z k)) - h i z =
      c * Real.log (∑ k, Complex.normSq (σ j (e j ((e i).symm z)) k)) - h j (e j ((e i).symm z))
    rw [h1, Real.log_mul h2.ne' (pow_pos h3 _).ne', Real.log_pow, h4]
    generalize Real.log (Complex.normSq (LinearMap.det
      (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap)) = D
    have h5 : c * (P * D) = D / (2 * Real.pi) := by
      rw [hc]; field_simp
    linear_combination h5
  choose ix hix using he.1
  let f : X → ℝ := fun x => Φ (ix x) (e (ix x) x)
  have hf : ∀ i, ∀ z ∈ (e i).target, (f ∘ (e i).symm) z = Φ i z := by
    intro i z hz
    exact (hΦt i z hz (ix ((e i).symm z)) (hix _)).symm
  have hLσ : ∀ i, ∀ z ∈ (e i).target, ContDiffAt ℝ ∞ (L ∘ σ i) z := by
    intro i z hz
    exact (contDiffAt_logNormSq c (hσ0 i z hz)).comp z
      (((hσ i z hz).restrict_scalars ℝ).of_le le_top)
  have hΦs : ∀ i, ContDiffOn ℝ ∞ (Φ i) (e i).target := by
    intro i z hz
    exact ((hLσ i z hz).sub
      ((hh i).1.contDiffAt ((e i).open_target.mem_nhds hz))).contDiffWithinAt
  have hfs : Smooth e f := fun i => (hΦs i).congr (hf i)
  refine ⟨f, hfs, fun i z hz => ?_⟩
  have hnhds := (e i).open_target.mem_nhds hz
  rw [← levi_add (((hh i).1.contDiffAt hnhds).of_le two_le_infty)
    (((hfs i).contDiffAt hnhds).of_le two_le_infty)]
  have h1 : h i + f ∘ (e i).symm =ᶠ[𝓝 z] L ∘ σ i := by
    filter_upwards [hnhds] with y hy
    rw [Pi.add_apply, hf i y hy]
    change h i y + (L (σ i y) - h i y) = L (σ i y)
    ring
  rw [levi_congr h1, levi_comp ((contDiffAt_logNormSq c (hσ0 i z hz)).of_le two_le_infty)
    ((hσ i z hz).of_le le_top)]
  exact (levi_logNormSq hc0 (hσ0 i z hz)).mul_mul_conjTranspose_same _

/-! A semipositive representative solves the equation -/

lemma stokes_any {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e) {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (hρ1 : ∀ x, ∑ i, ρ i x = 1) {g : Potentials n m}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (e i).target)
    (hgt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (g i - g j ∘ e j ∘ (e i).symm) z = 0)
    {f : X → ℝ} (hf : Smooth e f) :
    ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i + f ∘ (e i).symm) z).det.re =
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (g i) z).det.re := by
  cases n with
  | zero => simp only [Matrix.det_isEmpty]
  | succ n => exact stokes_global he hρ hρ1 hg hgt hf

lemma solve_of_semipositive {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n m : ℕ} {e : Charts X n m} (he : ComplexAtlas e) {h : Potentials n m}
    (hh : CanonicalWeights e h) (hz : ZeroTopIntegral e h) {f : X → ℝ} (hf : Smooth e f)
    (hpos : ∀ i, ∀ z ∈ (e i).target,
      (levi (h i) z + levi (f ∘ (e i).symm) z).PosSemidef) : Solves e h f := by
  obtain ⟨ρ, hρ, hρ1, h0⟩ := hz
  obtain ⟨hg, hgt⟩ := weights_system he hh
  obtain ⟨hg', hgt'⟩ := system_add hg hgt hf
  have hadd : ∀ i, ∀ z ∈ (e i).target,
      levi (h i + f ∘ (e i).symm) z = levi (h i) z + levi (f ∘ (e i).symm) z := by
    intro i z hz
    have hnhds := (e i).open_target.mem_nhds hz
    exact levi_add (((hg i).contDiffAt hnhds).of_le two_le_infty)
      (((hf i).contDiffAt hnhds).of_le two_le_infty)
  have hdet : ∀ i, ∀ z ∈ (e i).target, 0 ≤ (levi (h i + f ∘ (e i).symm) z).det := by
    intro i z hz
    rw [hadd i z hz]
    exact (hpos i z hz).det_nonneg
  have hS := stokes_any he hρ hρ1 hg hgt hf
  rw [h0] at hS
  have hnn : ∀ i, ∀ z ∈ (e i).target,
      0 ≤ ρ i ((e i).symm z) * (levi (h i + f ∘ (e i).symm) z).det.re := by
    intro i z hz
    exact mul_nonneg ((hρ i).2.1 _) (Complex.le_def.1 (hdet i z hz)).1
  have hz1 : ∀ i, ∫ z in (e i).target,
      ρ i ((e i).symm z) * (levi (h i + f ∘ (e i).symm) z).det.re = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      setIntegral_nonneg (e i).open_target.measurableSet (hnn i))).1 hS
    exact fun i => h1 i (Finset.mem_univ i)
  have hcont : ∀ i, ContinuousOn (fun z => (levi (h i + f ∘ (e i).symm) z).det.re)
      (e i).target := fun i => continuousOn_det_levi (e i).open_target (hg' i)
  have hz2 : ∀ i, ∀ z ∈ (e i).target,
      ρ i ((e i).symm z) * (levi (h i + f ∘ (e i).symm) z).det.re = 0 := by
    intro i
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (e i).open_target.measurableSet).2 (Filter.Eventually.of_forall (hnn i)))
      (integrableOn_density hρ i (hcont i))).1 (hz1 i)
    have h2 : ContinuousOn (fun z => ρ i ((e i).symm z) *
        (levi (h i + f ∘ (e i).symm) z).det.re) (e i).target :=
      ((hρ i).1.comp_continuousOn (e i).continuousOn_symm).mul (hcont i)
    exact Measure.eqOn_open_of_ae_eq h1 (e i).open_target h2 continuousOn_const
  refine ⟨hf, fun j z hz => ?_⟩
  rw [← hadd j z hz]
  have hx : ∃ i, ρ i ((e j).symm z) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hρ1 ((e j).symm z)
    simp only [hcon, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ := hx
  have hi' : (e j).symm z ∈ (e i).source := (hρ i).2.2 (subset_tsupport _ hi)
  rw [det_levi_system (g := fun i => h i + f ∘ (e i).symm) he hg' hgt' hz hi']
  have hz3 : e i ((e j).symm z) ∈ (e i).target := (e i).map_source hi'
  have h1 := hz2 i _ hz3
  rw [(e i).left_inv hi'] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left hi
  have h3 := Complex.le_def.1 (hdet i _ hz3)
  have h4 : (levi (h i + f ∘ (e i).symm) (e i ((e j).symm z))).det = 0 :=
    Complex.ext h2 h3.2.symm
  rw [h4, mul_zero]
/-! Restriction to an open and closed subspace -/

lemma restr_mem_target {X : Type} [TopologicalSpace X] {n : ℕ}
    (e : OpenPartialHomeomorph X (Cn n)) {U : TopologicalSpace.Opens X} (hU : Nonempty U)
    {z : Cn n} : z ∈ (e.subtypeRestr hU).target ↔ z ∈ e.target ∧ e.symm z ∈ U := by
  constructor
  · intro hz
    refine ⟨e.subtypeRestr_target_subset hU hz, ?_⟩
    rw [← e.subtypeRestr_symm_apply hU hz]
    exact ((e.subtypeRestr hU).symm z).2
  · rintro ⟨hz, hz'⟩
    have h1 := e.map_subtype_source hU (x := ⟨e.symm z, hz'⟩) (e.map_target hz)
    have h2 : e ((⟨e.symm z, hz'⟩ : U) : X) = z := e.right_inv hz
    rwa [h2] at h1

lemma restr_mem_source {X : Type} [TopologicalSpace X] {n m : ℕ} (e : Charts X n m)
    {U : TopologicalSpace.Opens X} (hU : Nonempty U) {i j : Fin m} {z : Cn n}
    (hz : z ∈ ((e i).subtypeRestr hU).target) :
    ((e i).subtypeRestr hU).symm z ∈ ((e j).subtypeRestr hU).source ↔
      (e i).symm z ∈ (e j).source := by
  rw [OpenPartialHomeomorph.subtypeRestr_source, ← (e i).subtypeRestr_symm_apply hU hz]
  rfl

lemma restr_trans {X : Type} [TopologicalSpace X] {n m : ℕ} (e : Charts X n m)
    {U : TopologicalSpace.Opens X} (hU : Nonempty U) (i j : Fin m) {z : Cn n}
    (hz : z ∈ ((e i).subtypeRestr hU).target) :
    ((e j).subtypeRestr hU ∘ ((e i).subtypeRestr hU).symm) =ᶠ[𝓝 z] (e j ∘ (e i).symm) := by
  filter_upwards [((e i).subtypeRestr hU).open_target.mem_nhds hz] with y hy
  have h1 := (e i).subtypeRestr_symm_apply hU hy
  change e j ((Subtype.val ∘ ((e i).subtypeRestr hU).symm) y) = e j ((e i).symm y)
  rw [h1]

lemma restr_atlas {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {U : TopologicalSpace.Opens X} (hU : Nonempty U) :
    ComplexAtlas (fun i => (e i).subtypeRestr hU) := by
  refine ⟨fun x => ?_, fun i j => ?_⟩
  · obtain ⟨i, hi⟩ := he.1 (x : X)
    exact ⟨i, by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hi⟩
  · rintro z ⟨hz, hz'⟩
    have h2 := trans_contDiffAt he ((restr_mem_target (e i) hU).1 hz).1
      ((restr_mem_source e hU hz).1 hz')
    exact (h2.congr_of_eventuallyEq (restr_trans e hU i j hz)).contDiffWithinAt

lemma restr_kahler {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {w : Potentials n m} (hw : Kahler e w) {U : TopologicalSpace.Opens X} (hU : Nonempty U) :
    Kahler (fun i => (e i).subtypeRestr hU) w := by
  intro i
  refine ⟨(hw i).1.mono ((e i).subtypeRestr_target_subset hU), fun z hz => ?_⟩
  have hz1 := ((restr_mem_target (e i) hU).1 hz).1
  refine ⟨((hw i).2 z hz1).1, fun j hj => ?_⟩
  rw [← ((hw i).2 z hz1).2 j ((restr_mem_source e hU hz).1 hj)]
  apply levi_congr
  filter_upwards [restr_trans e hU i j hz] with y hy
  simp only [Pi.sub_apply, Function.comp_apply] at hy ⊢
  rw [hy]

lemma restr_weights {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {h : Potentials n m} (hh : CanonicalWeights e h) {U : TopologicalSpace.Opens X}
    (hU : Nonempty U) : CanonicalWeights (fun i => (e i).subtypeRestr hU) h := by
  intro i
  refine ⟨(hh i).1.mono ((e i).subtypeRestr_target_subset hU), fun z hz j hj => ?_⟩
  have hz1 := ((restr_mem_target (e i) hU).1 hz).1
  have h1 := (hh i).2 z hz1 j ((restr_mem_source e hU hz).1 hj)
  have h2 := restr_trans e hU i j hz
  simp only at h1 ⊢
  rw [h2.fderiv_eq, h2.eq_of_nhds]
  exact h1

lemma restr_smooth {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {u : X → ℝ} (hu : Smooth e u) {U : TopologicalSpace.Opens X} (hU : Nonempty U) :
    Smooth (fun i => (e i).subtypeRestr hU) (fun y : U => u y) := by
  intro i
  refine ((hu i).mono ((e i).subtypeRestr_target_subset hU)).congr fun z hz => ?_
  exact congrArg u ((e i).subtypeRestr_symm_apply hU hz)

lemma restr_nef {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {w h : Potentials n m} (hn : Nef e w h) {U : TopologicalSpace.Opens X} (hU : Nonempty U) :
    Nef (fun i => (e i).subtypeRestr hU) w h := by
  intro ε hε
  obtain ⟨u, hu, hpos⟩ := hn ε hε
  refine ⟨fun y => u y, restr_smooth hu hU, fun i z hz => ?_⟩
  have h1 : (fun y : U => u y) ∘ ((e i).subtypeRestr hU).symm =ᶠ[𝓝 z] u ∘ (e i).symm := by
    filter_upwards [((e i).subtypeRestr hU).open_target.mem_nhds hz] with y hy
    exact congrArg u ((e i).subtypeRestr_symm_apply hU hy)
  rw [levi_congr h1]
  exact hpos i z ((restr_mem_target (e i) hU).1 hz).1

lemma restr_partition {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    {U : TopologicalSpace.Opens X} (hU : Nonempty U) :
    ∀ i, Continuous (fun y : U => ρ i y) ∧ (∀ y : U, 0 ≤ ρ i y) ∧
      tsupport (fun y : U => ρ i y) ⊆ ((e i).subtypeRestr hU).source := by
  intro i
  refine ⟨(hρ i).1.comp continuous_subtype_val, fun y => (hρ i).2.1 y, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact (tsupport_comp_subset_preimage (ρ i) continuous_subtype_val).trans
    (Set.preimage_mono (hρ i).2.2)

/-- The potentials `h + ε w` form a compatible system. -/
lemma perturb_system {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) {w h : Potentials n m} (hw : Kahler e w)
    (hh : CanonicalWeights e h) (ε : ℝ) :
    (∀ i, ContDiffOn ℝ ∞ (h i + ε • w i) (e i).target) ∧
    (∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi ((h i + ε • w i) - (h j + ε • w j) ∘ e j ∘ (e i).symm) z = 0) ∧
    ∀ i, ∀ z ∈ (e i).target, levi (h i + ε • w i) z = levi (h i) z + ε • levi (w i) z := by
  obtain ⟨hg, hgt⟩ := weights_system he hh
  have hwt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (w i - w j ∘ e j ∘ (e i).symm) z = 0 := fun i z hz j hj => ((hw i).2 z hz).2 j hj
  refine ⟨fun i => (hg i).add (contDiffOn_const.smul (hw i).1), fun i z hz j hj => ?_,
    fun i z hz => ?_⟩
  · have hnhds := (e i).open_target.mem_nhds hz
    have hz2 : (e j ∘ (e i).symm) z ∈ (e j).target := (e j).map_source hj
    have hnhds2 := (e j).open_target.mem_nhds hz2
    have ht := trans_contDiffAt_real he hz hj
    have h1 : ContDiffAt ℝ 2 (h i - h j ∘ e j ∘ (e i).symm) z :=
      (((hg i).contDiffAt hnhds).sub (((hg j).contDiffAt hnhds2).comp z ht)).of_le two_le_infty
    have h2 : ContDiffAt ℝ 2 (w i - w j ∘ e j ∘ (e i).symm) z :=
      ((((hw i).1).contDiffAt hnhds).sub
        ((((hw j).1).contDiffAt hnhds2).comp z ht)).of_le two_le_infty
    have h3 : (h i + ε • w i) - (h j + ε • w j) ∘ e j ∘ (e i).symm =
        (h i - h j ∘ e j ∘ (e i).symm) + ε • (w i - w j ∘ e j ∘ (e i).symm) := by
      ext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    have h4 : ContDiffAt ℝ 2 (ε • (w i - w j ∘ e j ∘ (e i).symm)) z := contDiffAt_const.smul h2
    rw [h3, levi_add h1 h4, levi_smul ε h2, hgt i z hz j hj, hwt i z hz j hj, smul_zero,
      add_zero]
  · have hnhds := (e i).open_target.mem_nhds hz
    have h1 : ContDiffAt ℝ 2 (w i) z := ((hw i).1.contDiffAt hnhds).of_le two_le_infty
    have h2 : ContDiffAt ℝ 2 (ε • w i) z := contDiffAt_const.smul h1
    rw [levi_add (((hg i).contDiffAt hnhds).of_le two_le_infty) h2, levi_smul ε h1]
/-- The top self-intersection number of a nef canonical bundle is nonnegative. -/
lemma top_nonneg {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e) {w h : Potentials n m} (hw : Kahler e w)
    (hh : CanonicalWeights e h) (hnef : Nef e w h) {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (hρ1 : ∀ x, ∑ i, ρ i x = 1) :
    0 ≤ ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (h i) z).det.re := by
  obtain ⟨hg, hgt⟩ := weights_system he hh
  have hwt : ∀ i, ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      levi (w i - w j ∘ e j ∘ (e i).symm) z = 0 := fun i z hz j hj => ((hw i).2 z hz).2 j hj
  have key : ∀ ε : ℝ, 0 < ε → 0 ≤ ∑ i, ∫ z in (e i).target,
      ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re := by
    intro ε hε
    obtain ⟨u, hu, hpos⟩ := hnef ε hε
    obtain ⟨hg1, hgt1, hadd⟩ := perturb_system he hw hh ε
    have hS := stokes_any (g := fun i => h i + ε • w i) he hρ hρ1 hg1 hgt1 hu
    have h4 : ∑ i, ∫ z in (e i).target,
        ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re =
        ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (h i + ε • w i) z).det.re := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine setIntegral_congr_fun (e i).open_target.measurableSet fun z hz => ?_
      beta_reduce
      rw [hadd i z hz]
    rw [h4, ← hS]
    refine Finset.sum_nonneg fun i _ => ?_
    refine setIntegral_nonneg (e i).open_target.measurableSet fun z hz => ?_
    have hnhds := (e i).open_target.mem_nhds hz
    have h5 : levi (h i + ε • w i + u ∘ (e i).symm) z =
        levi (h i) z + levi (u ∘ (e i).symm) z + ε • levi (w i) z := by
      rw [levi_add (((hg1 i).contDiffAt hnhds).of_le two_le_infty)
        (((hu i).contDiffAt hnhds).of_le two_le_infty), hadd i z hz]
      abel
    refine mul_nonneg ((hρ i).2.1 _) ?_
    rw [h5]
    exact (Complex.le_def.1 (hpos i z hz).det_nonneg).1
  have hlim : Filter.Tendsto (fun k : ℕ => ∑ i, ∫ z in (e i).target,
      ρ i ((e i).symm z) * (levi (h i) z + (1 / ((k : ℝ) + 1)) • levi (w i) z).det.re)
      Filter.atTop (𝓝 (∑ i, ∫ z in (e i).target,
        ρ i ((e i).symm z) * (levi (h i) z).det.re)) := by
    refine tendsto_finset_sum _ fun i _ => ?_
    have hF : ContinuousOn (fun q : ℝ × Cn n =>
        (levi (h i) q.2 + q.1 • levi (w i) q.2).det.re) (Set.univ ×ˢ (e i).target) := by
      refine Complex.continuous_re.comp_continuousOn
        ((continuous_id.matrix_det).comp_continuousOn ?_)
      have h1 : ContinuousOn (fun q : ℝ × Cn n => levi (h i) q.2) (Set.univ ×ˢ (e i).target) :=
        (continuousOn_levi (e i).open_target (hg i)).comp continuousOn_snd fun q hq => hq.2
      have h2 : ContinuousOn (fun q : ℝ × Cn n => levi (w i) q.2) (Set.univ ×ˢ (e i).target) :=
        (continuousOn_levi (e i).open_target (hw i).1).comp continuousOn_snd fun q hq => hq.2
      exact h1.add (continuousOn_fst.smul h2)
    have hK : IsCompact (e i '' tsupport (ρ i)) :=
      (isClosed_tsupport (ρ i)).isCompact.image_of_continuousOn
        ((e i).continuousOn.mono (hρ i).2.2)
    have hKs : e i '' tsupport (ρ i) ⊆ (e i).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (e i).map_source ((hρ i).2.2 hx)
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
      (hF.mono (Set.prod_mono (Set.subset_univ _) hKs))
    have hFs : ∀ ε : ℝ, ContinuousOn (fun z => (levi (h i) z + ε • levi (w i) z).det.re)
        (e i).target := fun ε =>
      hF.comp (f := fun z : Cn n => ((ε, z) : ℝ × Cn n))
        (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨trivial, hz⟩
    refine tendsto_integral_of_dominated_convergence
      (fun z => ρ i ((e i).symm z) * M) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact (integrableOn_density hρ i (hFs _)).aestronglyMeasurable
    · exact integrableOn_density hρ i continuousOn_const
    · refine (ae_restrict_iff' (e i).open_target.measurableSet).2
        (Filter.Eventually.of_forall fun z hz => ?_)
      rw [norm_mul, Real.norm_of_nonneg ((hρ i).2.1 _)]
      by_cases hzK : (e i).symm z ∈ tsupport (ρ i)
      · refine mul_le_mul_of_nonneg_left ?_ ((hρ i).2.1 _)
        have hk : (1 / ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          linarith
        exact hM (1 / ((k : ℝ) + 1), z) ⟨hk, ⟨(e i).symm z, hzK, (e i).right_inv hz⟩⟩
      · rw [image_eq_zero_of_notMem_tsupport hzK, zero_mul, zero_mul]
    · refine Filter.Eventually.of_forall fun z => ?_
      refine Filter.Tendsto.const_mul _ ?_
      have h1 : Continuous fun ε : ℝ => (levi (h i) z + ε • levi (w i) z).det.re :=
        Complex.continuous_re.comp
          (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
      have h2 := (h1.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [zero_smul, add_zero, Function.comp_def] using h2
  exact ge_of_tendsto' hlim fun k => key _ (by positivity)
/-- The part of the top self-intersection number on an open and closed subset is nonnegative. -/
lemma restr_integral_nonneg {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n m : ℕ} {e : Charts X n m} (he : ComplexAtlas e) {w h : Potentials n m} (hw : Kahler e w)
    (hh : CanonicalWeights e h) (hnef : Nef e w h) {ρ : Fin m → X → ℝ}
    (hρ : ∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source)
    (hρ1 : ∀ x, ∑ i, ρ i x = 1) (U : TopologicalSpace.Opens X) (hUc : IsClosed (U : Set X)) :
    0 ≤ ∑ i, ∫ z in (e i).target ∩ (e i).symm ⁻¹' (U : Set X),
      ρ i ((e i).symm z) * (levi (h i) z).det.re := by
  by_cases hU : Nonempty U
  · haveI : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
    have h1 := top_nonneg (restr_atlas he hU) (restr_kahler hw hU) (restr_weights hh hU)
      (restr_nef hnef hU) (restr_partition hρ hU) (fun y => hρ1 y)
    have h2 : ∀ i, ((e i).subtypeRestr hU).target =
        (e i).target ∩ (e i).symm ⁻¹' (U : Set X) := fun i =>
      Set.ext fun z => restr_mem_target (e i) hU
    have h3 : ∀ i, ∫ z in ((e i).subtypeRestr hU).target,
        ρ i (((e i).subtypeRestr hU).symm z) * (levi (h i) z).det.re =
        ∫ z in (e i).target ∩ (e i).symm ⁻¹' (U : Set X),
          ρ i ((e i).symm z) * (levi (h i) z).det.re := by
      intro i
      rw [← h2 i]
      refine setIntegral_congr_fun ((e i).subtypeRestr hU).open_target.measurableSet
        fun z hz => ?_
      have h4 : ((((e i).subtypeRestr hU).symm z : U) : X) = (e i).symm z :=
        (e i).subtypeRestr_symm_apply hU hz
      beta_reduce
      rw [h4]
    rw [← Finset.sum_congr rfl fun i _ => h3 i]
    exact h1
  · refine Finset.sum_nonneg fun i _ => ?_
    have h1 : (e i).target ∩ (e i).symm ⁻¹' (U : Set X) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => hU ⟨⟨_, hz.2⟩⟩
    rw [h1, setIntegral_empty]

lemma restr_zero {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n m : ℕ} {e : Charts X n m} (he : ComplexAtlas e) {w h : Potentials n m} (hw : Kahler e w)
    (hh : CanonicalWeights e h) (hnef : Nef e w h) (hz : ZeroTopIntegral e h)
    {U : TopologicalSpace.Opens X} (hU : Nonempty U) (hUc : IsClosed (U : Set X)) :
    ZeroTopIntegral (fun i => (e i).subtypeRestr hU) h := by
  obtain ⟨ρ, hρ, hρ1, h0⟩ := hz
  obtain ⟨hg, hgt⟩ := weights_system he hh
  refine ⟨fun i y => ρ i y, restr_partition hρ hU, fun y => hρ1 y, ?_⟩
  let V : TopologicalSpace.Opens X := ⟨(U : Set X)ᶜ, hUc.isOpen_compl⟩
  have hVc : IsClosed (V : Set X) := U.isOpen.isClosed_compl
  have h1 := restr_integral_nonneg he hw hh hnef hρ hρ1 U hUc
  have h2 := restr_integral_nonneg he hw hh hnef hρ hρ1 V hVc
  have h3 : (∑ i, ∫ z in (e i).target ∩ (e i).symm ⁻¹' (U : Set X),
        ρ i ((e i).symm z) * (levi (h i) z).det.re) +
      (∑ i, ∫ z in (e i).target ∩ (e i).symm ⁻¹' (V : Set X),
        ρ i ((e i).symm z) * (levi (h i) z).det.re) = 0 := by
    rw [← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hUm : MeasurableSet ((e i).target ∩ (e i).symm ⁻¹' (U : Set X)) :=
      ((e i).isOpen_inter_preimage_symm U.isOpen).measurableSet
    have hVm : MeasurableSet ((e i).target ∩ (e i).symm ⁻¹' (V : Set X)) :=
      ((e i).isOpen_inter_preimage_symm V.isOpen).measurableSet
    have hint := integrableOn_density hρ i (continuousOn_det_levi (e i).open_target (hg i))
    have hdisj : Disjoint ((e i).target ∩ (e i).symm ⁻¹' (U : Set X))
        ((e i).target ∩ (e i).symm ⁻¹' (V : Set X)) := by
      refine Set.disjoint_left.2 fun z hz hz' => hz'.2 hz.2
    rw [← setIntegral_union hdisj hVm (hint.mono_set Set.inter_subset_left)
      (hint.mono_set Set.inter_subset_left)]
    congr 2
    rw [← Set.inter_union_distrib_left, ← Set.preimage_union]
    have h4 : (U : Set X) ∪ (V : Set X) = Set.univ := Set.union_compl_self _
    rw [h4, Set.preimage_univ, Set.inter_univ]
  have h5 : ∑ i, ∫ z in (e i).target ∩ (e i).symm ⁻¹' (U : Set X),
      ρ i ((e i).symm z) * (levi (h i) z).det.re = 0 := by linarith
  rw [← h5]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ((e i).subtypeRestr hU).target = (e i).target ∩ (e i).symm ⁻¹' (U : Set X) :=
    Set.ext fun z => restr_mem_target (e i) hU
  rw [← h2]
  refine setIntegral_congr_fun ((e i).subtypeRestr hU).open_target.measurableSet fun z hz => ?_
  have h4 : ((((e i).subtypeRestr hU).symm z : U) : X) = (e i).symm z :=
    (e i).subtypeRestr_symm_apply hU hz
  beta_reduce
  rw [h4]

/-- A section on an open and closed subset extends by zero. -/
lemma extend_section {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    {U : TopologicalSpace.Opens X} (hU : Nonempty U) (hUc : IsClosed (U : Set X)) {p : ℕ}
    {G : Fin m → Cn n → ℂ}
    (hG : ∀ i, ContDiffOn ℂ ω (G i) ((e i).subtypeRestr hU).target ∧
      ∀ z ∈ ((e i).subtypeRestr hU).target, ∀ j,
        ((e i).subtypeRestr hU).symm z ∈ ((e j).subtypeRestr hU).source →
          G i z = G j ((e j).subtypeRestr hU (((e i).subtypeRestr hU).symm z)) *
            LinearMap.det (fderiv ℂ ((e j).subtypeRestr hU ∘ ((e i).subtypeRestr hU).symm)
              z).toLinearMap ^ p) {x : X} (hxU : x ∈ U)
    (hx : ∀ i, x ∈ (e i).source → G i (e i x) ≠ 0) :
    ∃ G' : Fin m → Cn n → ℂ,
      (∀ i, ContDiffOn ℂ ω (G' i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          G' i z = G' j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) ∧
      ∀ i, x ∈ (e i).source → G' i (e i x) ≠ 0 := by
  classical
  refine ⟨fun i z => if (e i).symm z ∈ U then G i z else 0, fun i => ⟨fun z hz => ?_,
    fun z hz j hj => ?_⟩, fun i hi => ?_⟩
  · by_cases hzU : (e i).symm z ∈ U
    · have hz' : z ∈ ((e i).subtypeRestr hU).target := (restr_mem_target (e i) hU).2 ⟨hz, hzU⟩
      have hnhds := ((e i).subtypeRestr hU).open_target.mem_nhds hz'
      refine (((hG i).1.contDiffAt hnhds).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hnhds] with y hy
      rw [if_pos ((restr_mem_target (e i) hU).1 hy).2]
    · refine (contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_).contDiffWithinAt
      have h1 : ∀ᶠ y in 𝓝 z, (e i).symm y ∈ (U : Set X)ᶜ :=
        ((e i).continuousAt_symm hz).eventually_mem (hUc.isOpen_compl.mem_nhds hzU)
      filter_upwards [h1] with y hy
      exact if_neg hy
  · have h1 : (e j).symm (e j ((e i).symm z)) = (e i).symm z := (e j).left_inv hj
    beta_reduce
    rw [h1]
    by_cases hzU : (e i).symm z ∈ U
    · have hz' : z ∈ ((e i).subtypeRestr hU).target := (restr_mem_target (e i) hU).2 ⟨hz, hzU⟩
      rw [if_pos hzU, if_pos hzU, (hG i).2 z hz' j ((restr_mem_source e hU hz').2 hj)]
      have h2 := restr_trans e hU i j hz'
      rw [h2.fderiv_eq]
      have h3 := h2.eq_of_nhds
      simp only [Function.comp_apply] at h3
      rw [h3]
    · rw [if_neg hzU, if_neg hzU, zero_mul]
  · beta_reduce
    rw [(e i).left_inv hi, if_pos hxU]
    exact hx i hi

lemma isOpen_component {X : Type} [TopologicalSpace X] {n m : ℕ} {e : Charts X n m}
    (he : ComplexAtlas e) (x : X) : IsOpen (connectedComponent x) := by
  choose c hc using he.1
  letI cs : ChartedSpace (Cn n) X :=
    { atlas := Set.range e
      chartAt := fun x => e (c x)
      mem_chart_source := hc
      chart_mem_atlas := fun x => ⟨c x, rfl⟩ }
  haveI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (Cn n) X
  exact isOpen_connectedComponent
/-- If the canonical class is numerically trivial, then the volume of `K + ε w` is `O(ε ^ n)`. -/
lemma bound_zero {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
    {e : Charts X n m} (he : ComplexAtlas e) {w h : Potentials n m} (hw : Kahler e w)
    (hh : CanonicalWeights e h) (hz : ZeroTopIntegral e h) {u : X → ℝ} (hu : Smooth e u)
    (hu0 : ∀ i, ∀ z ∈ (e i).target, levi (h i) z + levi (u ∘ (e i).symm) z = 0) :
    ∃ ρ : Fin m → X → ℝ,
      (∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source) ∧
      (∀ x, ∑ i, ρ i x = 1) ∧
      ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∑ i, (∫ z in (e i).target,
          ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re) ≤ C * ε ^ (n - 0) := by
  obtain ⟨ρ, hρ, hρ1, -⟩ := hz
  refine ⟨ρ, hρ, hρ1, ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (w i) z).det.re,
    fun ε _ _ => ?_⟩
  obtain ⟨hg1, hgt1, hadd⟩ := perturb_system he hw hh ε
  have hS := stokes_any (g := fun i => h i + ε • w i) he hρ hρ1 hg1 hgt1 hu
  have h4 : ∑ i, ∫ z in (e i).target,
      ρ i ((e i).symm z) * (levi (h i) z + ε • levi (w i) z).det.re =
      ∑ i, ∫ z in (e i).target, ρ i ((e i).symm z) * (levi (h i + ε • w i) z).det.re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine setIntegral_congr_fun (e i).open_target.measurableSet fun z hz => ?_
    beta_reduce
    rw [hadd i z hz]
  rw [h4, ← hS, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => ?_).le
  rw [← integral_mul_const]
  refine setIntegral_congr_fun (e i).open_target.measurableSet fun z hz => ?_
  have hnhds := (e i).open_target.mem_nhds hz
  have h5 : levi (h i + ε • w i + u ∘ (e i).symm) z = (ε : ℂ) • levi (w i) z := by
    rw [levi_add (((hg1 i).contDiffAt hnhds).of_le two_le_infty)
      (((hu i).contDiffAt hnhds).of_le two_le_infty), hadd i z hz, add_right_comm, hu0 i z hz,
      zero_add, Complex.coe_smul]
  beta_reduce
  rw [h5, Matrix.det_smul, Fintype.card_fin, Nat.sub_zero, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring
/-- The four steps give a pluricanonical section that does not vanish at a given point. -/
lemma semiample_at (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {n m : ℕ} {e : Charts X n m} (he : ComplexAtlas e)
    {w h : Potentials n m} (hw : Kahler e w) (hh : CanonicalWeights e h) (hnef : Nef e w h)
    (hz : ZeroTopIntegral e h) (x : X) :
    ∃ p : ℕ, 0 < p ∧ ∃ G : Fin m → Cn n → ℂ,
      (∀ i, ContDiffOn ℂ ω (G i) (e i).target ∧
        ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
          G i z = G j (e j ((e i).symm z)) *
            LinearMap.det (fderiv ℂ (e j ∘ (e i).symm) z).toLinearMap ^ p) ∧
      ∀ i, x ∈ (e i).source → G i (e i x) ≠ 0 := by
  let U : TopologicalSpace.Opens X := ⟨connectedComponent x, isOpen_component he x⟩
  have hxU : x ∈ U := mem_connectedComponent
  have hU : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUc : IsClosed (U : Set X) := isClosed_connectedComponent
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have he' := restr_atlas he hU
  have hw' := restr_kahler hw hU
  have hh' := restr_weights hh hU
  have hn' := restr_nef hnef hU
  have hz' := restr_zero he hw hh hnef hz hU hUc
  have hsrc : ∀ i, x ∈ (e i).source → (⟨x, hxU⟩ : U) ∈ ((e i).subtypeRestr hU).source := by
    intro i hi
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hi
  obtain ⟨p, hp, G, hG, i₀, z₀, hz₀, hG₀⟩ := h1 U n m _ he' w h hw' hh' hn' hz'
  have hA0 : ∃ q : ℕ, 0 < q ∧ ∃ S : Fin (0 + 1) → Fin m → Cn n → ℂ,
      (∀ l i, ContDiffOn ℂ ω (S l i) ((e i).subtypeRestr hU).target ∧
        ∀ z ∈ ((e i).subtypeRestr hU).target, ∀ j,
          ((e i).subtypeRestr hU).symm z ∈ ((e j).subtypeRestr hU).source →
          S l i z = S l j ((e j).subtypeRestr hU (((e i).subtypeRestr hU).symm z)) *
            LinearMap.det (fderiv ℂ ((e j).subtypeRestr hU ∘ ((e i).subtypeRestr hU).symm)
              z).toLinearMap ^ q) ∧
      ∃ i, ∃ z ∈ ((e i).subtypeRestr hU).target, S 0 i z ≠ 0 ∧
        LinearIndependent ℂ fun l : Fin 0 => fderiv ℂ (fun y => S l.succ i y / S 0 i y) z :=
    ⟨p, hp, fun _ => G, fun _ => hG, i₀, z₀, hz₀, hG₀, linearIndependent_empty_type⟩
  obtain ⟨k, hA, hB⟩ := (Classical.em _).elim
    (h3 n (fun d _ F _ _ _ _ m e => h2 F d m e) U m _ he' w h hw' hh' hn') fun hk => by
      obtain ⟨u, hu, hu0⟩ := h2 U n m _ he' w h h hw' hh' hn' (fun i => (hh' i).1)
        ⟨fun _ _ => 1, fun _ => 1, ⟨⟨x, hxU⟩, one_ne_zero⟩, fun i => ⟨contDiffOn_const,
          fun z _ => by rw [sub_self, mul_zero, Real.exp_zero, norm_one, mul_one]⟩⟩ hA0 hk
      exact ⟨0, hA0, bound_zero he' hw' hh' hz' hu hu0⟩
  obtain ⟨q, hq, G', hG', hx'⟩ := h4 U n m _ he' w h hw' hh' hn' k hA hB ⟨x, hxU⟩
  exact ⟨q, hq, extend_section hU hUc hG' hxU fun i hi => hx' i (hsrc i hi)⟩
/-- The four steps imply the statement. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_363769.main := by
  intro h1 h2 h3 h4 X _ _ _ n m e he w h hw hh hnef hz
  obtain ⟨P, hP, N, S, hS, hne⟩ :=
    semiample_uniform he (semiample_at h1 h2 h3 h4 he hw hh hnef hz)
  obtain ⟨f, hf, hpos⟩ := semipositive_of_sections he hh hP hS hne
  exact ⟨f, solve_of_semipositive he hh hz hf hpos⟩
end OMA.R_mo_363769_R1
