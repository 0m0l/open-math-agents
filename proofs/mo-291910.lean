import OMAStatements.S_mo_291910
import Mathlib.Order.Interval.Set.Infinite

open OMA.S_mo_291910 MvPolynomial Matrix Filter Topology
open scoped ComplexOrder

namespace OMA.P_mo_291910

lemma map_cross {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (a b : N → K) :
    (fun i => f ((a ⨯₃ b) i)) = (fun i => f (a i)) ⨯₃ (fun i => f (b i)) := by
  funext i
  fin_cases i <;> simp [cross_apply]

lemma map_horizontal {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (z b w : N → K) :
    (fun i => f (horizontal z b w i)) =
      horizontal (fun i => f (z i)) (fun i => f (b i)) (fun i => f (w i)) := by
  funext i
  simp only [horizontal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    RingHom.map_dotProduct, Function.comp_def]

lemma eval_subst (A : Form) (p : N → R) (x : Var → ℂ) :
    (fun i => eval x (substitute A p i)) = coeffs A (fun i => eval x (p i)) := by
  funext i
  exact (eval₂Hom_bind₁ (RingHom.id ℂ) x p (A i))

lemma eval_test (A : Form) (x : Var → ℂ) (z b u : V)
    (hz : (fun i => eval x (Z i)) = z) (hb : (fun i => eval x (B i)) = b)
    (hu : (fun i => eval x (U i)) = u) :
    let h := horizontal z b (coeffs A z ⨯₃ u)
    eval x (test A) = coeffs A (z + h) ⬝ᵥ h := by
  let p := horizontal Z B (substitute A Z ⨯₃ U)
  have hp : (fun i => eval x (p i)) = horizontal z b (coeffs A z ⨯₃ u) := by
    dsimp only [p]
    rw [map_horizontal, map_cross, eval_subst, hz, hb, hu]
  change eval x (substitute A (Z + p) ⬝ᵥ p) = _
  rw [RingHom.map_dotProduct]
  simp only [Function.comp_def, eval_subst, Pi.add_apply, map_add]
  rw [hp]
  have hadd : (fun i => eval x (Z i) + eval x (p i)) = z + horizontal z b (coeffs A z ⨯₃ u) :=
    congrArg₂ (· + ·) hz hp
  rw [hadd]

lemma line_zero (A : Form) (z v : V)
    (h : ∀ᶠ t : ℝ in 𝓝 0, coeffs A (z + (t : ℂ) • v) ⬝ᵥ v = 0) :
    coeffs A (z + v) ⬝ᵥ v = 0 := by
  let x : N → Polynomial ℂ := fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)
  let p : Polynomial ℂ := (fun i => eval₂Hom Polynomial.C x (A i)) ⬝ᵥ (fun i => Polynomial.C (v i))
  have he (c : ℂ) : p.eval c = coeffs A (z + c • v) ⬝ᵥ v := by
    let f := Polynomial.evalRingHom c
    have hf : f.comp Polynomial.C = RingHom.id ℂ := by
      ext a
      exact Polynomial.eval_C
    change f p = _
    dsimp only [p]
    rw [RingHom.map_dotProduct]
    simp only [Function.comp_def, map_eval₂Hom, hf]
    have hx (i : N) : f (x i) = (z + c • v) i := by
      simp [f, x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    simp only [hx, OMA.S_mo_291910.coeffs]
    congr 1
    funext i
    exact Polynomial.eval_C
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.Ioo_infinite hε).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change p.eval (t : ℂ) = 0
    rw [he]
    apply hball
    simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht.1] using ht.2
  simpa [hp] using (he 1).symm

lemma tangent_test (A : Form) (euler : ∀ z : V, coeffs A z ⬝ᵥ z = 0)
    (hFS : FS A) (z u : V) :
    let h := horizontal z (star z) (coeffs A z ⨯₃ u)
    coeffs A (z + h) ⬝ᵥ h = 0 := by
  by_cases hz : z = 0
  · subst z
    simp [horizontal]
  by_cases ha : coeffs A z = 0
  · simp [ha, horizontal]
  let v := horizontal z (star z) (coeffs A z ⨯₃ u)
  have hv₁ : star z ⬝ᵥ v = 0 := by
    simp [v, horizontal, smul_eq_mul, mul_comm]
  have hv₂ : coeffs A z ⬝ᵥ v = 0 := by
    simp [v, horizontal, dot_self_cross, euler]
  exact line_zero A z v (hFS z v hz ha hv₁ hv₂)

lemma direction (A : Form) (z v : V) (hz : z ≠ 0) (ha : coeffs A z ≠ 0)
    (hv₁ : star z ⬝ᵥ v = 0) (hv₂ : coeffs A z ⬝ᵥ v = 0) (c : ℂ) :
    ∃ u : V, horizontal z (star z) (coeffs A z ⨯₃ u) = c • v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, coeffs A z i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let s := star z ⬝ᵥ z
  let w := (c / s) • v
  let e : V := Pi.single i (coeffs A z i)⁻¹
  have hs : s ≠ 0 := fun h => hz (dotProduct_star_self_eq_zero.mp h)
  have he : coeffs A z ⬝ᵥ e = 1 := by simp [e, dotProduct_single, hi]
  have hw₁ : star z ⬝ᵥ w = 0 := by simp [w, hv₁]
  have hw₂ : w ⬝ᵥ coeffs A z = 0 := by simp [w, dotProduct_comm v, hv₂]
  refine ⟨w ⨯₃ e, ?_⟩
  rw [cross_cross_eq_smul_sub_smul', he, hw₂]
  simp only [one_smul, zero_smul, sub_zero]
  rw [horizontal, hw₁, zero_smul, sub_zero]
  change s • ((c / s) • v) = c • v
  rw [smul_smul, mul_comm s, div_mul_cancel₀ _ hs]

end OMA.P_mo_291910

open OMA.P_mo_291910

theorem OMA.solution : type_of% @OMA.S_mo_291910.main := by
  intro A d hom euler
  constructor
  · intro hFS
    let S : Set ℂ := Set.range ((↑) : ℝ → ℂ)
    have hS : S.Infinite := Set.infinite_range_of_injective Complex.ofReal_injective
    apply MvPolynomial.funext_set (fun _ => S) (fun _ => hS)
    intro x hx
    let z : V := fun i => eval x (Z i)
    have hb : (fun i => eval x (B i)) = star z := by
      funext i
      obtain ⟨a, ha⟩ := hx (.inl i) (Set.mem_univ _)
      obtain ⟨b, hb⟩ := hx (.inr (.inl i)) (Set.mem_univ _)
      simp [B, z, Z, ← ha, ← hb, Pi.star_apply, Complex.star_def, sub_eq_add_neg]
    rw [eval_test A x z (star z) (fun i => eval x (U i)) rfl hb rfl, map_zero]
    exact tangent_test A euler hFS _ _
  · intro h z v hz ha hv₁ hv₂
    apply Filter.Eventually.of_forall
    intro t
    obtain ⟨u, hu⟩ := direction A z v hz ha hv₁ hv₂ (t : ℂ)
    let x : Var → ℂ := Sum.elim (fun i => (z i).re) (Sum.elim (fun i => (z i).im) u)
    have hZ : (fun i => eval x (Z i)) = z := by
      funext i
      simpa [Z, x, mul_comm Complex.I] using Complex.re_add_im (z i)
    have hB : (fun i => eval x (B i)) = star z := by
      funext i
      have hi := congrArg (star : ℂ → ℂ) (congrFun hZ i)
      simpa [B, Z, x, Complex.star_def, Pi.star_apply, sub_eq_add_neg] using hi
    have hU : (fun i => eval x (U i)) = u := by
      funext i
      simp [U, x]
    have ht := eval_test A x z (star z) u hZ hB hU
    dsimp only at ht
    rw [hu, h, map_zero, dotProduct_smul] at ht
    by_cases hzero : t = 0
    · simpa [hzero] using hv₂
    · exact (mul_eq_zero.mp ht.symm).resolve_left (by exact_mod_cast hzero)
