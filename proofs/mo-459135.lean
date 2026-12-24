import OMAStatements.S_mo_459135
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open OMA.S_mo_459135

namespace OMA.P_mo_459135

variable {X : Type*} [MeasurableSpace X]

def Costs (a b : Measure X) (f : X × X → ℝ) : Set ℝ :=
  {c | ∃ γ : Measure (X × X), γ.map Prod.fst = a ∧ γ.map Prod.snd = b ∧ c = ∫ p, f p ∂γ}

lemma costs_nonempty (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (f : X × X → ℝ) : (Costs a b f).Nonempty :=
  ⟨_, a.prod b, by simp, by simp, rfl⟩

lemma costs_bdd {a b : Measure X} {f : X × X → ℝ} (hf : ∀ p, 0 ≤ f p) :
    BddBelow (Costs a b f) := by
  refine ⟨0, ?_⟩
  rintro c ⟨γ, _, _, rfl⟩
  exact integral_nonneg hf

lemma costs_iso {a b : Measure X} {f g : X × X → ℝ} (e : ℝ ≃o ℝ)
    (h : ∀ γ : Measure (X × X), γ.map Prod.fst = a → γ.map Prod.snd = b →
      (∫ p, g p ∂γ) = e (∫ p, f p ∂γ)) :
    Costs a b g = e '' Costs a b f := by
  ext c
  constructor
  · rintro ⟨γ, h₁, h₂, rfl⟩
    exact ⟨_, ⟨γ, h₁, h₂, rfl⟩, (h γ h₁ h₂).symm⟩
  · rintro ⟨_, ⟨γ, h₁, h₂, rfl⟩, rfl⟩
    exact ⟨γ, h₁, h₂, (h γ h₁ h₂).symm⟩

lemma costs_le {a b : Measure X} {f g : X × X → ℝ}
    (hb : BddBelow (Costs a b f)) (hn : (Costs a b g).Nonempty)
    (h : ∀ γ : Measure (X × X), γ.map Prod.fst = a → γ.map Prod.snd = b →
      (∫ p, f p ∂γ) ≤ ∫ p, g p ∂γ) : sInf (Costs a b f) ≤ sInf (Costs a b g) := by
  apply le_csInf hn
  rintro c ⟨γ, h₁, h₂, rfl⟩
  exact (csInf_le hb ⟨γ, h₁, h₂, rfl⟩).trans (h γ h₁ h₂)

lemma coupling_int [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    {a b : Measure X} [IsProbabilityMeasure a] {K : Set X} (hK : IsCompact K)
    (ha : a Kᶜ = 0) (hb : b Kᶜ = 0) {γ : Measure (X × X)}
    (h₁ : γ.map Prod.fst = a) (h₂ : γ.map Prod.snd = b)
    {f : X × X → ℝ} (hf : Continuous f) : Integrable f γ := by
  letI : IsProbabilityMeasure (γ.map Prod.fst) := h₁ ▸ inferInstance
  letI : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map Prod.fst
  have hfst : ∀ᵐ p ∂γ, p.1 ∈ K :=
    (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp (h₁.symm ▸ ha)
  have hsnd : ∀ᵐ p ∂γ, p.2 ∈ K :=
    (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp (h₂.symm ▸ hb)
  have hmem : ∀ᵐ p ∂γ, p ∈ K ×ˢ K := hfst.and hsnd
  have hi := hf.continuousOn.integrableOn_compact (μ := γ) (hK.prod hK)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hi

lemma costs_push {a b : Measure X} {f : X × X → ℝ} {T S : X → X}
    (hT : Measurable T) (hS : Measurable S) (hl : Function.LeftInverse S T)
    (hr : Function.RightInverse S T) (hf : Measurable f) :
    Costs (a.map T) b f = Costs a b (fun p => f (T p.1, p.2)) := by
  have push (U : X → X) (hU : Measurable U) (γ : Measure (X × X)) :
      let P : X × X → X × X := fun p => (U p.1, p.2)
      ((γ.map P).map Prod.fst = (γ.map Prod.fst).map U) ∧
      ((γ.map P).map Prod.snd = γ.map Prod.snd) ∧
      (∫ p, f p ∂(γ.map P)) = ∫ p, f (U p.1, p.2) ∂γ := by
    dsimp only
    have hp : Measurable (fun p : X × X => (U p.1, p.2)) := by fun_prop
    exact ⟨by rw [Measure.map_map measurable_fst hp, Measure.map_map hU measurable_fst]; rfl,
      by rw [Measure.map_map measurable_snd hp]; rfl,
      integral_map hp.aemeasurable hf.aestronglyMeasurable⟩
  ext c
  constructor
  · rintro ⟨γ, h₁, h₂, rfl⟩
    let P : X × X → X × X := fun p => (S p.1, p.2)
    have hp : Measurable P := by dsimp [P]; fun_prop
    obtain ⟨j₁, j₂, _⟩ := push S hS γ
    refine ⟨γ.map P, j₁.trans ?_, j₂.trans h₂, ?_⟩
    · rw [h₁, Measure.map_map hS hT, show S ∘ T = id from funext hl, Measure.map_id]
    · have hft : Measurable (fun p : X × X => f (T p.1, p.2)) := by fun_prop
      rw [integral_map hp.aemeasurable hft.aestronglyMeasurable]
      simp [P, hr.eq]
  · rintro ⟨γ, h₁, h₂, rfl⟩
    obtain ⟨j₁, j₂, j₃⟩ := push T hT γ
    exact ⟨γ.map (fun p => (T p.1, p.2)), j₁.trans (congrArg (Measure.map T) h₁),
      j₂.trans h₂, j₃.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gap_bounds (u v : E → ℝ) (T : E → E) (m L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hs : Function.Surjective T) (he : ∀ x, u x + v (T x) = inner ℝ x (T x))
    (hn : ∀ x y, 0 ≤ 2 * (u x + v y - inner ℝ x y))
    (hl : ∀ x z, u x + inner ℝ (T x) (z-x) + (m/2)*‖z-x‖^2 ≤ u z)
    (hu : ∀ x z, u z ≤ u x + inner ℝ (T x) (z-x) + (L/2)*‖z-x‖^2) (x y : E) :
    (1/L)*‖y-T x‖^2 ≤ 2*(u x + v y - inner ℝ x y) ∧
      2*(u x + v y - inner ℝ x y) ≤ (1/m)*‖y-T x‖^2 := by
  have diff (z : E) : inner ℝ z y - inner ℝ x y - inner ℝ (T x) (z-x) =
      inner ℝ (y-T x) (z-x) := by
    rw [inner_sub_left, real_inner_comm (z-x) y, inner_sub_left]
  have scale (c : ℝ) (hc : 0 < c) :
      ‖c⁻¹ • (y-T x)‖^2 = (c⁻¹)^2 * ‖y-T x‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_pow]
  constructor
  · let z := x + L⁻¹ • (y-T x)
    have hz : z-x = L⁻¹ • (y-T x) := add_sub_cancel_left x _
    have hd := diff z
    simp only [hz, real_inner_smul_right, real_inner_self_eq_norm_sq] at hd
    have h := hu x z
    simp only [hz, scale L hL, real_inner_smul_right] at h
    have hLi : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    have hcoef : L * (L⁻¹)^2 = L⁻¹ := by
      rw [pow_two, ← mul_assoc, hLi, one_mul]
    rw [one_div]
    linear_combination hn z y + 2 * h - 2 * hd + hcoef * ‖y-T x‖^2
  · obtain ⟨z, rfl⟩ := hs y
    have hd := diff z
    have h := hl x z
    have hsq := sq_nonneg ‖(z-x) - m⁻¹ • (T z-T x)‖
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (T z-T x) (z-x), scale m hm] at hsq
    have hmi : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    have hcoef : m * (m⁻¹)^2 = m⁻¹ := by
      rw [pow_two, ← mul_assoc, hmi, one_mul]
    rw [one_div]
    linear_combination m * hsq + 2 * h + 2 * he z + 2 * hd -
      2 * hmi * inner ℝ (T z-T x) (z-x) + hcoef * ‖T z-T x‖^2

lemma norm_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < a+b by linarith)]

end OMA.P_mo_459135

open OMA.P_mo_459135

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_459135.main := by
  classical
  intro d _ _ K hK a b n _ _ _ ha hb hn φ ψ hφ hψ hd ho
  let q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => ‖p.1-p.2‖^2
  let g := fun p => q p - φ p.1 - ψ p.2
  let B := (∫ x, φ x ∂b) + ∫ y, ψ y ∂n
  have hq : ∀ p, 0 ≤ q p := fun p => sq_nonneg _
  have hg : ∀ p, 0 ≤ g p := fun p => by dsimp [g, q]; linarith [hd p.1 p.2]
  have cq : Continuous q := by dsimp [q]; fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have shift : sInf (Costs b n g) = sInf (Costs b n q) - B := by
    let e := OrderIso.addRight (-B)
    rw [costs_iso e, ← e.map_csInf' (costs_nonempty b n q) (costs_bdd hq)]
    · change _ + -B = _ - B
      ring
    · intro γ j₁ j₂
      have i (f : _ → ℝ) (hf : Continuous f) :=
        coupling_int hK hb hn j₁ j₂ hf
      let f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ Prod.fst
      let f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := ψ ∘ Prod.snd
      have hf := i f₁ (hφ.comp continuous_fst)
      have hs := i f₂ (hψ.comp continuous_snd)
      change (∫ p, (q - f₁ : _ → ℝ) p - f₂ p ∂γ) = _
      have jf : (∫ x, φ x ∂(γ.map Prod.fst)) = ∫ p, f₁ p ∂γ :=
        integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable
      have js : (∫ x, ψ x ∂(γ.map Prod.snd)) = ∫ p, f₂ p ∂γ :=
        integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable
      have jq : (∫ p, (q - f₁ : _ → ℝ) p ∂γ) = (∫ p, q p ∂γ) - ∫ p, f₁ p ∂γ :=
        integral_sub (i q cq) hf
      rw [integral_sub ((i q cq).sub hf) hs, jq, ← jf, ← js, j₁, j₂]
      change _ = _ + -B
      dsimp [B]
      ring
  let D0 := sInf (Costs b n q) - sInf (Costs a n q) -
    ((∫ x, φ x ∂b) - ∫ x, φ x ∂a)
  change (D0 = sInf (Costs b n g) ∧ 0 ≤ D0) ∧ _
  change sInf (Costs a n q) = _ at ho
  have eqD : D0 = sInf (Costs b n g) := by
    dsimp only [D0]
    rw [ho, shift]
    dsimp [B]
    ring
  refine ⟨⟨eqD, eqD.symm ▸ Real.sInf_nonneg ?_⟩, ?_⟩
  · rintro c ⟨γ, _, _, rfl⟩
    exact integral_nonneg hg
  intro T m L hm hL hs he hl hu
  let u := fun x => (1/2 : ℝ)*‖x‖^2 - (1/2 : ℝ)*φ x
  let v := fun y => (1/2 : ℝ)*‖y‖^2 - (1/2 : ℝ)*ψ y
  change (∀ x, u x + v (T x) = inner ℝ x (T x)) at he
  change (∀ x z, u x + inner ℝ (T x) (z-x) + (m/2)*‖z-x‖^2 ≤ u z) at hl
  change (∀ x z, u z ≤ u x + inner ℝ (T x) (z-x) + (L/2)*‖z-x‖^2) at hu
  have gap (x y) : g (x,y) = 2*(u x + v y - inner ℝ x y) := by
    dsimp [g, q, u, v]
    rw [norm_sub_sq_real]
    ring
  have bounds (x y) := gap_bounds u v T m L hm hL hs he
    (fun x y => (gap x y) ▸ hg (x,y)) hl hu x y
  simp_rw [← gap] at bounds
  have gapT (x z) : g (x,T z) = 2*(u x - u z - inner ℝ (T z) (x-z)) := by
    rw [gap, inner_sub_right, real_inner_comm x (T z), real_inner_comm z (T z)]
    linarith [he z]
  have primal (x z) : m*‖x-z‖^2 ≤ g (x,T z) ∧ g (x,T z) ≤ L*‖x-z‖^2 := by
    rw [gapT]
    exact ⟨by linear_combination 2 * hl z x, by linear_combination 2 * hu z x⟩
  have distT (x z) : ‖T z-T x‖ ≤ L*‖x-z‖ := by
    apply norm_le_of_sq (mul_nonneg hL.le (norm_nonneg _))
    rw [mul_pow]
    have h := (bounds x (T z)).1.trans (primal x z).2
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hL] at h
    nlinarith only [h]
  have distS (x z) : ‖x-z‖ ≤ (1/m)*‖T z-T x‖ := by
    apply norm_le_of_sq (mul_nonneg (by positivity) (norm_nonneg _))
    rw [mul_pow]
    have h := (primal x z).1.trans (bounds x (T z)).2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm] at h
    rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hm)]
    nlinarith only [h]
  have hT : Continuous T := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) _).continuous
    intro x z
    change ‖T x-T z‖ ≤ L*‖x-z‖
    rw [norm_sub_rev (T x)]
    exact distT x z
  have inj : Function.Injective T := by
    intro x z h
    have hh := distS x z
    rw [h, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  let S := Function.invFun T
  have hr : Function.RightInverse S T := Function.rightInverse_invFun hs
  have hlS : Function.LeftInverse S T := Function.leftInverse_invFun inj
  have hS : Continuous S := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨1/m, by positivity⟩) _).continuous
    intro x z
    change ‖S x-S z‖ ≤ (1/m)*‖x-z‖
    simpa only [hr.eq, norm_sub_rev z x] using distS (S x) (S z)
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p => q (T p.1, p.2)
  have cw : Continuous w := by dsimp [w]; fun_prop
  have pw : ∀ p, 0 ≤ w p := fun p => hq _
  have wEq : Costs (b.map T) n q = Costs b n w :=
    costs_push hT.measurable hS.measurable hlS hr cq.measurable
  change (1/L) * sInf (Costs (b.map T) n q) ≤ D0 ∧ D0 ≤ (1/m)*sInf (Costs (b.map T) n q)
  rw [wEq, eqD]
  have scale (k : ℝ) (hk : 0 < k) :
      k * sInf (Costs b n w) = sInf (Costs b n (fun p => k*w p)) := by
    let e := OrderIso.mulLeft₀ k hk
    have hscale : Costs b n (fun p => k*w p) = e '' Costs b n w :=
      costs_iso e (fun γ _ _ => integral_const_mul k w)
    exact (e.map_csInf' (costs_nonempty b n w) (costs_bdd pw)).trans
      (congrArg sInf hscale.symm)
  rw [scale (1/L) (by positivity), scale (1/m) (by positivity)]
  have point (p : _) : (1/L)*w p ≤ g p ∧ g p ≤ (1/m)*w p := by
    simpa only [w, q, norm_sub_rev p.2] using bounds p.1 p.2
  constructor
  · apply costs_le (costs_bdd (fun p => mul_nonneg (by positivity) (pw p))) (costs_nonempty b n g)
    intro γ j₁ j₂
    refine integral_mono (coupling_int hK hb hn j₁ j₂ (continuous_const.mul cw))
      (coupling_int hK hb hn j₁ j₂ cg) (fun p => (point p).1)
  · apply costs_le (costs_bdd hg) (costs_nonempty b n _)
    intro γ j₁ j₂
    refine integral_mono (coupling_int hK hb hn j₁ j₂ cg)
      (coupling_int hK hb hn j₁ j₂ (continuous_const.mul cw)) (fun p => (point p).2)
