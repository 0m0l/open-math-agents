import OMAStatements.S_mo_194146

open OMA.S_mo_194146
open Set Filter
open scoped Topology

namespace OMA.P_mo_194146

private def evaluation {D : Set ℂ} (z : D) : Hol D →+* ℂ where
  toFun f := f.val z
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem hol_ext {D : Set ℂ} {a b : Hol D}
    (h : ∀ z, evaluation z a = evaluation z b) : a = b :=
  Subtype.ext (funext h)

private theorem hol_isDomain {D : Set ℂ} (hD : IsOpen D) (hcD : IsConnected D) :
    IsDomain (Hol D) := by
  obtain ⟨z, hz⟩ := hcD.nonempty
  letI : Nontrivial (Hol D) :=
    ⟨0, 1, fun h => zero_ne_one (congrArg (evaluation ⟨z, hz⟩) h)⟩
  letI : NoZeroDivisors (Hol D) := ⟨by
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have nex : ∃ x : D, evaluation x a ≠ 0 := by
      by_contra! h
      exact ha (hol_ext h)
    obtain ⟨x, hx⟩ := nex
    obtain ⟨f, hf, hfa⟩ := a.property
    obtain ⟨g, hg, hgb⟩ := b.property
    have hfx : f x ≠ 0 := by simpa [evaluation, hfa x] using hx
    have hne : ∀ᶠ t in 𝓝 (x : ℂ), f t ≠ 0 :=
      ((hf x x.property).continuousWithinAt.continuousAt (hD.mem_nhds x.property))
        (isOpen_ne.mem_nhds hfx)
    have he : g =ᶠ[𝓝 (x : ℂ)] (fun _ => 0) := by
      filter_upwards [hne, hD.mem_nhds x.property] with t ht hn
      have hp : f t * g t = 0 := by
        have h := congrArg (evaluation (⟨t, hn⟩ : D)) hab
        simp only [map_mul, map_zero] at h
        change a.val ⟨t, hn⟩ * b.val ⟨t, hn⟩ = 0 at h
        rwa [hfa ⟨t, hn⟩, hgb ⟨t, hn⟩] at h
      exact (mul_eq_zero.mp hp).resolve_left ht
    have hgz := (hg.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hcD.isPreconnected x.property he
    apply hol_ext
    intro y
    exact (hgb y).trans (hgz y.property)⟩
  exact NoZeroDivisors.to_isDomain (Hol D)

private theorem isUnit_iff_no_zero {D : Set ℂ} (a : Hol D) :
    IsUnit a ↔ ∀ z, evaluation z a ≠ 0 := by
  constructor
  · intro ha z
    exact (ha.map (evaluation z)).ne_zero
  · intro ha
    obtain ⟨g, hg, hga⟩ := a.property
    have hn (z : ℂ) (hz : z ∈ D) : g z ≠ 0 := by
      exact hga ⟨z, hz⟩ ▸ ha ⟨z, hz⟩
    let b : Hol D := ⟨fun z => (a.val z)⁻¹,
      ⟨fun z => (g z)⁻¹, hg.inv hn, fun z => congrArg Inv.inv (hga z)⟩⟩
    apply IsUnit.of_mul_eq_one b
    apply hol_ext
    intro z
    exact mul_inv_cancel₀ (ha z)

private theorem pullback_injective {D U : Set ℂ}
    (hD : IsOpen D) (hcD : IsConnected D) (hU : IsOpen U) (hcU : IsConnected U)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U) (hUD : MapsTo F U D)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y) :
    Function.Injective (pullback F hF hUD) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  have hopen : IsOpen (F '' U) := by
    rcases (hF.analyticOnNhd hU).is_constant_or_isOpen hcU.isPreconnected with h | h
    · obtain ⟨w, hw⟩ := h
      exact False.elim (hxy ((hw x hx).trans (hw y hy).symm))
    · exact h U subset_rfl hU
  intro a b hab
  obtain ⟨f, hf, hfa⟩ := a.property
  obtain ⟨g, hg, hgb⟩ := b.property
  have he : f =ᶠ[𝓝 (F x)] g := by
    filter_upwards [hopen.mem_nhds (mem_image_of_mem F hx)] with t ht
    obtain ⟨w, hw, rfl⟩ := ht
    have h := congrArg (evaluation (⟨w, hw⟩ : U)) hab
    change a.val ⟨F w, hUD hw⟩ = b.val ⟨F w, hUD hw⟩ at h
    exact (hfa _).symm.trans (h.trans (hgb _))
  have heq := (hf.analyticOnNhd hD).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hD) hcD.isPreconnected (hUD hx) he
  apply hol_ext
  intro z
  exact (hfa z).trans ((heq z.property).trans (hgb z).symm)

private theorem unit_criterion {R S : Type*} [CommRing R] [CommRing S] [IsBezout R]
    (φ : R →+* S) (hi : Function.Injective φ) (hf : φ.Flat) :
    φ.FaithfullyFlat ↔ ∀ a, IsUnit (φ a) → IsUnit a := by
  classical
  letI : Algebra R S := φ.toAlgebra
  change Module.FaithfullyFlat R S ↔ _
  change Module.Flat R S at hf
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  have hmap (I : Ideal R) :
      I • (⊤ : Submodule R S) = ⊤ ↔ I.map φ = ⊤ := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff]
    rfl
  constructor
  · intro ⟨_, h⟩ a ha
    apply Ideal.span_singleton_eq_top.mp
    apply h
    apply (hmap _).mpr
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact ha
  · intro h
    refine ⟨hf, fun I hI => ?_⟩
    have ht := (hmap I).mp hI
    rw [← Ideal.span_eq I, Ideal.map_span] at ht
    obtain ⟨v, hv, hvtop⟩ := (Ideal.span_eq_top_iff_finite _).mp ht
    let w := v.preimage φ hi.injOn
    let J : Ideal R := Ideal.span (w : Set R)
    have hJI : J ≤ I := by
      apply Ideal.span_le.mpr
      intro x hx
      have hx' : φ x ∈ v := Finset.mem_preimage.mp hx
      obtain ⟨y, hy, he⟩ := hv hx'
      exact hi he ▸ hy
    have hmaptop : J.map φ = ⊤ := by
      change (Ideal.span (w : Set R)).map φ = ⊤
      rw [Ideal.map_span]
      apply top_unique
      rw [← hvtop]
      apply Ideal.span_mono
      intro z hz
      obtain ⟨x, _, rfl⟩ := hv hz
      exact ⟨x, Finset.mem_preimage.mpr hz, rfl⟩
    letI : J.IsPrincipal := IsBezout.isPrincipal_of_FG J ⟨w, rfl⟩
    let g := Submodule.IsPrincipal.generator J
    have hg : Ideal.span ({g} : Set R) = J := Ideal.span_singleton_generator J
    rw [← hg, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at hmaptop
    have hJtop : J = ⊤ := hg ▸ Ideal.span_singleton_eq_top.mpr (h g hmaptop)
    exact top_unique (hJtop ▸ hJI)

theorem application {D U : Set ℂ}
    (hD : IsOpen D) (hcD : IsConnected D) (hU : IsOpen U) (hcU : IsConnected U)
    [IsBezout (Hol D)]
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U) (hUD : MapsTo F U D)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y) :
    (pullback F hF hUD).Flat ∧
      ((pullback F hF hUD).FaithfullyFlat ↔ SurjOn F U D) := by
  let φ := pullback F hF hUD
  have hi : Function.Injective φ := pullback_injective hD hcD hU hcU F hF hUD hnc
  letI : IsDomain (Hol D) := hol_isDomain hD hcD
  letI : IsDomain (Hol U) := hol_isDomain hU hcU
  letI : Algebra (Hol D) (Hol U) := φ.toAlgebra
  letI : Module.IsTorsionFree (Hol D) (Hol U) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have hf : φ.Flat := by
    change Module.Flat (Hol D) (Hol U)
    exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  refine ⟨hf, ?_⟩
  rw [unit_criterion φ hi hf]
  constructor
  · intro hu y hy
    by_contra hn
    let a : Hol D := ⟨fun z => z.val - y,
      ⟨fun z => z - y, differentiableOn_id.sub (differentiableOn_const y), fun _ => rfl⟩⟩
    have hau : IsUnit (φ a) := by
      apply (isUnit_iff_no_zero (φ a)).mpr
      intro z hz
      change F z.val - y = 0 at hz
      exact hn ⟨z, z.property, sub_eq_zero.mp hz⟩
    have hbad := (isUnit_iff_no_zero a).mp (hu a hau) ⟨y, hy⟩
    exact hbad (sub_self y)
  · intro hs a ha
    apply (isUnit_iff_no_zero a).mpr
    intro z hz
    obtain ⟨w, hw, he⟩ := hs z.property
    have hh := (isUnit_iff_no_zero (φ a)).mp ha ⟨w, hw⟩
    apply hh
    change a.val ⟨F w, hUD hw⟩ = 0
    have hz' : (⟨F w, hUD hw⟩ : D) = z := Subtype.ext he
    exact hz' ▸ hz

end OMA.P_mo_194146

theorem OMA.solution : type_of% @OMA.S_mo_194146.main :=
  OMA.P_mo_194146.application
