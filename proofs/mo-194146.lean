import OMAStatements.S_mo_194146

open OMA.S_mo_194146
open Set Filter
open scoped Topology

namespace OMA.P_mo_194146

def ev {D : Set ℂ} (z : D) : Hol D →+* ℂ :=
  (Pi.evalRingHom (fun _ : D => ℂ) z).comp (holomorphicSubring D).subtype

lemma hol_ext {D : Set ℂ} {a b : Hol D} (h : ∀ z : D, ev z a = ev z b) : a = b :=
  Subtype.ext (funext h)

lemma hol_domain {D : Set ℂ} (ho : IsOpen D) (hc : IsConnected D) :
    IsDomain (Hol D) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  letI : Nontrivial (Hol D) := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : ℂ) ≠ 1) (by
    simpa only [map_zero, map_one] using congrArg (ev ⟨x, hx⟩) h)⟩⟩
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  obtain ⟨f, hf, hfa⟩ := a.property
  obtain ⟨g, hg, hgb⟩ := b.property
  have h : ∀ z ∈ D, f z * g z = 0 := by
    intro z hz
    have hh := congrArg (ev ⟨z, hz⟩) hab
    change a.val ⟨z, hz⟩ * b.val ⟨z, hz⟩ = 0 at hh
    rwa [hfa, hgb] at hh
  have hn : ∃ z ∈ D, f z ≠ 0 := by
    by_contra! hn
    apply ha
    apply hol_ext
    intro z
    exact (hfa z).trans (hn z z.property)
  obtain ⟨z, hz, hfz⟩ := hn
  have he : ∀ᶠ w in 𝓝 z, g w = (0 : ℂ) := by
    filter_upwards [ho.mem_nhds hz,
      (hf.continuousOn.continuousAt (ho.mem_nhds hz)).eventually_ne hfz] with w hw hfw
    exact (mul_eq_zero.mp (h w hw)).resolve_left hfw
  have hg0 := (hg.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected hz he
  apply hol_ext
  intro w
  exact (hgb w).trans (hg0 w.property)

lemma unit_iff {D : Set ℂ} (a : Hol D) : IsUnit a ↔ ∀ z : D, ev z a ≠ 0 := by
  constructor
  · intro ha z
    exact (ha.map (ev z)).ne_zero
  · intro ha
    obtain ⟨g, hg, hga⟩ := a.property
    have hn : ∀ z ∈ D, g z ≠ 0 := fun z hz => by
      rw [← hga ⟨z, hz⟩]
      exact ha ⟨z, hz⟩
    let b : Hol D := ⟨fun z => (g z)⁻¹, ⟨fun z => (g z)⁻¹, hg.inv hn, fun _ => rfl⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨b, hol_ext fun z => ?_⟩
    change a.val z * (g z)⁻¹ = 1
    rw [hga]
    exact mul_inv_cancel₀ (hn z z.property)

end OMA.P_mo_194146

open OMA.P_mo_194146

theorem OMA.solution : type_of% @OMA.S_mo_194146.main := by
  classical
  intro D U hoD hcD hoU hcU _ F hF hUD hn
  let f := pullback F hF hUD
  letI : IsDomain (Hol D) := hol_domain hoD hcD
  letI : IsDomain (Hol U) := hol_domain hoU hcU
  have hopen : IsOpen (F '' U) := by
    rcases (hF.analyticOnNhd hoU).is_constant_or_isOpen hcU.isPreconnected with h | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hn
      obtain ⟨w, hw⟩ := h
      exact (hxy ((hw x hx).trans (hw y hy).symm)).elim
    · exact h U Subset.rfl hoU
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨g, hg, hga⟩ := a.property
    obtain ⟨k, hk, hkb⟩ := b.property
    have hEq : ∀ z ∈ F '' U, g z = k z := by
      rintro z ⟨w, hw, rfl⟩
      have hh := congrArg (ev ⟨w, hw⟩) hab
      change a.val ⟨F w, hUD hw⟩ = b.val ⟨F w, hUD hw⟩ at hh
      rwa [hga, hkb] at hh
    obtain ⟨x, hx⟩ := hcU.nonempty
    have he : ∀ᶠ z in 𝓝 (F x), g z = k z := by
      filter_upwards [hopen.mem_nhds (mem_image_of_mem F hx)] with z hz
      exact hEq z hz
    have h := (hg.analyticOnNhd hoD).eqOn_of_preconnected_of_eventuallyEq
      (hk.analyticOnNhd hoD) hcD.isPreconnected (hUD hx) he
    exact hol_ext fun z => (hga z).trans ((h z.property).trans (hkb z).symm)
  letI : Algebra (Hol D) (Hol U) := f.toAlgebra
  have hflat : Module.Flat (Hol D) (Hol U) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a b hab
    change f a * b = 0 at hab
    exact (mul_eq_zero.mp hab).imp_left fun h => hf (h.trans (map_zero f).symm)
  change f.Flat ∧ (f.FaithfullyFlat ↔ SurjOn F U D)
  refine ⟨hflat, ?_⟩
  change Module.FaithfullyFlat (Hol D) (Hol U) ↔ _
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  have hiff (I : Ideal (Hol D)) :
      I • (⊤ : Submodule (Hol D) (Hol U)) = ⊤ ↔ I.map f = ⊤ := by
    rw [Ideal.smul_top_eq_map]
    exact Submodule.restrictScalars_eq_top_iff _ _ _
  simp only [hflat, true_and]
  constructor
  · intro h z hz
    by_contra hnz
    let a : Hol D := ⟨fun w => w.val - z,
      ⟨fun w => w - z, differentiableOn_id.sub (differentiableOn_const z), fun _ => rfl⟩⟩
    have hna : ¬ IsUnit a := fun hu => (unit_iff a).mp hu ⟨z, hz⟩ (sub_self z)
    have huf : IsUnit (f a) := (unit_iff _).mpr fun w => by
      change F w - z ≠ 0
      exact sub_ne_zero.mpr fun e => hnz ⟨w, w.property, e⟩
    have hh := h (Ideal.span {a}) (fun e => hna (Ideal.span_singleton_eq_top.mp e))
    apply hh
    apply (hiff _).mpr
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact huf
  · intro hs I hI hi
    have hi := (hiff I).mp hi
    rw [← Ideal.span_eq I, Ideal.map_span] at hi
    obtain ⟨s, hsI, hst⟩ := (Ideal.span_eq_top_iff_finite _).mp hi
    obtain ⟨t, htI, htfin, hts⟩ := s.finite_toSet.exists_subset_finite_image_eq hsI
    have hp : (Ideal.span t).IsPrincipal := IsBezout.isPrincipal_of_FG _ (Submodule.fg_span htfin)
    obtain ⟨a, ha⟩ := hp.principal
    have hle : Ideal.span t ≤ I := Ideal.span_le.mpr htI
    have hmap : (Ideal.span t).map f = ⊤ := by
      rw [Ideal.map_span, hts, hst]
    rw [ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at hmap
    have hua : IsUnit a := (unit_iff a).mpr fun z => by
      obtain ⟨w, hw, he⟩ := hs z.property
      have hv := (unit_iff _).mp hmap ⟨w, hw⟩
      change a.val ⟨F w, hUD hw⟩ ≠ 0 at hv
      have hzz : (⟨F w, hUD hw⟩ : D) = z := Subtype.ext he
      rwa [hzz] at hv
    rw [ha] at hle
    change Ideal.span {a} ≤ I at hle
    rw [Ideal.span_singleton_eq_top.mpr hua] at hle
    exact hI (top_le_iff.mp hle)
