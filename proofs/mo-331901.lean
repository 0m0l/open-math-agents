import OMAStatements.S_mo_331901

open OMA.S_mo_331901
open Filter Topology

namespace OMA.P_mo_331901

noncomputable def lift (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : O0 :=
  ⟨f, ⟨f, hf, rfl⟩⟩

noncomputable def z : O0 := lift id analyticAt_id

lemma from_rep (a : O0) : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f 0, a = lift f hf := by
  obtain ⟨f, hf, e⟩ := a.property
  exact ⟨f, hf, Subtype.ext e.symm⟩

lemma eq_lift {f g : ℂ → ℂ} {hf : AnalyticAt ℂ f 0} {hg : AnalyticAt ℂ g 0}
    (e : f =ᶠ[𝓝 0] g) : lift f hf = lift g hg :=
  Subtype.ext (Germ.coe_eq.mpr e)

lemma mem_m (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    lift f hf ∈ m0 ↔ f 0 = 0 := by
  rfl

lemma order_dvd (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    z ^ k ∣ lift f hf ↔ (k : ℕ∞) ≤ analyticOrderAt f 0 := by
  rw [natCast_le_analyticOrderAt hf]
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨g, hg, rfl⟩ := from_rep a
    refine ⟨g, hg, ?_⟩
    have E := congrArg Subtype.val e
    change (f : Germ (𝓝 (0 : ℂ)) ℂ) =
      ((fun t : ℂ => t ^ k * g t) : Germ (𝓝 (0 : ℂ)) ℂ) at E
    filter_upwards [Germ.coe_eq.mp E] with t ht
    simpa [smul_eq_mul] using ht
  · rintro ⟨g, hg, e⟩
    refine ⟨lift g hg, Subtype.ext ?_⟩
    change (f : Germ (𝓝 (0 : ℂ)) ℂ) =
      ((fun t : ℂ => t ^ k * g t) : Germ (𝓝 (0 : ℂ)) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [e] with t ht
    simpa [smul_eq_mul] using ht

lemma m_principal : m0 = Ideal.span {z} := by
  ext a
  obtain ⟨f, hf, rfl⟩ := from_rep a
  rw [mem_m, Ideal.mem_span_singleton, ← pow_one z, order_dvd]
  simpa [Order.one_le_iff_ne_zero] using hf.analyticOrderAt_ne_zero.symm

lemma lift_unit (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hne : g 0 ≠ 0) :
    IsUnit (lift g hg) := by
  rw [isUnit_iff_dvd_one]
  refine ⟨lift (fun t => (g t)⁻¹) (hg.inv hne), Subtype.ext ?_⟩
  change ((fun _ : ℂ => (1 : ℂ)) : Germ (𝓝 (0 : ℂ)) ℂ) =
    ((fun t : ℂ => g t * (g t)⁻¹) : Germ (𝓝 (0 : ℂ)) ℂ)
  apply Germ.coe_eq.mpr
  have he : ∀ᶠ t in 𝓝 0, g t ≠ 0 := hg.continuousAt.eventually_ne hne
  filter_upwards [he] with t ht
  simp [ht]

lemma pull_z (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    pullback f hf h0 z = lift f hf := by
  apply Subtype.ext
  rfl

lemma map_m (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    Ideal.map (pullback f hf h0) m0 = Ideal.span {lift f hf} := by
  rw [m_principal, Ideal.map_span, Set.image_singleton, pull_z]

lemma map_eq (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (n : ℕ)
    (hn : analyticOrderAt f 0 = n) :
    Ideal.map (pullback f hf h0) m0 = m0 ^ n := by
  obtain ⟨g, hg, hne, e⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  have h : lift f hf = z ^ n * lift g hg := by
    apply Subtype.ext
    change (f : Germ (𝓝 (0 : ℂ)) ℂ) =
      ((fun t : ℂ => t ^ n * g t) : Germ (𝓝 (0 : ℂ)) ℂ)
    apply Germ.coe_eq.mpr
    filter_upwards [e] with t ht
    simpa [smul_eq_mul] using ht
  rw [map_m, m_principal, Ideal.span_singleton_pow, h,
    Ideal.span_singleton_mul_right_unit (lift_unit g hg hne)]

end OMA.P_mo_331901

open OMA.P_mo_331901

theorem OMA.solution : type_of% @OMA.S_mo_331901.main := by
  constructor
  · intro f hf h0 n hn
    refine ⟨map_eq f hf h0 n hn, fun k => ?_⟩
    rw [map_m, m_principal, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton, order_dvd, hn, ENat.natCast_le_natCast]
  · intro r hr hf h0
    apply map_eq
    exact hf.analyticOrderAt_eq_natCast.mpr ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp [smul_eq_mul]⟩
