import OMAStatements.S_mo_186013

open OMA.S_mo_186013
open scoped Manifold ContDiff Topology unitInterval
open Filter

namespace OMA.P_mo_186013

open SemiFlat

lemma mvfderiv_eq_zero_of_reduction
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold J ∞ V]
    {ι : Type} (B : Line J V ι)
    {P : Type} [TopologicalSpace P] {p : P → V} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hred : Reduction p B)
    (i j : ι) (x : V) (hxi : x ∈ B.U i) (hxj : x ∈ B.U j) (v : TangentSpace J x) :
    mvfderiv J (B.g i j) x v = 0 := by
  rcases hred with ⟨r, hnorm, hloc, hglue⟩
  rcases hsurj x with ⟨a, ha⟩
  have hai : p a ∈ B.U i := by simpa [ha] using hxi
  have haj : p a ∈ B.U j := by simpa [ha] using hxj
  have hev_p : ∀ᶠ b in 𝓝 a, B.g i j (p b) = B.g i j (p a) := by
    filter_upwards [hloc i a hai, hloc j a haj,
      hp.continuous.continuousAt.preimage_mem_nhds ((B.opened i).mem_nhds hai),
      hp.continuous.continuousAt.preimage_mem_nhds ((B.opened j).mem_nhds haj)]
      with b hbi hbj hpi hpj
    have hrj_ne : r j a ≠ 0 := by
      intro h0
      have := hnorm j a haj
      simp [h0] at this
    have h1 : r i b = B.g i j (p b) * r j b := hglue i j b hpi hpj
    have h2 : r i a = B.g i j (p a) * r j a := hglue i j a hai haj
    rw [hbi, hbj] at h1
    exact mul_right_cancel₀ hrj_ne (h1.symm.trans h2)
  have hmap_eq : Filter.map p (𝓝 a) = 𝓝 (p a) :=
    hp.isLocalHomeomorph.map_nhds_eq a
  have hev : B.g i j =ᶠ[𝓝 x] fun _ => B.g i j x := by
    rw [← ha]
    change ∀ᶠ y in 𝓝 (p a), B.g i j y = B.g i j (p a)
    rw [← hmap_eq]
    exact hev_p
  have hmf : mfderiv J 𝓘(ℝ, ℂ) (B.g i j) x = 0 := by
    rw [hev.mfderiv_eq, mfderiv_const]
  simp [mvfderiv, hmf]

end OMA.P_mo_186013

theorem OMA.solution : type_of% @OMA.S_mo_186013.main := by
  intro E _ _ H _ J V _ _ _ ι L D hcrit
  rcases hcrit with ⟨B, hreframe, P, _, p, hp, hred, hfix⟩
  have hsurj : Function.Surjective p := fun x =>
    let ⟨a, _⟩ := hfix x
    ⟨a.1, a.2⟩
  let C : SemiFlat.Connection B :=
    { A := fun _ _ => 0
      smooth := fun _ => contMDiffOn_const
      skew := fun _ _ _ _ => by simp
      glue := fun i j x hxi hxj v => by
        simp only [zero_apply, ContinuousLinearMap.zero_apply, zero_mul, mul_zero, add_zero]
        exact OMA.P_mo_186013.mvfderiv_eq_zero_of_reduction B hp hsurj hred i j x hxi hxj v }
  refine ⟨B, hreframe, C, ?_⟩
  rcases hred with ⟨r, hnorm, hloc, hglue⟩
  intro x i hxi w
  let γ : Path x x := D.orbit x
  rcases hfix x with ⟨a, ha_fix⟩
  let Γ : C(I, P) := hp.liftPath γ.toContinuousMap a.1 (γ.source.trans a.2.symm)
  have hΓ_lifts : ∀ t : I, p (Γ t) = γ t := fun t =>
    congrFun (hp.liftPath_lifts γ.toContinuousMap a.1 (γ.source.trans a.2.symm)) t
  have hΓ0 : Γ 0 = a.1 := hp.liftPath_zero γ.toContinuousMap a.1 (γ.source.trans a.2.symm)
  have hΓ1 : Γ 1 = a.1 := by
    have hmono : hp.monodromy (Path.Homotopic.Quotient.mk γ) a = a := ha_fix
    exact congrArg Subtype.val hmono
  have hria_ne : r i a.1 ≠ 0 := by
    intro h0
    have hpa : p a.1 ∈ B.U i := by
      have ha : p a.1 = x := a.2
      rwa [ha]
    have := hnorm i a.1 hpa
    simp [h0] at this
  have hCA : ∀ j y v, C.A j y v = 0 := fun _ _ _ => rfl
  have hhoriz_iff : ∀ z : ι → I → ℂ,
      SemiFlat.Horizontal C γ z ↔
        (∀ j k t, γ t ∈ B.U j → γ t ∈ B.U k → z j t = B.g j k (γ t) * z k t) ∧
        ∀ j t, γ t ∈ B.U j → ∀ᶠ (s : I) in 𝓝 t, z j s = z j t := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j t htj => ?_⟩
      filter_upwards [h2 j t htj] with s hs
      simpa [hCA] using hs.2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j t htj => ?_⟩
      filter_upwards [h2 j t htj] with s hs
      refine ⟨by simpa [hCA] using (intervalIntegrable_const (c := (0 : ℂ))), ?_⟩
      simpa [hCA] using hs
  constructor
  · let z : ι → I → ℂ := fun j t => (w / r i a.1) * r j (Γ t)
    refine ⟨z, (hhoriz_iff z).2 ⟨?_, ?_⟩, ?_⟩
    · intro j k t htj htk
      have hg := hglue j k (Γ t) (by simpa [hΓ_lifts t] using htj) (by simpa [hΓ_lifts t] using htk)
      rw [hΓ_lifts t] at hg
      dsimp only [z]
      rw [hg, mul_left_comm]
    · intro j t htj
      have htΓ : p (Γ t) ∈ B.U j := by simpa [hΓ_lifts t] using htj
      have hev := (Γ.continuous.continuousAt (x := t)).tendsto.eventually (hloc j (Γ t) htΓ)
      filter_upwards [hev] with s hs
      simp [z, hs]
    · dsimp only [z]
      rw [hΓ0, div_mul_cancel₀ _ hria_ne]
  · intro z hz hz0
    rcases (hhoriz_iff z).1 hz with ⟨hgz, hlocz⟩
    let f : I → ℂ := fun t =>
      let j := Classical.choose (B.cover (γ t))
      z j t / r j (Γ t)
    have hf_eq : ∀ t j, γ t ∈ B.U j → f t = z j t / r j (Γ t) := by
      intro t j htj
      set k := Classical.choose (B.cover (γ t))
      have htk : γ t ∈ B.U k := Classical.choose_spec (B.cover (γ t))
      change z k t / r k (Γ t) = z j t / r j (Γ t)
      have h1 : z k t = B.g k j (γ t) * z j t := hgz k j t htk htj
      have h2 : r k (Γ t) = B.g k j (γ t) * r j (Γ t) := by
        simpa [hΓ_lifts t] using
          hglue k j (Γ t) (by simpa [hΓ_lifts t] using htk) (by simpa [hΓ_lifts t] using htj)
      have hgn : B.g k j (γ t) ≠ 0 := by
        intro h0
        have := B.unitary k j (γ t) htk htj
        simp [h0] at this
      rw [h1, h2, mul_div_mul_left _ _ hgn]
    have hf_lc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      rcases B.cover (γ t) with ⟨j, htj⟩
      have htΓ : p (Γ t) ∈ B.U j := by simpa [hΓ_lifts t] using htj
      have hev_u : ∀ᶠ s in 𝓝 t, γ s ∈ B.U j :=
        γ.continuous.continuousAt.preimage_mem_nhds ((B.opened j).mem_nhds htj)
      have hev_r : ∀ᶠ s in 𝓝 t, r j (Γ s) = r j (Γ t) :=
        (Γ.continuous.continuousAt (x := t)).tendsto.eventually (hloc j (Γ t) htΓ)
      filter_upwards [hev_u, hlocz j t htj, hev_r] with s hsu hsz hsr
      rw [hf_eq s j hsu, hf_eq t j htj, hsz, hsr]
    have hf01 : f 1 = f 0 := hf_lc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    have h0 : f 0 = z i 0 / r i a.1 := by
      rw [hf_eq 0 i (by simpa [γ.source] using hxi), hΓ0]
    have h1 : f 1 = z i 1 / r i a.1 := by
      rw [hf_eq 1 i (by simpa [γ.target] using hxi), hΓ1]
    rw [h0, h1] at hf01
    have : z i 1 = z i 0 := (div_left_inj' hria_ne).mp hf01
    rw [this, hz0]
