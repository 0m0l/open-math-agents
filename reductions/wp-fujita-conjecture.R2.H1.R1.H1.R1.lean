import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1

namespace OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1

open OMA.S_wp_fujita_conjecture Filter Set
open scoped Manifold ContDiff Topology BigOperators

/-- The Mittag-Leffler principal-parts criterion for the inverse power of a line
bundle. The coefficients of the negative Laurent powers are specified using the
regularized value for the leading pole and the first derivative for a double pole. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    D.sum (fun _ k => k) ≤ 2 →
    let g := adjointTransition L m
    let J := Σ x : D.support, Fin (min (D x) 2)
    let jet := fun (s : GlobalSection L g) (i : J) =>
      if i.2.val = 0 then s.val i.1 (L.chart i.1 i.1)
      else fderiv ℂ (s.val i.1) (L.chart i.1 i.1) (fun _ => 1)
    ∀ c : J → ℂ, (∀ s : GlobalSection L g, ∑ i, c i * jet s i = 0) →
    ∃ u : M → Coordinates 1 → ℂ,
      let reg := fun i p (h : Coordinates 1 → ℂ) =>
        AnalyticAt ℂ h (L.chart i p) ∧
        ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
          h z = (z 0 - (L.chart i p) 0) ^ D p * u i z
      (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      (∀ i p, p ∈ (L.chart i).source → ∃ h, reg i p h) ∧
      ∀ p : D.support, ∃ h, reg p p h ∧ ∀ j : Fin (min (D p) 2),
        c ⟨p,j⟩ = if j.val + 1 = D p then h (L.chart p p)
          else fderiv ℂ h (L.chart p p) (fun _ => 1)

/-- Finite-dimensional duality for values and first jets in a coordinate cover. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (D : M →₀ ℕ),
    let J := Σ x : D.support, Fin (min (D x) 2)
    let jet := fun (s : GlobalSection L g) (i : J) =>
      if i.2.val = 0 then s.val i.1 (L.chart i.1 i.1)
      else fderiv ℂ (s.val i.1) (L.chart i.1 i.1) (fun _ => 1)
    (¬ ∀ a b : M → ℂ, ∃ s : GlobalSection L g,
      (∀ x, D x ≠ 0 → s.val x (L.chart x x) = a x) ∧
      (∀ x, 2 ≤ D x → fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) = b x)) ↔
      ∃ c : J → ℂ, c ≠ 0 ∧ ∀ s : GlobalSection L g, ∑ i, c i * jet s i = 0

/-- Holomorphic germs are determined off any finite exceptional set. -/
lemma vanish_off_finite {S : Set (Coordinates 1)} (hs : S.Finite)
    {z : Coordinates 1} {h : Coordinates 1 → ℂ} (ha : AnalyticAt ℂ h z)
    (hz : ∀ᶠ w in 𝓝 z, w ∉ S → h w = 0) : h =ᶠ[𝓝 z] fun _ => 0 := by
  have dense : Dense Sᶜ := by rw [compl_eq_univ_sdiff]; exact dense_univ.sdiff_finite hs
  have hn := ha.eventually_analyticAt
  filter_upwards [hz.eventually_nhds,hn] with y hy hcy
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (dense y)
  have lim := hcy.continuousAt.continuousWithinAt (s := Sᶜ)
  have ez : h =ᶠ[𝓝[Sᶜ] y] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hy,self_mem_nhdsWithin] with w hw hwS
    exact hw hwS
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' ez.symm)

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R2_H1_R1.H1 := by
  classical
  intro ml dual M _ _ _ _ _ L m D hmass hno
  by_contra hfail
  obtain ⟨c,hc,hann⟩ := (dual M L (adjointTransition L m) D).mp hfail
  obtain ⟨u,htrans,hreg,hcoef⟩ := ml M L m D hmass c hann
  apply hno
  refine ⟨u,?_,htrans,hreg⟩
  by_contra! nowhere
  apply hc
  funext k
  obtain ⟨h,⟨hana,heq⟩,hcoeff⟩ := hcoef k.1
  let p : M := k.1.val
  let ch := L.chart p
  let z₀ := ch p
  have htarg : ch.target ∈ 𝓝 z₀ := ch.open_target.mem_nhds (ch.map_source (L.mem_source p))
  let S := ch '' (D.support : Set M)
  have hS : S.Finite := D.support.finite_toSet.image ch
  have hzero : ∀ᶠ z in 𝓝 z₀, z ∉ S → h z = 0 := by
    filter_upwards [htarg,heq] with z hz hregz hfree
    let x := ch.symm z
    have hx : x ∈ ch.source := ch.map_target hz
    have he : ch x = z := ch.right_inv hz
    have hxD : D x = 0 := by
      by_contra hn
      exact hfree ⟨x,Finsupp.mem_support_iff.mpr hn,he⟩
    have hh := htrans x p x hxD (L.mem_source x) hx
    rw [nowhere x hxD,mul_zero] at hh
    rw [hregz hz hxD,← he,hh,mul_zero]
  have germ := vanish_off_finite hS hana hzero
  rw [hcoeff k.2]
  split
  · exact germ.self_of_nhds
  · have hh := congrArg (fun A : Coordinates 1 →L[ℂ] ℂ => A (fun _ => 1)) (germ.fderiv_eq (𝕜 := ℂ))
    simpa using hh

end OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1
