import OMAReductions.R_arxiv_2409_19103_R1_H1_R1
import Mathlib

/-! Combined circle-domain rigidity step, assembled from the merged length–area,
exterior-area, and rigidity proofs. Adapted in part from OpenAI `openai/math`
(Apache-2.0), as noted in the source reduction; credits to the original child-proof authors. -/

/- Adapted from OpenAI openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
namespace OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1
open Set Function Metric Bornology Filter MeasureTheory OMA.S_arxiv_2409_19103
open scoped Topology OnePoint

def H1 : Prop :=
  ∀ (G : Set Sphere) (g : Sphere → Sphere),
    IsCircleDomain G → ∞ ∈ G → IsConformalEquivalence g G (g '' G) → g ∞ = ∞ →
    (fun z : ℂ => finiteCoord (g (z : Sphere)) - z) =O[Bornology.cobounded ℂ] (fun z : ℂ => z⁻¹) →
    IsCircleDomain (g '' G) →
    let L (i : Fin 2) (y x : ℝ) : Sphere := ((if i = 0 then Complex.mk x y else Complex.mk y x : ℂ) : Sphere)
    let S (i : Fin 2) (y : ℝ) : Set ℝ := {x | L i y x ∉ G ∧ connectedComponentIn Gᶜ (L i y x) = {L i y x}}
    let T (i : Fin 2) (y x : ℝ) :=
      let w := finiteCoord (limUnder (𝓝[G] (L i y x)) g)
      if i = 0 then w.re else w.im
    (∀ i, ∀ᵐ y ∂volume, volume (T i y '' S i y) = 0) →
    let D := {z : ℂ | (z : Sphere) ∈ G}
    let f := fun z : ℂ => finiteCoord (g (z : Sphere))
    ∃ (I : Type) (_ : Countable I) (a b : I → ℂ) (r s : I → ℝ) (R : ℝ), 0 < R ∧ IsOpen D ∧ IsPreconnected D ∧ DifferentiableOn ℂ f D ∧ InjOn f D ∧
    (closedBall 0 R)ᶜ ⊆ D ∧ (D ∩ ball 0 R).Nonempty ∧
    (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ s j) ∧
    Pairwise (Disjoint on fun j => ball (a j) (r j)) ∧ (∀ j, Disjoint D (ball (a j) (r j))) ∧
    (∀ j, ball (a j) (r j) ⊆ ball 0 R) ∧ Pairwise (Disjoint on fun j => ball (b j) (s j)) ∧
    (∀ j, Disjoint (f '' D) (ball (b j) (s j))) ∧
    ∀ S : Finset I, 2 * (Real.pi * R^2) ≤ 2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑ j ∈ S, r j * s j) + 16 * (∑' j : {j // j ∉ S}, r j * s j)

def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (closedBall 0 R)ᶜ →
    InjOn f (closedBall 0 R)ᶜ → (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹) →
    volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi * R^2)

def H3 : Prop :=
  ∀ (I : Type) [Countable I] (a b : I → ℂ) (r s : I → ℝ) (R : ℝ) (D : Set ℂ) (f : ℂ → ℂ),
    0 < R → (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹) → volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi * R^2) →
    (IsOpen D ∧ IsPreconnected D ∧ DifferentiableOn ℂ f D ∧ InjOn f D ∧
    (closedBall 0 R)ᶜ ⊆ D ∧ (D ∩ ball 0 R).Nonempty ∧
    (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ s j) ∧
    Pairwise (Disjoint on fun j => ball (a j) (r j)) ∧ (∀ j, Disjoint D (ball (a j) (r j))) ∧
    (∀ j, ball (a j) (r j) ⊆ ball 0 R) ∧ Pairwise (Disjoint on fun j => ball (b j) (s j)) ∧
    (∀ j, Disjoint (f '' D) (ball (b j) (s j))) ∧
    ∀ S : Finset I, 2 * (Real.pi * R^2) ≤ 2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑ j ∈ S, r j * s j) + 16 * (∑' j : {j // j ∉ S}, r j * s j)) → ∀ z ∈ D, f z = z

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2409_19103_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ G g hG hi hg hf hn hW L S T ht
  obtain ⟨I, hI, a,b,r,s,R,hR,h⟩ := h₁ G g hG hi hg hf hn hW ht
  have he := h.2.2.2.2.1
  have ha := h₂ _ R hR (h.2.2.1.mono he) (h.2.2.2.1.mono he) hn
  have hid := h₃ I a b r s R _ _ hR hn ha h
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact hf
  | coe z =>
    have hne : g (z : Sphere) ≠ ∞ := by
      obtain ⟨k, _, _, hk, _⟩ := hg.2.2
      intro hh
      exact OnePoint.coe_ne_infty z ((hk _ hp).symm.trans ((congrArg k (hh.trans hf.symm)).trans (hk _ hi)))
    cases e : g (z : Sphere) using OnePoint.rec with
    | infty => exact (hne e).elim
    | coe w =>
      have hh := hid z hp
      change finiteCoord (g (z : Sphere)) = z at hh
      rw [e] at hh
      exact congrArg _ hh

end OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1



namespace OMA.CircleDomainLengthArea

open Set Function Metric Bornology Filter MeasureTheory OMA.S_arxiv_2409_19103
open scoped Topology OnePoint

private lemma coe_finiteCoord {p : Sphere} (hp : p ≠ ∞) : (finiteCoord p : Sphere) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  rfl

private lemma exterior_preconnected {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected ((closedBall (0 : ℂ) R)ᶜ) := by
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have h : IsPreconnected ((fun p : ℂ × ℝ => p.2 • p.1) '' (sphere (0 : ℂ) 1 ×ˢ Ioi R)) :=
    ((isPreconnected_sphere hdim (0 : ℂ) 1).prod isPreconnected_Ioi).image _ (by fun_prop)
  convert h using 1
  ext z
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, Prod.exists, mem_prod,
    mem_sphere_zero_iff_norm, mem_Ioi]
  constructor
  · intro hz
    have hz0 : ‖z‖ ≠ 0 := (hR.trans_lt hz).ne'
    refine ⟨‖z‖⁻¹ • z, ‖z‖, ⟨?_, hz⟩, ?_⟩
    · simp [inv_mul_cancel₀ hz0]
    · rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
  · rintro ⟨w, t, ⟨hw, ht⟩, rfl⟩
    simpa [norm_smul, hw, abs_of_nonneg (hR.trans ht.le)] using ht

private lemma planar_domain {G : Set Sphere} (hG : IsOpen G) (hGc : IsPreconnected G)
    (hi : ∞ ∈ G) :
    let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
    IsOpen D ∧ IsPreconnected D ∧ IsCompact Dᶜ := by
  dsimp
  let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
  have hD : IsOpen D := OnePoint.continuous_coe.isOpen_preimage _ hG
  have hK : IsCompact Dᶜ := ((OnePoint.isOpen_iff_of_mem' hi).mp hG).1
  refine ⟨hD, ?_, hK⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let E := (closedBall (0 : ℂ) (max R 1))ᶜ
  have hext : E ⊆ D := by
    change (closedBall (0 : ℂ) (max R 1))ᶜ ⊆ D
    rw [← compl_subset_compl, compl_compl]
    exact hR.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hpExt : IsPreconnected E := exterior_preconnected (by positivity)
  have extend_cover (u v : Set ℂ) (hu : IsOpen u) (hv : IsOpen v) (he : E ⊆ u)
      (hs : D ⊆ u ∪ v) (hdis : D ∩ (u ∩ v) = ∅) : D ⊆ u := by
    let u' : Set Sphere := insert ∞ (((↑) : ℂ → Sphere) '' u)
    let v' : Set Sphere := ((↑) : ℂ → Sphere) '' v
    have hu' : IsOpen u' := by
      apply (OnePoint.isOpen_iff_of_mem' (mem_insert _ _)).mpr
      have hpre : ((↑) : ℂ → Sphere) ⁻¹' u' = u := by
        ext z
        simp [u', OnePoint.coe_injective.eq_iff]
      rw [hpre]
      exact ⟨(isCompact_closedBall (0 : ℂ) (max R 1)).of_isClosed_subset hu.isClosed_compl
        (compl_subset_comm.mp he), hu⟩
    have hv' : IsOpen v' := OnePoint.isOpen_image_coe.mpr hv
    have hs' : G ⊆ u' ∪ v' := by
      intro p hp
      cases p using OnePoint.rec with
      | infty => exact Or.inl (mem_insert _ _)
      | coe z =>
        rcases hs hp with hz | hz
        · exact Or.inl (mem_insert_of_mem _ (mem_image_of_mem _ hz))
        · exact Or.inr (mem_image_of_mem _ hz)
    have hd' : G ∩ (u' ∩ v') = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro _ ⟨hz, hzu, w, hwv, rfl⟩
      have hwu : w ∈ u := by simpa [u', OnePoint.coe_injective.eq_iff] using hzu
      have hm : w ∈ D ∩ (u ∩ v) := ⟨hz, hwu, hwv⟩
      simp [hdis] at hm
    rcases (isPreconnected_iff_subset_of_disjoint.mp hGc) _ _ hu' hv' hs' hd' with h | h
    · intro z hz
      simpa [u', OnePoint.coe_injective.eq_iff] using h hz
    · exact (OnePoint.infty_notMem_image_coe (h hi)).elim
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsub hdis
  have hEi : E ∩ (u ∩ v) = ∅ :=
    subset_empty_iff.mp ((inter_subset_inter_left _ hext).trans (le_of_eq hdis))
  rcases (isPreconnected_iff_subset_of_disjoint.mp hpExt) u v hu hv (hext.trans hsub) hEi with hEu | hEv
  · exact Or.inl (extend_cover u v hu hv hEu hsub hdis)
  · exact Or.inr (extend_cover v u hv hu hEv (by simpa [union_comm] using hsub)
      (by simpa only [inter_comm v u] using hdis))

-- The finite chart computation is also used in arxiv-2409.19103.R1.H2.
private lemma finite_map {G : Set Sphere} {g : Sphere → Sphere}
    (hi : ∞ ∈ G) (hg : IsConformalEquivalence g G (g '' G)) (hf : g ∞ = ∞) :
    let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
    let f : ℂ → ℂ := fun z => finiteCoord (g (z : Sphere))
    (∀ z ∈ D, (f z : Sphere) = g (z : Sphere)) ∧
    (∀ z ∈ D, HasDerivAt f (deriv f z) z ∧ deriv f z ≠ 0) ∧ InjOn f D := by
  dsimp
  obtain ⟨k, _, _, hk, _⟩ := hg.2.2
  have hinj : InjOn g G := by
    intro x hx y hy he
    rw [← hk x hx, ← hk y hy, he]
  have hne : ∀ z : ℂ, (z : Sphere) ∈ G → g (z : Sphere) ≠ ∞ := by
    intro z hz he
    exact OnePoint.coe_ne_infty z (hinj hz hi (he.trans hf.symm))
  refine ⟨fun z hz => coe_finiteCoord (hne z hz), ?_, ?_⟩
  · intro z hz
    obtain ⟨_, d, hdn, hd⟩ := hg.1 _ hz
    simp only [chart, chartSymm, hne z hz, OnePoint.coe_ne_infty, if_false] at hd
    change HasDerivAt (fun w : ℂ => finiteCoord (g (w : Sphere))) d z at hd
    rw [hd.deriv]
    exact ⟨hd, hdn⟩
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hinj hz hw
    rw [← coe_finiteCoord (hne z hz), ← coe_finiteCoord (hne w hw)]
    exact congrArg OnePoint.some he

private lemma difference_const {A : Set ℂ} (hA : IsPreconnected A) {u v : ℂ → ℝ}
    (hu : ContinuousOn u A) (hv : ContinuousOn v A)
    (he : ∀ x ∈ A, Circle.exp (u x) = Circle.exp (v x))
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : u x - v x = u y - v y := by
  let c := 2 * Real.pi
  have hc : c ≠ 0 := by positivity
  have hm : MapsTo (fun z => (u z - v z) / c) A (range ((↑) : ℤ → ℝ)) := by
    intro z hz
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (he z hz)
    refine ⟨m, ((div_eq_iff hc).mpr ?_).symm⟩
    exact sub_eq_iff_eq_add.mpr (by simpa [c, add_comm] using hm)
  let a : A → ℤ := fun z => (hm z.2).choose
  have ha : Continuous a := by
    apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    have hcomp : ((↑) : ℤ → ℝ) ∘ a = A.domRestrict (fun z => (u z - v z) / c) := by
      funext z
      exact (hm z.2).choose_spec
    rw [hcomp, ← continuousOn_iff_continuous_domRestrict]
    exact (hu.sub hv).div_const _
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  have hax : a ⟨x, hx⟩ = a ⟨y, hy⟩ :=
    isPreconnected_univ.constant ha.continuousOn (mem_univ (⟨x, hx⟩ : A)) (mem_univ (⟨y, hy⟩ : A))
  have heq : (u x - v x) / c = (u y - v y) / c :=
    (hm hx).choose_spec.symm.trans ((congrArg ((↑) : ℤ → ℝ) hax).trans (hm hy).choose_spec)
  exact (div_left_inj' hc).mp heq

private lemma plane_open_cover_inter {A B : Set ℂ}
    (hAo : IsOpen A) (hBo : IsOpen B) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAB : A ∪ B = univ) : IsPreconnected (A ∩ B) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdis
  by_contra! h
  obtain ⟨x, hx, hxU⟩ := not_subset.mp h.1
  obtain ⟨y, hy, hyV⟩ := not_subset.mp h.2
  have hyU : y ∈ U := (hcov hy).resolve_right hyV
  have hfront : ∀ z ∈ A ∩ B, z ∉ frontier U := by
    intro z hz hzU
    have hnU : z ∉ U := fun hmem => hzU.2 (hU.interior_eq.symm ▸ hmem)
    have hzV : z ∈ V := (hcov hz).resolve_left hnU
    have hvn : A ∩ B ∩ V ∈ 𝓝 z := ((hAo.inter hBo).inter hV).mem_nhds ⟨hz, hzV⟩
    obtain ⟨w, hw, hwU⟩ := mem_closure_iff_nhds.mp hzU.1 _ hvn
    have : w ∈ (A ∩ B) ∩ (U ∩ V) := ⟨hw.1, hwU, hw.2⟩
    simp [hdis] at this
  have hd : Disjoint Aᶜ Bᶜ := by rw [disjoint_iff_inter_eq_empty, ← compl_union, hAB, compl_univ]
  obtain ⟨φ, hφA, hφB, _⟩ := exists_continuous_zero_one_of_isClosed
    hAo.isClosed_compl hBo.isClosed_compl hd
  let u : ℂ → ℝ := fun z => if z ∈ U then (2 * Real.pi) * (φ z - 1) else 0
  let v : ℂ → ℝ := fun z => if z ∈ U then (2 * Real.pi) * φ z else 0
  have hu : ContinuousOn u A := by
    apply ContinuousOn.if
    · rintro z ⟨hzA, hz⟩
      have hzB : z ∉ B := fun hBz => hfront z ⟨hzA, hBz⟩ hz
      simp [hφB hzB]
    · fun_prop
    · fun_prop
  have hv : ContinuousOn v B := by
    apply ContinuousOn.if
    · rintro z ⟨hzB, hz⟩
      have hzA : z ∉ A := fun hAz => hfront z ⟨hAz, hzB⟩ hz
      simp [hφA hzA]
    · fun_prop
    · fun_prop
  have hExp : EqOn (Circle.exp ∘ u) (Circle.exp ∘ v) (A ∩ B) := by
    intro z hz
    by_cases hzU : z ∈ U
    · apply Circle.exp_eq_exp.mpr
      refine ⟨-1, ?_⟩
      simp only [u, v, if_pos hzU, Int.cast_neg, Int.cast_one]
      ring
    · simp [u, v, hzU]
  let F : ℂ → Circle := fun z => if z ∈ A then Circle.exp (u z) else Circle.exp (v z)
  have hFA : EqOn F (Circle.exp ∘ u) A := fun z hz => if_pos hz
  have hFB : EqOn F (Circle.exp ∘ v) B := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact (if_pos hzA).trans (hExp ⟨hzA, hz⟩)
    · exact if_neg hzA
  have hF : Continuous F := by
    apply continuousOn_univ.mp
    rw [← hAB]
    exact ((Circle.exp.continuous.comp_continuousOn hu).congr hFA).union_of_isOpen
      ((Circle.exp.continuous.comp_continuousOn hv).congr hFB) hAo hBo
  obtain ⟨H, ⟨_, hH⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨F, hF⟩ x (u x) (hFA hx.1).symm
  have hexp : ∀ z, Circle.exp (H z) = F z := congrFun hH
  have h₁ := difference_const hA H.continuous.continuousOn hu
    (fun z hz => (hexp z).trans (hFA hz)) hx.1 hy.1
  have h₂ := difference_const hB H.continuous.continuousOn hv
    (fun z hz => (hexp z).trans (hFB hz)) hx.2 hy.2
  simp only [u, v, if_neg hxU, if_pos hyU] at h₁ h₂
  linarith [Real.pi_pos]

private lemma component_closed {K : Set ℂ} (hK : IsClosed K) (z : ℂ) :
    IsClosed (connectedComponentIn K z) := by
  by_cases hz : z ∈ K
  · rw [connectedComponentIn_eq_image hz]
    exact hK.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hz]
    exact isClosed_empty

private lemma component_meets_closure {D : Set ℂ} (hD : IsOpen D) (hne : D.Nonempty)
    {z : ℂ} (hz : z ∈ Dᶜ) : (connectedComponentIn Dᶜ z ∩ closure D).Nonempty := by
  let C := connectedComponentIn Dᶜ z
  have hc : IsClosed C := component_closed hD.isClosed_compl z
  by_contra h
  have hsub : C ⊆ interior Dᶜ := by
    intro w hw
    rw [interior_compl]
    exact fun hcl => h ⟨w, hw, hcl⟩
  have ho : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    exact mem_of_superset ((isOpen_interior.connectedComponentIn (x := w)).mem_nhds
      (mem_connectedComponentIn (hsub hw))) (by
        change connectedComponentIn (interior Dᶜ) w ⊆ connectedComponentIn Dᶜ z
        rw [connectedComponentIn_eq hw]
        exact connectedComponentIn_mono w interior_subset)
  have hu := (show IsClopen C from ⟨hc, ho⟩).eq_univ
    ⟨z, mem_connectedComponentIn hz⟩
  obtain ⟨w, hw⟩ := hne
  have hm : w ∈ C := hu ▸ mem_univ w
  exact (connectedComponentIn_subset _ _ hm : w ∈ Dᶜ) hw

private lemma saturated_complement_preconnected {D A : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hne : D.Nonempty) (hA : A ⊆ Dᶜ)
    (hs : ∀ z ∈ A, connectedComponentIn Dᶜ z ⊆ A) : IsPreconnected Aᶜ := by
  obtain ⟨y, hy⟩ := hne
  let F : (↑(Aᶜ : Set ℂ)) → Set ℂ := fun z => D ∪ connectedComponentIn Dᶜ z
  have hF : ∀ z, IsPreconnected (F z) := by
    intro z
    by_cases hz : (z : ℂ) ∈ D
    · simpa [F, connectedComponentIn_eq_empty (notMem_compl_iff.mpr hz)] using hc
    · obtain ⟨w, hw, hd⟩ := component_meets_closure hD ⟨y, hy⟩ hz
      have hp := hc.subset_closure (subset_insert w D) (insert_subset hd subset_closure)
      have := hp.union w (mem_insert _ _) hw isPreconnected_connectedComponentIn
      rwa [insert_union, insert_eq_of_mem (show w ∈ D ∪ connectedComponentIn Dᶜ (z : ℂ) from Or.inr hw)] at this
  have hu : Aᶜ = ⋃ z, F z := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
      by_cases h : x ∈ D
      · exact Or.inl h
      · exact Or.inr (mem_connectedComponentIn h)
    · intro hx hxA
      obtain ⟨z, hz⟩ := mem_iUnion.mp hx
      rcases hz with hx | hx
      · exact hA hxA hx
      · apply z.2
        apply hs x hxA
        rw [← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
  rw [hu]
  exact isPreconnected_iUnion ⟨y, mem_iInter.mpr fun _ => Or.inl hy⟩ hF

private lemma component_clopen_neighborhood {K : Set ℂ} (hK : IsCompact K)
    {z : ℂ} (hz : z ∈ K) {U : Set ℂ} (hU : IsOpen U)
    (hCU : connectedComponentIn K z ⊆ U) :
    ∃ A : Set K, IsClopen A ∧ (⟨z, hz⟩ : K) ∈ A ∧ Subtype.val '' A ⊆ U := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ζ : K := ⟨z, hz⟩
  let C := {A : Set K // IsClopen A ∧ ζ ∈ A}
  let E : Set K := Subtype.val ⁻¹' Uᶜ
  have hi : E ∩ (⋂ A : C, (A : Set K)) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    apply hw.1
    apply hCU
    rw [connectedComponentIn_eq_image hz]
    exact ⟨w, hw.2, rfl⟩
  obtain ⟨s, hs⟩ := (hU.isClosed_compl.preimage continuous_subtype_val).isCompact
    |>.elim_finite_subfamily_closed (fun A : C => (A : Set K)) (fun A => A.2.1.isClosed) hi
  refine ⟨⋂ A ∈ s, (A : Set K), isClopen_biInter_finset (fun A _ => A.2.1),
    mem_iInter₂.mpr (fun A _ => A.2.2), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  by_contra h
  have hm : w ∈ E ∩ ⋂ A ∈ s, (A : Set K) := ⟨h, hw⟩
  change w ∈ (Subtype.val ⁻¹' Uᶜ) ∩ ⋂ i ∈ s, (i : Set K) at hm
  rw [hs] at hm
  exact hm

private lemma component_neighborhood {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hne : D.Nonempty) (hK : IsCompact Dᶜ) {z : ℂ} (hz : z ∈ Dᶜ)
    {U : Set ℂ} (hU : IsOpen U) (hCU : connectedComponentIn Dᶜ z ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ connectedComponentIn Dᶜ z ⊆ V ∧ V ⊆ U ∧
      IsPreconnected (D ∩ V) := by
  obtain ⟨A, hA, hzA, hAU⟩ := component_clopen_neighborhood hK hz hU hCU
  let A₀ : Set ℂ := Subtype.val '' A
  let B₀ : Set ℂ := Subtype.val '' Aᶜ
  have hAc : IsClosed A₀ := hK.isClosed.isClosedMap_subtype_val _ hA.isClosed
  have hBc : IsClosed B₀ := hK.isClosed.isClosedMap_subtype_val _ hA.compl.isClosed
  have hAs : A₀ ⊆ Dᶜ := fun _ ⟨w, _, he⟩ => he ▸ w.2
  have hsat : ∀ x ∈ A₀, connectedComponentIn Dᶜ x ⊆ A₀ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [connectedComponentIn_eq_image w.2]
    exact image_mono (hA.connectedComponent_subset hw)
  have he : Dᶜ = A₀ ∪ B₀ := by
    change Dᶜ = Subtype.val '' A ∪ Subtype.val '' Aᶜ
    rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  let Q := U \ B₀
  let V := connectedComponentIn Q z
  have hQo : IsOpen Q := hU.sdiff hBc
  have hVo : IsOpen V := hQo.connectedComponentIn
  have hAQ : A₀ ⊆ Q := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hAU ⟨w, hw, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvw⟩
    exact hv (Subtype.coe_injective hvw ▸ hw)
  have hVs : V ⊆ Q := connectedComponentIn_subset _ _
  have hz0 : z ∈ A₀ := ⟨⟨z, hz⟩, hzA, rfl⟩
  have hC : connectedComponentIn Dᶜ z ⊆ V :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz)
      ((hsat z hz0).trans hAQ)
  have hAV : IsClosed (A₀ ∩ V) := by
    have hclosed : IsClosed (((↑) : Q → ℂ) ⁻¹' V) := by
      change IsClosed (Subtype.val ⁻¹' connectedComponentIn Q z)
      rw [connectedComponentIn_eq_image (hAQ hz0), preimage_image_eq _ Subtype.coe_injective]
      exact isClosed_connectedComponent
    let j : A₀ → Q := fun x => ⟨x, hAQ x.2⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have himage : ((↑) : A₀ → ℂ) '' (j ⁻¹' (((↑) : Q → ℂ) ⁻¹' V)) = A₀ ∩ V := by
      rw [show j ⁻¹' (((↑) : Q → ℂ) ⁻¹' V) = ((↑) : A₀ → ℂ) ⁻¹' V from rfl,
        Subtype.image_preimage_coe, inter_comm]
    rw [← himage]
    exact hAc.isClosedMap_subtype_val _ (hclosed.preimage hj)
  have hsat' : ∀ x ∈ A₀ ∩ V, connectedComponentIn Dᶜ x ⊆ A₀ ∩ V := by
    intro x hx
    refine subset_inter (hsat x hx.1) ?_
    have hcomp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hAs hx.1)) ((hsat x hx.1).trans hAQ)
    rwa [← connectedComponentIn_eq hx.2] at hcomp
  have cover : V ∪ (A₀ ∩ V)ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : x ∈ V
    · exact Or.inl h
    · exact Or.inr fun hx => h hx.2
  have hp := plane_open_cover_inter hVo hAV.isOpen_compl isPreconnected_connectedComponentIn
    (saturated_complement_preconnected hD hDc hne (inter_subset_left.trans hAs) hsat') cover
  refine ⟨V, hVo, hC, hVs.trans sdiff_subset, ?_⟩
  convert hp using 1
  ext x
  constructor
  · rintro ⟨hxD, hxV⟩
    exact ⟨hxV, fun hxA => hAs hxA.1 hxD⟩
  · rintro ⟨hxV, hx⟩
    refine ⟨of_not_not fun hn => ?_, hxV⟩
    change x ∈ Dᶜ at hn
    rw [he] at hn
    exact hn.elim (fun ha => hx ⟨ha, hxV⟩) (hVs hxV).2

private lemma mobius_ball {M : Mobius}
    (hM : ∞ ∉ (fun p : Sphere => M • p) '' (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)) :
    ∃ a : ℂ, ∃ r : ℝ, 0 ≤ r ∧
      ((↑) : ℂ → Sphere) ⁻¹' ((fun p : Sphere => M • p) ''
        (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)) = closedBall a r := by
  classical
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have det : a * d - b * c ≠ 0 := by
    simpa [a, b, c, d, Matrix.det_fin_two] using M.det_ne_zero
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → c * z + d ≠ 0 := by
    intro z hz h
    apply hM
    refine ⟨(z : Sphere), ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩, ?_⟩
    change M • (z : Sphere) = ∞
    rw [OnePoint.smul_some_eq_ite]
    exact if_pos h
  have hcd : ‖c‖ < ‖d‖ := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := by simpa [hc] using hden 0 (by simp)
      simpa [hc] using norm_pos_iff.mpr hd
    · by_contra! h
      apply hden (-d / c)
      · rw [norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hc), one_mul]
        exact h
      · field_simp
        ring
  let Q : Set ℂ := {w | ‖d * w - b‖ ≤ ‖a - c * w‖}
  have hQ : ((↑) : ℂ → Sphere) ⁻¹' ((fun p : Sphere => M • p) ''
        (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)) = Q := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      have hz' := mem_closedBall_zero_iff.mp hz
      change M • (z : Sphere) = (w : Sphere) at he
      rw [OnePoint.smul_some_eq_ite, if_neg (hden z hz')] at he
      have hw : w = (a * z + b) / (c * z + d) := (OnePoint.coe_injective he).symm
      have hEq : d * w - b = z * (a - c * w) := by
        have := (eq_div_iff (hden z hz')).mp hw
        linear_combination this
      change ‖d * w - b‖ ≤ ‖a - c * w‖
      rw [hEq, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hz'
    · intro hw
      change ‖d * w - b‖ ≤ ‖a - c * w‖ at hw
      have hh : a - c * w ≠ 0 := by
        intro he
        rw [he, norm_zero, norm_le_zero_iff] at hw
        apply det
        linear_combination d * he + c * hw
      let z := (d * w - b) / (a - c * w)
      have hz : ‖z‖ ≤ 1 := by
        dsimp [z]
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hh), one_mul]
        exact hw
      refine ⟨(z : Sphere), ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩, ?_⟩
      change M • (z : Sphere) = (w : Sphere)
      rw [OnePoint.smul_some_eq_ite, if_neg (hden z hz)]
      apply congrArg OnePoint.some
      apply (div_eq_iff (hden z hz)).mpr
      have hz' := (eq_div_iff hh).mp (rfl : z = (d * w - b) / (a - c * w))
      linear_combination hz'
  rw [hQ]
  let A : ℝ := Complex.normSq d - Complex.normSq c
  have hA : 0 < A := by
    dsimp [A]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg c, norm_nonneg d]
  let B : ℂ := star d * b - star c * a
  let m : ℂ := (A⁻¹ : ℝ) • B
  let C : ℝ := Complex.normSq b - Complex.normSq a
  have hmre : A * m.re = B.re := by
    simp [m, ← mul_assoc, mul_inv_cancel₀ hA.ne']
  have hmim : A * m.im = B.im := by
    simp [m, ← mul_assoc, mul_inv_cancel₀ hA.ne']
  have he (w : ℂ) :
      Complex.normSq (d * w - b) - Complex.normSq (a - c * w) =
        A * Complex.normSq (w - m) - (A * Complex.normSq m - C) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, A, B, C, Complex.star_def, Complex.conj_re,
      Complex.conj_im] at hmre hmim ⊢
    linear_combination (2 * w.re) * hmre + (2 * w.im) * hmim
  let T := Complex.normSq m - C / A
  have hmem (w : ℂ) : w ∈ Q ↔ ‖w - m‖ ^ 2 ≤ T := by
    change ‖d * w - b‖ ≤ ‖a - c * w‖ ↔ _
    rw [← sq_le_sq₀ (norm_nonneg (d*w-b)) (norm_nonneg (a-c*w)),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← sub_nonpos, he,
      ← Complex.normSq_eq_norm_sq]
    have hAT : A * T = A * Complex.normSq m - C := by dsimp [T]; field_simp
    rw [← hAT, sub_nonpos, mul_le_mul_iff_right₀ hA]
  have hQne : Q.Nonempty := by
    have hden₀ := hden 0 (by simp)
    refine ⟨(a * 0 + b) / (c * 0 + d), ?_⟩
    rw [← hQ]
    exact ⟨(0 : ℂ), ⟨0, by simp, rfl⟩, by change M • ((0 : ℂ) : Sphere) = _; rw [OnePoint.smul_some_eq_ite, if_neg hden₀]⟩
  have hT : 0 ≤ T := by
    obtain ⟨w, hw⟩ := hQne
    exact (sq_nonneg _).trans ((hmem w).mp hw)
  refine ⟨m, Real.sqrt T, Real.sqrt_nonneg _, ?_⟩
  ext w
  rw [hmem, mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt hT]

private lemma planar_components {G : Set Sphere} (hG : IsCircleDomain G) (hi : ∞ ∈ G)
    {z : ℂ} (hz : z ∉ ((↑) : ℂ → Sphere) ⁻¹' G) :
    ∃ a : ℂ, ∃ r : ℝ, 0 ≤ r ∧
      connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' G)ᶜ z = closedBall a r := by
  classical
  let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
  have he : (((↑) : ℂ → Sphere) ⁻¹' connectedComponentIn Gᶜ (z : Sphere)) =
      connectedComponentIn Dᶜ z := by
    apply le_antisymm
    · apply IsPreconnected.subset_connectedComponentIn
      · apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
        rw [image_preimage_eq_of_subset]
        · exact isPreconnected_connectedComponentIn
        · intro p hp
          apply OnePoint.ne_infty_iff_exists.mp
          intro h
          exact (connectedComponentIn_subset _ _ (h ▸ hp) : (∞ : Sphere) ∈ Gᶜ) hi
      · exact mem_connectedComponentIn hz
      · exact preimage_mono (connectedComponentIn_subset _ _)
    · intro w hw
      apply connectedComponentIn_mono _
        (show ((↑) : ℂ → Sphere) '' Dᶜ ⊆ Gᶜ from by rintro x ⟨z,hz,rfl⟩; exact hz)
      exact OnePoint.continuous_coe.continuousOn.mapsTo_connectedComponentIn
        (show z ∈ Dᶜ from hz) hw
  rw [← he]
  rcases hG.2.2 _ hz with ⟨p, hp⟩ | ⟨M, hM⟩
  · have hh : p = (z : Sphere) := by
      have this : (z : Sphere) ∈ connectedComponentIn Gᶜ (z : Sphere) :=
        mem_connectedComponentIn hz
      rw [hp, mem_singleton_iff] at this
      exact this.symm
    refine ⟨z, 0, le_rfl, ?_⟩
    rw [hp, hh, closedBall_zero]
    ext w
    simp [OnePoint.coe_injective.eq_iff]
  · rw [hM]
    apply mobius_ball
    intro hh
    exact (connectedComponentIn_subset _ _ (hM.symm ▸ hh) : (∞ : Sphere) ∈ Gᶜ) hi

private noncomputable def componentFiber (U : Set Sphere) (x : Sphere) : Set Sphere := by
  classical
  exact if x ∈ U then {x} else connectedComponentIn Uᶜ x

private lemma componentFiber_mem (U : Set Sphere) (x : Sphere) : x ∈ componentFiber U x := by
  classical
  by_cases hx : x ∈ U
  · simp [componentFiber, hx]
  · simpa [componentFiber, hx] using mem_connectedComponentIn (show x ∈ Uᶜ from hx)

private lemma componentFiber_eq {U : Set Sphere} {x y : Sphere} (hy : y ∈ componentFiber U x) :
    componentFiber U x = componentFiber U y := by
  classical
  by_cases hx : x ∈ U
  · simp [componentFiber, hx] at hy
    rw [hy]
  · simp only [componentFiber, if_neg hx] at hy
    have hy' : y ∈ Uᶜ := connectedComponentIn_subset _ _ hy
    simpa [componentFiber, hx, (show y ∉ U from hy')] using connectedComponentIn_eq hy

private lemma componentFiber_closedGraph {U : Set Sphere} (hU : IsOpen U) :
    IsClosed {p : Sphere × Sphere | p.2 ∈ componentFiber U p.1} := by
  classical
  have : CompactSpace (↑(Uᶜ : Set Sphere)) :=
    isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  let c : (↑(Uᶜ : Set Sphere)) → ConnectedComponents (↑(Uᶜ : Set Sphere)) :=
    ConnectedComponents.mk
  let K := {p : (↑(Uᶜ : Set Sphere)) × (↑(Uᶜ : Set Sphere)) | c p.1 = c p.2}
  let j : (↑(Uᶜ : Set Sphere)) × (↑(Uᶜ : Set Sphere)) → Sphere × Sphere :=
    fun p => (p.1, p.2)
  have hc : Continuous c := ConnectedComponents.continuous_coe
  have hK : IsClosed K := isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  have hj : Continuous j := by dsimp [j]; fun_prop
  have he : {p : Sphere × Sphere | p.2 ∈ componentFiber U p.1} =
      {p : Sphere × Sphere | p.1 = p.2} ∪ j '' K := by
    ext ⟨x,y⟩
    constructor
    · intro hy
      change y ∈ componentFiber U x at hy
      by_cases hx : x ∈ U
      · exact Or.inl (by simpa [componentFiber, hx, eq_comm] using hy)
      · rw [show componentFiber U x = connectedComponentIn Uᶜ x by simp [componentFiber, hx],
            connectedComponentIn_eq_image (show x ∈ Uᶜ from hx)] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        exact Or.inr ⟨(⟨x,hx⟩, w), ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hw), rfl⟩
    · rintro (heq | ⟨⟨x,y⟩, hxy, heq⟩)
      · change x = y at heq
        subst y
        exact componentFiber_mem _ _
      · cases heq
        simp only [K, c, mem_ofPred_eq, ConnectedComponents.coe_eq_coe] at hxy
        have hx := x.2
        change ((y : Sphere)) ∈ componentFiber U x
        rw [componentFiber, if_neg hx, connectedComponentIn_eq_image hx]
        exact ⟨y, hxy.symm ▸ mem_connectedComponent, rfl⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union (hK.isCompact.image hj).isClosed

private def graphOn {X Y : Type*} (f : X → Y) (U : Set X) : Set (X × Y) :=
  (fun p => (p, f p)) '' U

private lemma closure_graphOn_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {U : Set X} {f : X → Y} {x : X} {y : Y}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hx : x ∈ U) (hxy : (x,y) ∈ closure (graphOn f U)) :
    y = f x := by
  by_contra h
  obtain ⟨A,B,hA,hB,hy,hfx,hd⟩ := t2_separation h
  have hb : f ⁻¹' B ∈ 𝓝 x :=
    (hf.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (hB.mem_nhds hfx)
  obtain ⟨_, hw, ⟨z, _, rfl⟩⟩ := mem_closure_iff_nhds.mp hxy _ (prod_mem_nhds hb (hA.mem_nhds hy))
  exact Set.disjoint_left.mp hd hw.2 hw.1

private lemma closure_graphOn_fst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (f : X → Y) (U : Set X) :
    Prod.fst '' closure (graphOn f U) = closure U := by
  have hp : Prod.fst '' graphOn f U = U := by simp [graphOn, image_image]
  apply Subset.antisymm
  · calc Prod.fst '' closure (graphOn f U) ⊆ closure (Prod.fst '' graphOn f U) :=
        image_closure_subset_closure_image (continuous_fst : Continuous (Prod.fst : X × Y → X))
      _ = closure U := congrArg closure hp
  · refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace _ isClosed_closure)
    calc U = Prod.fst '' graphOn f U := hp.symm
      _ ⊆ Prod.fst '' closure (graphOn f U) := image_mono subset_closure

private lemma component_ball_pullback {U : Set Sphere} (hi : ∞ ∈ U) {z : ℂ}
    (hz : z ∉ ((↑) : ℂ → Sphere) ⁻¹' U) :
    ((↑) : ℂ → Sphere) '' connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' U)ᶜ z =
      connectedComponentIn Uᶜ (z : Sphere) := by
  have hsub : connectedComponentIn Uᶜ (z : Sphere) ⊆ range ((↑) : ℂ → Sphere) := by
    intro x hx
    apply OnePoint.ne_infty_iff_exists.mp
    intro he
    exact (connectedComponentIn_subset _ _ (he ▸ hx) : (∞ : Sphere) ∈ Uᶜ) hi
  apply Subset.antisymm
  · rw [image_subset_iff]
    intro w hw
    apply connectedComponentIn_mono _
      (show ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' U)ᶜ ⊆ Uᶜ from by rintro x ⟨z,hz,rfl⟩; exact hz)
    exact OnePoint.continuous_coe.continuousOn.mapsTo_connectedComponentIn
      (show z ∈ (((↑) : ℂ → Sphere) ⁻¹' U)ᶜ from hz) hw
  · rw [← image_preimage_eq_of_subset hsub]
    apply image_mono
    apply IsPreconnected.subset_connectedComponentIn
    · apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
      rw [image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponentIn
    · exact mem_connectedComponentIn hz
    · exact preimage_mono (connectedComponentIn_subset _ _)

private lemma sphere_component_nhds {U : Set Sphere} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hi : ∞ ∈ U)
    {x : Sphere} (hx : x ∉ U) {W : Set Sphere} (hW : IsOpen W)
    (hCW : connectedComponentIn Uᶜ x ⊆ W) :
    ∃ V : Set Sphere, IsOpen V ∧ connectedComponentIn Uᶜ x ⊆ V ∧ V ⊆ W ∧
      IsPreconnected (U ∩ V) := by
  have hxi : x ≠ ∞ := fun h => hx (h.symm ▸ hi)
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxi
  obtain ⟨hD,hDc,hK⟩ := planar_domain hU hUc hi
  let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' U
  have hne : D.Nonempty := by
    by_contra! h
    have he : Dᶜ = univ := by rw [h, compl_empty]
    change IsCompact Dᶜ at hK
    rw [he] at hK
    exact noncompact_univ ℂ hK
  have he := component_ball_pullback hi (z := z) hx
  obtain ⟨V,hV,hC,hVW,hp⟩ := component_neighborhood hD hDc hne hK hx
    (OnePoint.continuous_coe.isOpen_preimage _ hW) (image_subset_iff.mp (he ▸ hCW))
  refine ⟨((↑) : ℂ → Sphere) '' V, OnePoint.isOpen_image_coe.mpr hV,
    he ▸ image_mono hC, image_subset_iff.mpr hVW, ?_⟩
  have hEq : ((↑) : ℂ → Sphere) '' (D ∩ V) = U ∩ ((↑) : ℂ → Sphere) '' V := by
    ext x
    constructor
    · rintro ⟨w, ⟨hwD,hwV⟩, rfl⟩
      exact ⟨hwD, mem_image_of_mem _ hwV⟩
    · rintro ⟨hx, w, hw, rfl⟩
      exact ⟨w, ⟨hx,hw⟩, rfl⟩
  rw [← hEq]
  exact hp.image _ OnePoint.continuous_coe.continuousOn

private lemma sphere_component_meets_closure {U : Set Sphere} (hU : IsOpen U) (hi : ∞ ∈ U)
    {x : Sphere} (hx : x ∉ U) :
    (connectedComponentIn Uᶜ x ∩ closure U).Nonempty := by
  have hxi : x ≠ ∞ := fun h => hx (h.symm ▸ hi)
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxi
  let D : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' U
  have hK : IsCompact Dᶜ := ((OnePoint.isOpen_iff_of_mem' hi).mp hU).1
  have hne : D.Nonempty := by
    by_contra! h
    rw [h, compl_empty] at hK
    exact noncompact_univ ℂ hK
  obtain ⟨w, hw, hwD⟩ := component_meets_closure (OnePoint.continuous_coe.isOpen_preimage _ hU) hne hx
  have hh : (w : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' D) :=
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hwD)
  exact ⟨(w : Sphere), component_ball_pullback hi hx ▸ mem_image_of_mem _ hw,
    closure_mono (image_preimage_subset _ _) hh⟩

private lemma cluster_image_connected {U V : Set Sphere} {g k : Sphere → Sphere}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hi : ∞ ∈ U)
    (hg : ContinuousOn g U) (hgV : MapsTo g U V) (hk : ContinuousOn k V)
    (hV : IsOpen V) (hkg : ∀ x ∈ U, k (g x) = x) (hkgV : ∀ y ∈ V, g (k y) = y)
    (hkU : MapsTo k V U)
    {x : Sphere} (hx : x ∉ U) :
    let J := closure (graphOn g U)
    let C := connectedComponentIn Uᶜ x
    let W := Prod.snd '' (J ∩ (C ×ˢ univ))
    IsConnected W ∧ W ⊆ Vᶜ := by
  dsimp only
  let J := closure (graphOn g U)
  let C := connectedComponentIn Uᶜ x
  let S := Prod.snd '' (J ∩ (C ×ˢ univ))
  have hJ : IsClosed J := isClosed_closure
  have hC : IsClosed C := by
    change IsClosed (connectedComponentIn Uᶜ x)
    rw [connectedComponentIn_eq_image (show x ∈ Uᶜ from hx)]
    exact hU.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hS : IsClosed S := isClosedMap_snd_of_compactSpace _ (hJ.inter (hC.prod isClosed_univ))
  have hJ' : Prod.swap '' J = closure (graphOn k V) := by
    change (Homeomorph.prodComm Sphere Sphere) '' closure (graphOn g U) = _
    rw [Homeomorph.image_closure]
    congr 1
    ext ⟨a,b⟩
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      cases he
      exact ⟨g z,hgV hz,by simp [hkg z hz]⟩
    · rintro ⟨w,hw,he⟩
      cases he
      exact ⟨_,⟨k a,hkU hw,rfl⟩,by simp [hkgV a hw]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y,hy,hyU⟩ := sphere_component_meets_closure hU hi hx
    obtain ⟨p,hp,rfl⟩ := (closure_graphOn_fst g U).symm ▸ hyU
    exact ⟨p.2,p,⟨hp,hy,mem_univ _⟩,rfl⟩
  · rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro A B hA hB hcov hdis
    change S ∩ (A ∩ B) = ∅ at hdis
    obtain ⟨P,Q,hP,hQ,hAP,hBQ,hPQ⟩ :=
      normal_separation (hS.inter hA) (hS.inter hB)
        (by simpa [disjoint_iff_inter_eq_empty, inter_assoc, inter_left_comm, inter_comm] using hdis)
    have hsub : S ⊆ P ∪ Q := fun z hz => (hcov hz).imp
      (fun ha => hAP ⟨hz,ha⟩) (fun hb => hBQ ⟨hz,hb⟩)
    let E := Prod.fst '' (J ∩ (univ ×ˢ (P ∪ Q)ᶜ))
    have hE : IsClosed E :=
      isClosedMap_fst_of_compactSpace _ (hJ.inter (isClosed_univ.prod (hP.union hQ).isClosed_compl))
    have hcE : C ⊆ Eᶜ := by
      rintro y hy ⟨p,⟨hp,_,hh⟩,rfl⟩
      exact hh (hsub ⟨p,⟨hp,hy,mem_univ _⟩,rfl⟩)
    obtain ⟨E',hE',hCE',hle,hpc⟩ := sphere_component_nhds hU hUc hi hx hE.isOpen_compl hcE
    have him : g '' (U ∩ E') ⊆ P ∪ Q := by
      rintro _ ⟨p,⟨hp,hpE⟩,rfl⟩
      by_contra hh
      exact hle hpE ⟨(p,g p),⟨subset_closure ⟨p,hp,rfl⟩,mem_univ _,hh⟩,rfl⟩
    have hscl : S ⊆ closure (g '' (U ∩ E')) := by
      rintro _ ⟨p,⟨hp,hpC,_⟩,rfl⟩
      apply mem_closure_iff_nhds.mpr
      intro N hN
      obtain ⟨_, hw, ⟨z,hz,rfl⟩⟩ := mem_closure_iff_nhds.mp hp _
        (prod_mem_nhds (hE'.mem_nhds (hCE' hpC)) hN)
      exact ⟨g z,hw.2,⟨z,⟨hz,hw.1⟩,rfl⟩⟩
    rcases (hpc.image _ (hg.mono inter_subset_left)).subset_or_subset hP hQ hPQ him with h | h
    · left
      intro z hz
      rcases hcov hz with ha | hb
      · exact ha
      · exact False.elim ((disjoint_left.mp (hPQ.closure_left hQ))
          (closure_mono h (hscl hz)) (hBQ ⟨hz,hb⟩))
    · right
      intro z hz
      rcases hcov hz with ha | hb
      · exact False.elim ((disjoint_left.mp (hPQ.symm.closure_left hP))
          (closure_mono h (hscl hz)) (hAP ⟨hz,ha⟩))
      · exact hb
  · rintro _ ⟨⟨a,b⟩,⟨hp,ha,_⟩,rfl⟩ hb
    have hba : (b,a) ∈ closure (graphOn k V) := hJ' ▸ mem_image_of_mem Prod.swap hp
    have hEq := closure_graphOn_fiber hV hk hb hba
    exact (connectedComponentIn_subset _ _ ha : a ∈ Uᶜ) (hEq.symm ▸ hkU hb)

private def composeRelation {X Y Z : Type*} (A : Set (X × Y)) (B : Set (Y × Z)) :
    Set (X × Z) := {p | ∃ y, (p.1,y) ∈ A ∧ (y,p.2) ∈ B}

private lemma composeRelation_closed {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace Y] {A : Set (X × Y)} {B : Set (Y × Z)}
    (hA : IsClosed A) (hB : IsClosed B) : IsClosed (composeRelation A B) := by
  let C := (fun p : (X × Z) × Y => (p.1.1,p.2)) ⁻¹' A ∩
    (fun p : (X × Z) × Y => (p.2,p.1.2)) ⁻¹' B
  have hC : IsClosed C := (hA.preimage (by fun_prop)).inter (hB.preimage (by fun_prop))
  have he : Prod.fst '' C = composeRelation A B := by
    ext ⟨x,z⟩
    constructor
    · rintro ⟨⟨⟨_,_⟩,y⟩,⟨h₁,h₂⟩,hp⟩
      cases hp
      exact ⟨y,h₁,h₂⟩
    · rintro ⟨y,h₁,h₂⟩
      exact ⟨((x,z),y),⟨h₁,h₂⟩,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hC

private def matchedGraph (U V : Set Sphere) (g : Sphere → Sphere) : Set (Sphere × Sphere) :=
  composeRelation
    (composeRelation {p : Sphere × Sphere | p.2 ∈ componentFiber U p.1} (closure (graphOn g U)))
    {p : Sphere × Sphere | p.2 ∈ componentFiber V p.1}

private def matchedFiber (U V : Set Sphere) (g : Sphere → Sphere) (x : Sphere) : Set Sphere :=
  {y | (x,y) ∈ matchedGraph U V g}

private lemma matchedGraph_closed {U V : Set Sphere} (hU : IsOpen U) (hV : IsOpen V)
    (g : Sphere → Sphere) : IsClosed (matchedGraph U V g) :=
  composeRelation_closed (composeRelation_closed (componentFiber_closedGraph hU) isClosed_closure)
    (componentFiber_closedGraph hV)

private lemma matchedFiber_domain {U V : Set Sphere} {g : Sphere → Sphere} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hgV : MapsTo g U V) {x : Sphere} (hx : x ∈ U) :
    matchedFiber U V g x = {g x} := by
  classical
  ext y
  constructor
  · rintro ⟨b, ⟨a, ha, hab⟩, hby⟩
    have ha' : a = x := by simpa [componentFiber,hx] using ha
    subst a
    have hb : b = g x := closure_graphOn_fiber hU hg hx hab
    subst b
    simpa [componentFiber,hgV hx] using hby
  · intro hy
    have hy' : y = g x := hy
    subst y
    exact ⟨g x, ⟨x,componentFiber_mem _ _,subset_closure ⟨x,hx,rfl⟩⟩,
      componentFiber_mem _ _⟩

private lemma matchedFiber_component {U V : Set Sphere} {g k : Sphere → Sphere}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hi : ∞ ∈ U)
    (hg : ContinuousOn g U) (hgV : MapsTo g U V) (hk : ContinuousOn k V)
    (hV : IsOpen V) (hkg : ∀ x ∈ U, k (g x) = x) (hkgV : ∀ y ∈ V, g (k y) = y)
    (hkU : MapsTo k V U)
    {x : Sphere} (hx : x ∉ U) :
    ∃ y ∈ Vᶜ, matchedFiber U V g x = componentFiber V y := by
  classical
  obtain ⟨⟨⟨y,hy⟩,hpre⟩, hsub⟩ := cluster_image_connected hU hUc hi hg hgV hk hV hkg hkgV hkU hx
  let J := closure (graphOn g U)
  let C := connectedComponentIn Uᶜ x
  let W := Prod.snd '' (J ∩ (C ×ˢ univ))
  have hyW : y ∈ W := hy
  have hco := hpre.subset_connectedComponentIn hy hsub
  refine ⟨y,hsub hy,?_⟩
  ext w
  constructor
  · rintro ⟨z,⟨u,hu,huz⟩,hzw⟩
    have hu' : u ∈ C := by simpa [componentFiber,hx,C] using hu
    have hz : z ∈ connectedComponentIn Vᶜ y := hco (show z ∈ W from
      ⟨(u,z),⟨huz,hu',mem_univ _⟩,rfl⟩)
    have hzy : z ∈ componentFiber V y := by
      simpa [componentFiber,(show y ∉ V from hsub hy)] using hz
    exact componentFiber_eq hzy ▸ hzw
  · intro hw
    obtain ⟨⟨u,v⟩,⟨hJ,hu,_⟩,rfl⟩ := hyW
    have hu' : u ∈ componentFiber U x := by simpa [componentFiber,hx] using hu
    exact ⟨v,⟨u,hu',hJ⟩,hw⟩

private lemma matchedGraph_invert {U V : Set Sphere} {g k : Sphere → Sphere}
    (hgV : MapsTo g U V) (hkg : ∀ x ∈ U, k (g x) = x)
    (hkgV : ∀ y ∈ V, g (k y) = y) (hkU : MapsTo k V U)
    {x y : Sphere} (hxy : (x,y) ∈ matchedGraph U V g) : (y,x) ∈ matchedGraph V U k := by
  have he : (Homeomorph.prodComm Sphere Sphere) '' graphOn g U = graphOn k V := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      cases he
      exact ⟨g z,hgV hz,by simp [hkg z hz]⟩
    · rintro ⟨w,hw,he⟩
      cases he
      exact ⟨_,⟨k a,hkU hw,rfl⟩,by simp [hkgV a hw]⟩
  obtain ⟨b,⟨a,ha,hab⟩,hb⟩ := hxy
  have hba : (b,a) ∈ closure (graphOn k V) := by
    rw [← he, ← Homeomorph.image_closure]
    exact mem_image_of_mem (Homeomorph.prodComm Sphere Sphere) hab
  change a ∈ componentFiber U x at ha
  change y ∈ componentFiber V b at hb
  have hb' : b ∈ componentFiber V y := componentFiber_eq hb ▸ componentFiber_mem V b
  have ha' : x ∈ componentFiber U a := componentFiber_eq ha ▸ componentFiber_mem U x
  exact ⟨a,⟨b,hb',hba⟩,ha'⟩

private lemma matchedGraph_slice_connected {J : Set (Sphere × Sphere)} (hJ : IsClosed J)
    (hFib : ∀ z, IsConnected {w : Sphere | (z,w) ∈ J})
    {C : Set Sphere} (hC : IsConnected C) (hCc : IsCompact C) :
    IsConnected (J ∩ (C ×ˢ univ)) := by
  let S := J ∩ (C ×ˢ univ)
  have hc : IsClosed S := hJ.inter (hCc.isClosed.prod isClosed_univ)
  refine ⟨?_, ?_⟩
  · obtain ⟨z,hz⟩ := hC.1
    obtain ⟨w,hw⟩ := (hFib z).1
    exact ⟨(z,w),hw,hz,mem_univ _⟩
  · change IsPreconnected S
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro A B hA hB hcov hdis
    let P := Prod.fst '' (S ∩ A)
    let Q := Prod.fst '' (S ∩ B)
    have hP : IsClosed P := isClosedMap_fst_of_compactSpace _ (hc.inter hA)
    have hQ : IsClosed Q := isClosedMap_fst_of_compactSpace _ (hc.inter hB)
    have hcover : C ⊆ P ∪ Q := by
      intro z hz
      obtain ⟨w,hw⟩ := (hFib z).1
      have hp : (z,w) ∈ S := ⟨hw,hz,mem_univ _⟩
      exact (hcov hp).imp (fun ha => ⟨(z,w),⟨hp,ha⟩,rfl⟩) (fun hb => ⟨(z,w),⟨hp,hb⟩,rfl⟩)
    have hfib (z : Sphere) (hz : z ∈ C) : (fun w : Sphere => (z,w)) '' {w | (z,w) ∈ J} ⊆ A ∨
        (fun w : Sphere => (z,w)) '' {w | (z,w) ∈ J} ⊆ B := by
      have hsub : (fun w : Sphere => (z,w)) '' {w | (z,w) ∈ J} ⊆ S := by
        rintro _ ⟨w,hw,rfl⟩
        exact ⟨hw,hz,mem_univ _⟩
      have hp : IsPreconnected ((fun w : Sphere => (z,w)) '' {w | (z,w) ∈ J}) :=
        (hFib z).2.image _ (by fun_prop)
      apply (isPreconnected_iff_subset_of_disjoint_closed.mp hp) A B hA hB (hsub.trans hcov)
      apply subset_empty_iff.mp
      exact (inter_subset_inter_left _ hsub).trans (le_of_eq hdis)
    have hab : C ∩ (P ∩ Q) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro z ⟨hz,⟨p,⟨hp,hpa⟩,hpz⟩,q,⟨hq,hqb⟩,hqz⟩
      rcases hfib z hz with H | H
      · have hqa : q ∈ A := H ⟨q.2,by simpa [← hqz] using hq.1,by simp [← hqz]⟩
        have hbad : q ∈ S ∩ (A ∩ B) := ⟨hq,hqa,hqb⟩
        rw [hdis] at hbad
        exact hbad
      · have hpb : p ∈ B := H ⟨p.2,by simpa [← hpz] using hp.1,by simp [← hpz]⟩
        have hbad : p ∈ S ∩ (A ∩ B) := ⟨hp,hpa,hpb⟩
        rw [hdis] at hbad
        exact hbad
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hC.2) P Q hP hQ hcover hab with H | H
    · left
      intro p hp
      rcases hfib p.1 hp.2.1 with h | h
      · exact h ⟨p.2,hp.1,by simp⟩
      · have hq : p.1 ∈ Q := ⟨p,⟨hp,h ⟨p.2,hp.1,by simp⟩⟩,rfl⟩
        have hbad : p.1 ∈ C ∩ (P ∩ Q) := ⟨hp.2.1,H hp.2.1,hq⟩
        rw [hab] at hbad
        exact hbad.elim
    · right
      intro p hp
      rcases hfib p.1 hp.2.1 with h | h
      · have hq : p.1 ∈ P := ⟨p,⟨hp,h ⟨p.2,hp.1,by simp⟩⟩,rfl⟩
        have hbad : p.1 ∈ C ∩ (P ∩ Q) := ⟨hp.2.1,hq,H hp.2.1⟩
        rw [hab] at hbad
        exact hbad.elim
      · exact h ⟨p.2,hp.1,by simp⟩

private lemma graph_singleton_tendsto {J : Set (Sphere × Sphere)} (hJ : IsClosed J)
    {A : Set Sphere} {g : Sphere → Sphere} (hg : ∀ x ∈ A, (x,g x) ∈ J)
    {x y : Sphere} (hxy : {w | (x,w) ∈ J} = {y}) :
    Tendsto g (𝓝[A] x) (𝓝 y) := by
  apply _root_.tendsto_nhds.mpr
  intro U hU hyU
  let K := Prod.fst '' (J ∩ (univ ×ˢ Uᶜ))
  have hk : IsClosed K := isClosedMap_fst_of_compactSpace _ (hJ.inter (isClosed_univ.prod hU.isClosed_compl))
  have hx : x ∉ K := by
    rintro ⟨⟨z,w⟩,⟨hp,_,hw⟩,rfl⟩
    have hh : w ∈ {w | (z,w) ∈ J} := hp
    rw [hxy, mem_singleton_iff] at hh
    exact hw (hh.symm ▸ hyU)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hk.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin]
    with p hp ha
  by_contra hn
  exact hp ⟨(p,g p),⟨hg p ha,mem_univ _,hn⟩,rfl⟩

private lemma componentFiber_connected (G : Set Sphere) (x : Sphere) :
    IsConnected (componentFiber G x) := by
  classical
  by_cases hx : x ∈ G
  · simp [componentFiber,hx,isConnected_singleton]
  · simpa [componentFiber,hx] using isConnected_connectedComponentIn_iff.mpr (show x ∈ Gᶜ from hx)

private def planeLine (i : Fin 2) (y x : ℝ) : ℂ :=
  if i = 0 then Complex.mk x y else Complex.mk y x

private def planeProj (i : Fin 2) (z : ℂ) : ℝ :=
  if i = 0 then z.re else z.im

private def pointFiber (J : Set (Sphere × Sphere)) (z : ℂ) : Set ℂ :=
  {w | ((z : Sphere),(w : Sphere)) ∈ J}

private lemma pullback_comp {G : Set Sphere} (hi : ∞ ∈ G) {z : ℂ} (hz : (z : Sphere) ∉ G) :
    ((↑) : ℂ → Sphere) ⁻¹' componentFiber G (z : Sphere) =
      connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' G)ᶜ z := by
  classical
  rw [componentFiber, if_neg hz, ← component_ball_pullback hi hz,
    preimage_image_eq _ OnePoint.coe_injective]

private lemma family_disjoint {I : Type} {a : I → ℂ} {r : I → ℝ}
    (h : Pairwise (Disjoint on fun i => closedBall (a i) (r i))) :
    Pairwise (Disjoint on fun i => ball (a i) (r i)) :=
  fun _ _ hne => (h hne).mono ball_subset_closedBall ball_subset_closedBall

private lemma proj_le_norm (i : Fin 2) (z : ℂ) : |planeProj i z| ≤ ‖z‖ := by
  by_cases h : i = 0
  · simpa [planeProj,h] using Complex.abs_re_le_norm z
  · simpa [planeProj,h] using Complex.abs_im_le_norm z

private lemma planeLine_continuous (i : Fin 2) (y : ℝ) :
    Continuous (planeLine i y) := by
  unfold planeLine
  split_ifs
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  · exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

private lemma planeProj_continuous (i : Fin 2) : Continuous (planeProj i) := by
  unfold planeProj
  split_ifs
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private lemma volume_line_image {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (i : Fin 2) (y u v : ℝ) :
    volume ((planeProj i ∘ f ∘ planeLine i y) '' ((planeLine i y) ⁻¹' D ∩ Icc u v)) ≤
      ∫⁻ x in (planeLine i y) ⁻¹' D ∩ Icc u v, ENNReal.ofReal ‖deriv f (planeLine i y x)‖ := by
  let A := (planeLine i y) ⁻¹' D ∩ Icc u v
  let L : ℂ →L[ℝ] ℝ := if i = 0 then Complex.reCLM else Complex.imCLM
  let e : ℂ := if i = 0 then 1 else Complex.I
  have he : ‖e‖ = 1 := by by_cases h : i = 0 <;> simp [e,h]
  have hL : (L : ℂ → ℝ) = planeProj i := by
    funext z
    by_cases h : i = 0 <;> simp [L,planeProj,h]
  have hline (x : ℝ) : HasDerivAt (planeLine i y) e x := by
    by_cases h : i = 0
    · have hEq : planeLine i y = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp [planeLine,h,Complex.mul_re,Complex.mul_im]
      rw [hEq, show e = 1 by simp [e,h]]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
    · have hEq : planeLine i y = fun t : ℝ => (t : ℂ) * Complex.I + (y : ℂ) := by
        funext t
        apply Complex.ext <;> simp [planeLine,h,Complex.mul_re,Complex.mul_im]
      rw [hEq, show e = Complex.I by simp [e,h]]
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).add_const (y : ℂ)
  have hfd (x : ℝ) (hx : x ∈ A) :
      HasDerivAt (planeProj i ∘ f ∘ planeLine i y) (L (e * deriv f (planeLine i y x))) x := by
    have hh := ((hf _ hx.1).differentiableAt (hD.mem_nhds hx.1)).hasDerivAt
    rw [← hL]
    have H := (L.hasFDerivAt.comp x ((hh.hasFDerivAt.restrictScalars ℝ).comp x
      (hline x).hasFDerivAt)).hasDerivAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul] using H
  have hm : MeasurableSet A :=
    (hD.preimage (planeLine_continuous i y)).measurableSet.inter measurableSet_Icc
  have hi := addHaar_image_le_lintegral_abs_det_fderiv (volume : Measure ℝ) hm
    (fun x hx => (hfd x hx).hasFDerivAt.hasFDerivWithinAt)
  refine hi.trans ?_
  apply lintegral_mono
  intro x
  dsimp only
  rw [ContinuousLinearMap.det_toSpanSingleton]
  change ENNReal.ofReal |(L : ℂ → ℝ) (e * deriv f (planeLine i y x))| ≤ _
  rw [hL]
  apply ENNReal.ofReal_le_ofReal
  simpa [norm_mul,he] using proj_le_norm i (e * deriv f (planeLine i y x))

private lemma pointFiber_projection_connected {J : Set (Sphere × Sphere)}
    (hJ : IsClosed J) (hJc : ∀ p : Sphere, IsConnected {q : Sphere | (p,q) ∈ J})
    (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    {i : Fin 2} {y u v : ℝ} (huv : u ≤ v) :
    IsPreconnected (⋃ x ∈ Icc u v, planeProj i '' pointFiber J (planeLine i y x)) := by
  let L := fun x => (planeLine i y x : Sphere)
  have hL : Continuous L := OnePoint.continuous_coe.comp (planeLine_continuous i y)
  let C := L '' Icc u v
  have hC : IsConnected C := (isConnected_Icc huv).image _ hL.continuousOn
  have hCc : IsCompact C := isCompact_Icc.image hL
  let P := J ∩ (C ×ˢ univ)
  have hP := matchedGraph_slice_connected hJ hJc hC hCc
  have hfinite : Prod.snd '' P ⊆ range ((↑) : ℂ → Sphere) := by
    rintro z ⟨p,hp,rfl⟩
    apply OnePoint.ne_infty_iff_exists.mp
    intro hn
    obtain ⟨x,_,he⟩ := hp.2.1
    apply hJi (planeLine i y x)
    change (L x,∞) ∈ J
    rw [he, ← hn]
    exact hp.1
  have hc : ContinuousOn finiteCoord (range ((↑) : ℂ → Sphere)) := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
    apply continuous_id.continuousOn.congr
    rintro _ ⟨z,rfl⟩
    rfl
  have hproj := (hP.image _ continuous_snd.continuousOn).2.image
    (planeProj i ∘ finiteCoord) ((planeProj_continuous i).comp_continuousOn (hc.mono hfinite))
  convert hproj using 1
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_iUnion₂.mp hw
    exact ⟨(z : Sphere),⟨(L x,(z : Sphere)),⟨hz,mem_image_of_mem L hx,mem_univ _⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := hp.2.1
    obtain ⟨z,hz⟩ := hfinite ⟨p,hp,rfl⟩
    have hmem : z ∈ pointFiber J (planeLine i y x) := by
      change ((L x),(z : Sphere)) ∈ J
      rw [he,hz]
      exact hp.1
    exact mem_iUnion₂.mpr ⟨x,hx,z,hmem,by rw [← hz]; rfl⟩

private def hitsCircle (a : ℂ) (r : ℝ) (i : Fin 2) (y u v : ℝ) : Prop :=
  ∃ x ∈ Icc u v, dist (planeLine i y x) a = r

open scoped Classical in
private lemma slice_difference_bound {I : Type} [Countable I]
    {D : Set ℂ} {f F : ℂ → ℂ} {J : Set (Sphere × Sphere)}
    {a b : I → ℂ} {r s : I → ℝ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hJ : IsClosed J) (hJc : ∀ p : Sphere, IsConnected {q : Sphere | (p,q) ∈ J})
    (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    (hJD : ∀ z ∈ D, pointFiber J z = {f z})
    (hF : ∀ z : ℂ, F z ∈ pointFiber J z)
    (hFb : ∀ j, ∀ z ∈ closedBall (a j) (r j), F z = b j)
    (_hs : ∀ j, 0 ≤ s j)
    (hball : ∀ j, ∀ z ∈ closedBall (a j) (r j), pointFiber J z = closedBall (b j) (s j))
    {i : Fin 2} {y u v : ℝ} (huv : u ≤ v)
    (htrace : volume (⋃ x ∈ {x : ℝ | planeLine i y x ∈ Dᶜ ∧
        ∀ j, planeLine i y x ∉ closedBall (a j) (r j)},
        planeProj i '' pointFiber J (planeLine i y x)) = 0)
    (S : Finset I)
    (havoid : ∀ j ∈ S, ∀ x ∈ Icc u v, planeLine i y x ∉ closedBall (a j) (r j)) :
    ENNReal.ofReal |planeProj i (F (planeLine i y v)) - planeProj i (F (planeLine i y u))| ≤
      (∫⁻ x in (planeLine i y) ⁻¹' D ∩ Icc u v, ENNReal.ofReal ‖deriv f (planeLine i y x)‖) +
        ∑' j : {j // j ∉ S}, if hitsCircle (a j) (r j) i y u v then ENNReal.ofReal (2 * s j) else 0 := by
  classical
  by_cases hsame : ∃ j, planeLine i y u ∈ closedBall (a j) (r j) ∧
      planeLine i y v ∈ closedBall (a j) (r j)
  · obtain ⟨j,hu,hv⟩ := hsame
    simp [hFb j _ hu,hFb j _ hv]
  let L := planeLine i y
  let P := planeProj i
  let A := (P ∘ f ∘ L) '' (L ⁻¹' D ∩ Icc u v)
  let B := ⋃ x ∈ {x : ℝ | L x ∈ Dᶜ ∧ ∀ j, L x ∉ closedBall (a j) (r j)},
    P '' pointFiber J (L x)
  let C : {j // j ∉ S} → Set ℝ := fun j =>
    if hitsCircle (a j) (r j) i y u v then Icc (P (b j) - s j) (P (b j) + s j) else ∅
  let Q := ⋃ x ∈ Icc u v, P '' pointFiber J (L x)
  have hQ : Q ⊆ A ∪ (B ∪ ⋃ j, C j) := by
    intro w hw
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_iUnion₂.mp hw
    by_cases hDx : L x ∈ D
    · left
      have he : z = f (L x) := by simpa [hJD _ hDx] using hz
      exact ⟨x,⟨hDx,hx⟩,congrArg P he.symm⟩
    · right
      by_cases hj : ∃ j, L x ∈ closedBall (a j) (r j)
      · obtain ⟨j,hj⟩ := hj
        have hjS : j ∉ S := fun h => havoid j h x hx hj
        have hhit : hitsCircle (a j) (r j) i y u v := by
          have hout : ∃ t ∈ Icc u v, r j < dist (L t) (a j) := by
            by_cases h : L u ∈ closedBall (a j) (r j)
            · refine ⟨v,right_mem_Icc.mpr huv, lt_of_not_ge ?_⟩
              exact fun hh => hsame ⟨j,h,hh⟩
            · exact ⟨u,left_mem_Icc.mpr huv,lt_of_not_ge h⟩
          obtain ⟨t,ht,ht'⟩ := hout
          have hp : IsPreconnected ((fun n : ℝ => dist (L n) (a j)) '' Icc u v) :=
            isPreconnected_Icc.image _ ((planeLine_continuous i y).dist continuous_const).continuousOn
          have hm := hp.ordConnected.out
            (mem_image_of_mem (fun n : ℝ => dist (L n) (a j)) hx)
            (mem_image_of_mem (fun n : ℝ => dist (L n) (a j)) ht) ⟨hj,ht'.le⟩
          exact hm
        right
        apply mem_iUnion.mpr
        refine ⟨⟨j,hjS⟩, ?_⟩
        change P z ∈ if hitsCircle (a j) (r j) i y u v then _ else _
        rw [if_pos hhit]
        have hz' : z ∈ closedBall (b j) (s j) := hball j _ hj ▸ hz
        have hz'' : ‖z - b j‖ ≤ s j := by
          simpa only [dist_eq_norm] using mem_closedBall.mp hz'
        have hnorm : |P (z - b j)| ≤ s j := (proj_le_norm i (z - b j)).trans hz'' 
        have hpr : P (z - b j) = P z - P (b j) := by
          by_cases h : i = 0 <;> simp [P,planeProj,h]
        rw [hpr,abs_le] at hnorm
        exact ⟨by linarith [hnorm.1],by linarith [hnorm.2]⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨x,⟨hDx,fun j hj' => hj ⟨j,hj'⟩⟩,z,hz,rfl⟩)
  have hUV : uIcc (P (F (L u))) (P (F (L v))) ⊆ Q := by
    have hpc : IsPreconnected Q := pointFiber_projection_connected hJ hJc hJi huv
    exact hpc.ordConnected.uIcc_subset
      (mem_iUnion₂.mpr ⟨u,left_mem_Icc.mpr huv,F (L u),hF _,rfl⟩)
      (mem_iUnion₂.mpr ⟨v,right_mem_Icc.mpr huv,F (L v),hF _,rfl⟩)
  calc
    ENNReal.ofReal |planeProj i (F (L v)) - planeProj i (F (L u))| =
        volume (uIcc (P (F (L u))) (P (F (L v)))) := by rw [uIcc, Real.volume_Icc, max_sub_min_eq_abs]
    _ ≤ volume (A ∪ (B ∪ ⋃ j, C j)) := measure_mono (hUV.trans hQ)
    _ ≤ volume A + (volume B + ∑' j, volume (C j)) :=
      calc
        _ ≤ volume A + volume (B ∪ ⋃ j, C j) := measure_union_le _ _
        _ ≤ volume A + (volume B + volume (⋃ j, C j)) :=
          add_le_add le_rfl (measure_union_le _ _)
        _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ _ := by
      have hB : volume B = 0 := htrace
      simp only [hB,zero_add]
      refine add_le_add (volume_line_image hD hf i y u v) (ENNReal.tsum_le_tsum fun j => ?_)
      by_cases h : hitsCircle (a j) (r j) i y u v
      · rw [show C j = Icc (P (b j) - s j) (P (b j) + s j) by simp [C,h], Real.volume_Icc, if_pos h]
        apply ENNReal.ofReal_le_ofReal
        linarith
      · simp [C,h]

private def otherProj (i : Fin 2) (z : ℂ) : ℝ :=
  if i = 0 then z.im else z.re

private noncomputable def halfChord (a : ℂ) (r : ℝ) (i : Fin 2) (y : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - (y - otherProj i a) ^ 2)

private def circleSweep (a : ℂ) (r : ℝ) (i : Fin 2) (h : ℝ) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (otherProj i a - r) (otherProj i a + r) ∧
    (p.2 ∈ Icc (planeProj i a - halfChord a r i p.1 - h)
      (planeProj i a - halfChord a r i p.1) ∨
    p.2 ∈ Icc (planeProj i a + halfChord a r i p.1 - h)
      (planeProj i a + halfChord a r i p.1))

private lemma circleSweep_of_hits {a : ℂ} {r : ℝ} (hr : 0 ≤ r) {i : Fin 2}
    {y x h : ℝ} (hhit : hitsCircle a r i y x (x + h)) :
    circleSweep a r i h (y,x) := by
  obtain ⟨u,hu,hd⟩ := hhit
  have he : (u - planeProj i a) ^ 2 + (y - otherProj i a) ^ 2 = r ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hd
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    by_cases hi : i = 0
    · simpa [planeLine, planeProj, otherProj, hi, Complex.sub_re, Complex.sub_im, pow_two] using h
    · simpa [planeLine, planeProj, otherProj, hi, Complex.sub_re, Complex.sub_im, pow_two,
        add_comm] using h
  have hy : |y - otherProj i a| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (u - planeProj i a)]
  have hs : (halfChord a r i y) ^ 2 = (u - planeProj i a) ^ 2 := by
    unfold halfChord
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (u - planeProj i a)])]
    linarith
  have hu' : u = planeProj i a - halfChord a r i y ∨
      u = planeProj i a + halfChord a r i y := by
    have hp : (u - planeProj i a - halfChord a r i y) *
        (u - planeProj i a + halfChord a r i y) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hc | hc
    · right; linarith
    · left; linarith
  unfold circleSweep
  rw [abs_le] at hy
  refine ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
  rcases hu' with e | e
  · left
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  · right
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩

private lemma circleSweep_measurable (a : ℂ) (r : ℝ) (i : Fin 2) (h : ℝ) :
    MeasurableSet {p | circleSweep a r i h p} := by
  have hc : Continuous (halfChord a r i) := by unfold halfChord; fun_prop
  unfold circleSweep
  exact (measurable_fst measurableSet_Icc).inter
    (((measurableSet_le (by fun_prop) measurable_snd).inter
       (measurableSet_le measurable_snd (by fun_prop))).union
     ((measurableSet_le (by fun_prop) measurable_snd).inter
       (measurableSet_le measurable_snd (by fun_prop))))

private lemma circleSweep_volume {a : ℂ} {r : ℝ} (_hr : 0 ≤ r) {i : Fin 2}
    {h : ℝ} (hh : 0 ≤ h) :
    volume {p | circleSweep a r i h p} ≤ ENNReal.ofReal (4 * h * r) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (circleSweep_measurable a r i h)]
  let Y := Icc (otherProj i a - r) (otherProj i a + r)
  calc
    _ ≤ ∫⁻ y : ℝ, Y.indicator (fun _ => ENNReal.ofReal (2 * h)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Y
      · rw [indicator_of_mem hy]
        change volume ((Prod.mk y) ⁻¹' {p | circleSweep a r i h p}) ≤ _
        have hpre : (Prod.mk y) ⁻¹' {p | circleSweep a r i h p} =
            Icc (planeProj i a - halfChord a r i y - h) (planeProj i a - halfChord a r i y) ∪
            Icc (planeProj i a + halfChord a r i y - h) (planeProj i a + halfChord a r i y) := by
          ext x
          change (y ∈ Y ∧ _) ↔ _
          rw [and_iff_right hy]
          rfl
        rw [hpre]
        refine (measure_union_le _ _).trans ?_
        rw [Real.volume_Icc, Real.volume_Icc, sub_sub_cancel, sub_sub_cancel,
          ← ENNReal.ofReal_add hh hh, two_mul]
      · rw [indicator_of_notMem hy]
        have he : (Prod.mk y) ⁻¹' {p | circleSweep a r i h p} = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun x hx => hy hx.1
        change volume ((Prod.mk y) ⁻¹' {p | circleSweep a r i h p}) ≤ 0
        rw [he, measure_empty]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ]
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private lemma graph_images_compact {J : Set (Sphere × Sphere)}
    (hJ : IsClosed J) (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : Set ℂ, IsCompact B ∧ ∀ z ∈ K, pointFiber J z ⊆ B := by
  let L := ((↑) : ℂ → Sphere) '' K
  let P := Prod.snd '' (J ∩ (L ×ˢ univ))
  have hL : IsCompact L := hK.image OnePoint.continuous_coe
  have hp : IsCompact P :=
    (hJ.inter (hL.isClosed.prod isClosed_univ)).isCompact.image continuous_snd
  have hsub : P ⊆ range ((↑) : ℂ → Sphere) := by
    rintro q ⟨⟨p,q⟩,⟨h,⟨z,hz,rfl⟩,_⟩,rfl⟩
    exact OnePoint.ne_infty_iff_exists.mp (fun he => hJi z (he ▸ h))
  have hc : ContinuousOn finiteCoord P := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
    apply continuous_id.continuousOn.congr
    intro w hw
    exact coe_finiteCoord (OnePoint.ne_infty_iff_exists.mpr (hsub hw))
  refine ⟨finiteCoord '' P,hp.image_of_continuousOn hc,?_⟩
  intro z hz w hw
  exact ⟨(w : Sphere),⟨((z : Sphere),(w : Sphere)),⟨hw,mem_image_of_mem _ hz,mem_univ _⟩,rfl⟩,rfl⟩

-- The determinant and integrability estimates are also used in arxiv-2409.19103.R1.H1.R1.H1.R1.H3.
private lemma derivative_integrable {D : Set ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfi : InjOn f D)
    {R : ℝ} (hB : IsBounded (f '' (D ∩ ball 0 R))) :
    IntegrableOn (fun z => ‖deriv f z‖) (D ∩ ball 0 R) := by
  let U := D ∩ ball (0 : ℂ) R
  have hUm : MeasurableSet U := (hD.inter isOpen_ball).measurableSet
  have hder : ∀ z ∈ U, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) U z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      ((hf z hz.1).differentiableAt (hD.mem_nhds hz.1)).hasDerivAt
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet (z : ℂ) : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars
      ℝ).det = ‖deriv f z‖ ^ 2 := by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have harea : ∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2) = volume (f '' U) := by
    have := lintegral_abs_det_fderiv_eq_addHaar_image volume hUm hder (hfi.mono inter_subset_left)
    simpa [hdet] using this
  have hdc : ContinuousOn (deriv f) U := ((hf.deriv hD).mono inter_subset_left).continuousOn
  have hgm : AEStronglyMeasurable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict U) :=
    ((continuous_norm.comp_continuousOn hdc).pow 2).aestronglyMeasurable hUm
  have hnm : AEStronglyMeasurable (fun z => ‖deriv f z‖) (volume.restrict U) :=
    (continuous_norm.comp_continuousOn hdc).aestronglyMeasurable hUm
  have hgint : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) U := by
    refine ⟨hgm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg ‖deriv f z‖)).2 ?_⟩
    rw [harea]
    exact hB.measure_lt_top
  have h1int : IntegrableOn (fun _ : ℂ => (1 : ℝ)) U :=
    integrableOn_const (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right))
  refine Integrable.mono' ((h1int.add hgint).div_const 2) hnm ?_
  filter_upwards with z
  rw [norm_norm]
  show ‖deriv f z‖ ≤ (1 + ‖deriv f z‖ ^ 2) / 2
  nlinarith [sq_nonneg (‖deriv f z‖ - 1)]

private lemma disk_square_summable {I : Type} [Countable I]
    {a : I → ℂ} {r : I → ℝ} {K : Set ℂ}
    (hR : ∀ i, 0 ≤ r i) (hK : IsBounded K) (h : ∀ i, ball (a i) (r i) ⊆ K)
    (hd : Pairwise (Disjoint on fun i => ball (a i) (r i))) :
    Summable (fun i => r i ^ 2) := by
  have hfin : (∑' i, volume (ball (a i) (r i))) ≠ ∞ := by
    rw [← measure_iUnion hd (fun _ => measurableSet_ball)]
    exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (iUnion_subset h))
  have hvol (i : I) : (volume (ball (a i) (r i))).toReal = Real.pi * r i ^ 2 := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (hR i), ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_comm]
  exact ((ENNReal.summable_toReal hfin).mul_left (1 / Real.pi)).congr (fun i => by
    rw [hvol]
    field_simp [Real.pi_ne_zero])

private lemma integrated_translates {G : ℝ × ℝ → ENNReal}
    (hG : Measurable G) {h : ℝ} :
    (∫⁻ p : ℝ × ℝ, ∫⁻ t in Icc (0 : ℝ) h, G (p.1, p.2 + t)) =
      ENNReal.ofReal h * (∫⁻ p : ℝ × ℝ, G p) := by
  have hm : Measurable (Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) => G (p.1,p.2+t))) := by
    apply hG.comp
    exact measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hchange (t : ℝ) : ∫⁻ p : ℝ × ℝ, G (p.1, p.2 + t) = ∫⁻ p : ℝ × ℝ, G p := by
    let a : ℝ × ℝ := (0,t)
    have hEq : (fun p : ℝ × ℝ => G (p.1,p.2+t)) = fun p => G (p+a) := by
      funext p
      congr 1
      apply Prod.ext
      · change p.1 = p.1 + (0 : ℝ)
        simp
      · rfl
    rw [hEq, lintegral_add_right_eq_self]
  simp_rw [hchange]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]

open scoped Classical in
private lemma integrated_disk_sweeps {I : Type} [Countable I]
    {a : I → ℂ} {r s : I → ℝ} (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (i : Fin 2) {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ p : ℝ × ℝ,
      ∑' j, ({p | circleSweep (a j) (r j) i h p} : Set (ℝ × ℝ)).indicator
        (fun _ => ENNReal.ofReal (2 * s j)) p) ≤
      ENNReal.ofReal (8 * h) * ∑' j, ENNReal.ofReal (r j * s j) := by
  let A (j : I) := {p | circleSweep (a j) (r j) i h p}
  have hm (j : I) : Measurable ((A j).indicator (fun _ => ENNReal.ofReal (2 * s j))) :=
    measurable_const.indicator (circleSweep_measurable _ _ _ _)
  rw [lintegral_tsum (fun j => (hm j).aemeasurable), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [lintegral_indicator (circleSweep_measurable _ _ _ _), lintegral_const,
    Measure.restrict_apply_univ]
  calc
    _ ≤ ENNReal.ofReal (2 * s j) * ENNReal.ofReal (4 * h * r j) :=
      by gcongr; exact circleSweep_volume (hr j) hh
    _ = _ := by
      rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * s j from mul_nonneg (by norm_num) (hs j)),
        ← ENNReal.ofReal_mul (show 0 ≤ 8 * h from mul_nonneg (by norm_num) hh)]
      congr 1
      ring

-- The reciprocal-coordinate argument is from arxiv-2409.19103.R1.H1.R1.H1.R1.H2.
private lemma inv_mem_compl_closedBall {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw0 : w ≠ 0) (hw : w ∈ ball (0 : ℂ) R⁻¹) :
    w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_lt : ‖w‖ < R⁻¹ := by simpa [mem_ball_zero_iff] using hw
  exact (lt_inv_comm₀ hR hw_pos).mpr hw_lt

private lemma g_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hf_asymp : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹)) :
    DifferentiableOn ℂ (fun w : ℂ => if w = 0 then 0 else f w⁻¹ - w⁻¹) (ball (0 : ℂ) R⁻¹) := by
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hball_nhds : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR))
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball_nhds]
  constructor
  · intro w hw
    have hw0 : w ≠ 0 := by simpa using hw.2
    have hwinv : w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := inv_mem_compl_closedBall hR hw0 hw.1
    have hdiff_inv : DifferentiableAt ℂ (fun u : ℂ => f u⁻¹ - u⁻¹) w := by
      have hf' : DifferentiableAt ℂ f w⁻¹ :=
        hf_diff.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hwinv)
      exact (hf'.comp w (differentiableAt_inv hw0)).sub (differentiableAt_inv hw0)
    have hev : g =ᶠ[𝓝 w] fun u : ℂ => f u⁻¹ - u⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      simp only [g, if_neg hu]
    exact (hdiff_inv.congr_of_eventuallyEq hev).differentiableWithinAt
  · change ContinuousAt g 0
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨C, hC_ev⟩ := hf_asymp.bound
    obtain ⟨M₀, _, hM₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hC_ev
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set δ : ℝ := min (ε / C') (1 / (max M₀ 0 + 1))
    have hδ_pos : 0 < δ := lt_min (div_pos hε hC'_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    simp only [dist_eq_norm, g, if_pos rfl, sub_zero]
    by_cases hw0 : w = 0
    · simpa [hw0] using hε
    · rw [if_neg hw0]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < δ := by simpa [dist_eq_norm] using hw
      have hw_lt1 : ‖w‖ < 1 / (max M₀ 0 + 1) := lt_of_lt_of_le hw_lt (min_le_right _ _)
      have hwinv_gt : M₀ < ‖w⁻¹‖ := by
        rw [norm_inv]
        have hpos1 : 0 < max M₀ 0 + 1 := by positivity
        have h1 : max M₀ 0 + 1 < ‖w‖⁻¹ := by
          rw [lt_inv_comm₀ hpos1 hw_pos]
          simpa [one_div] using hw_lt1
        linarith [le_max_left M₀ 0]
      have hbound : ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖(w⁻¹)⁻¹‖ :=
        hM₀ (by simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hwinv_gt)
      rw [inv_inv] at hbound
      have hw_lt2 : ‖w‖ < ε / C' := lt_of_lt_of_le hw_lt (min_le_left _ _)
      have hC_le : C ≤ C' := le_max_left C 1
      calc ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖w‖ := hbound
        _ ≤ C' * ‖w‖ := mul_le_mul_of_nonneg_right hC_le (le_of_lt hw_pos)
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left hw_lt2 hC'_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC'_pos)

private lemma normalized_circle_mean {f : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hρ : R < ρ)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)ᶜ)
    (hn : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹)) :
    Real.circleAverage (fun z : ℂ => f ((ρ : ℂ) * z) / ((ρ : ℂ) * z)) 0 1 = 1 := by
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹) := g_differentiableOn hR hf hn
  let ψ : ℂ → ℂ := fun w => 1 + (w / (ρ : ℂ)) * g (w / (ρ : ℂ))
  have hρ' := hR.trans hρ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'.ne'
  have hψ : DifferentiableOn ℂ ψ (closedBall (0 : ℂ) 1) := by
    have hlin : Differentiable ℂ (fun w : ℂ => w / (ρ : ℂ)) := differentiable_id.div_const _
    refine (differentiableOn_const (1 : ℂ)).add (hlin.differentiableOn.mul ?_)
    apply hg.comp hlin.differentiableOn
    intro w hw
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hρ'.le]
    exact (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hw) hρ'.le).trans_lt
      (by rw [one_div]; exact inv_strictAnti₀ hR hρ)
  have hc : DiffContOnCl ℂ ψ (ball (0 : ℂ) |(1 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one]
    exact hψ.mono closure_ball_subset_closedBall
  calc
    _ = Real.circleAverage (fun z : ℂ => ψ z⁻¹) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz0 : z ≠ 0 := by
        intro he
        subst z
        simp at hz
      have hw : z⁻¹ / (ρ : ℂ) ≠ 0 := div_ne_zero (inv_ne_zero hz0) hρc
      have hInv : (z⁻¹ / (ρ : ℂ))⁻¹ = (ρ : ℂ) * z := by field_simp
      simp only [ψ,g,if_neg hw,hInv]
      field_simp; ring
    _ = Real.circleAverage ψ 0 1 := Real.circleAverage_zero_one_congr_inv
    _ = 1 := by rw [hc.circleAverage]; simp [ψ]

private lemma graph_disk_collars {J : Set (Sphere × Sphere)}
    (hJ : IsClosed J) (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    {a b : ℂ} {r s : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ closedBall a r, pointFiber J z = closedBall b s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedBall a (r + δ), pointFiber J z ⊆ ball b (s + ε) := by
  let B : Set Sphere := ((↑) : ℂ → Sphere) '' ball b (s+ε)
  let K := Prod.fst '' (J ∩ (univ ×ˢ Bᶜ))
  have hB : IsOpen B := OnePoint.isOpen_image_coe.mpr isOpen_ball
  have hK : IsClosed K := isClosedMap_fst_of_compactSpace _ (hJ.inter (isClosed_univ.prod hB.isClosed_compl))
  let U := ((↑) : ℂ → Sphere) ⁻¹' Kᶜ
  have hU : IsOpen U := OnePoint.continuous_coe.isOpen_preimage _ hK.isOpen_compl
  have hsub : closedBall a r ⊆ U := by
    rintro z hz ⟨⟨p,q⟩,⟨hp,_,hq⟩,rfl⟩
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun he => hJi z (he ▸ hp))
    have hw : w ∈ pointFiber J z := hp
    rw [h z hz] at hw
    apply hq
    exact mem_image_of_mem _ (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith)))
  obtain ⟨δ,hδ,hdU⟩ := (isCompact_closedBall a r).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hδ.le hr] at hdU
  refine ⟨δ,hδ,fun z hz w hw => ?_⟩
  have hzU := hdU (by simpa [add_comm δ r] using hz)
  have hwB : (w : Sphere) ∈ B := by
    by_contra hn
    exact hzU ⟨((z : Sphere),(w : Sphere)),⟨hw, mem_univ _,hn⟩,rfl⟩
  obtain ⟨v,hv,he⟩ := hwB
  exact OnePoint.coe_injective he ▸ hv

private lemma graph_select_center {I : Type} [Countable I]
    {J : Set (Sphere × Sphere)} (hJ : IsClosed J) (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    {a b : I → ℂ} {r s : I → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hpa : Pairwise (Disjoint on fun j => closedBall (a j) (r j)))
    (hball : ∀ j, ∀ z ∈ closedBall (a j) (r j), pointFiber J z = closedBall (b j) (s j))
    (hres : ∀ z : ℂ, (∀ j, z ∉ closedBall (a j) (r j)) → ∃ w, pointFiber J z = {w}) :
    ∃ F : ℂ → ℂ, Measurable F ∧ (∀ z, F z ∈ pointFiber J z) ∧
      (∀ j, ∀ z ∈ closedBall (a j) (r j), F z = b j) := by
  classical
  let C (j : I) := closedBall (a j) (r j)
  let A := (⋃ j, C j)ᶜ
  let hmem (z : ℂ) : (pointFiber J z).Nonempty := by
    by_cases h : ∃ j, z ∈ C j
    · obtain ⟨j,hj⟩ := h
      rw [hball j z hj]
      exact ⟨b j,mem_closedBall_self (hs j)⟩
    · obtain ⟨w,hw⟩ := hres z (not_exists.mp h)
      rw [hw]
      exact singleton_nonempty _
  let F : ℂ → ℂ := fun z => if h : ∃ j, z ∈ C j then b h.choose else (hmem z).some
  have hFib : ∀ z, F z ∈ pointFiber J z := by
    intro z
    unfold F
    split_ifs with h
    · rw [hball h.choose z h.choose_spec]
      exact mem_closedBall_self (hs _)
    · exact (hmem z).some_mem
  have hcenter (j : I) (z : ℂ) (hz : z ∈ C j) : F z = b j := by
    have hex : ∃ l, z ∈ C l := ⟨j,hz⟩
    have he : hex.choose = j := by
      by_contra hn
      exact disjoint_left.mp (hpa hn) hex.choose_spec hz
    simp [F,hex,he]
  refine ⟨F,?_,hFib,hcenter⟩
  have hCont : ContinuousOn F A := by
    intro z hz
    let V : Set Sphere := ((↑) : ℂ → Sphere) '' A
    let g : Sphere → Sphere := fun p => (F (finiteCoord p) : Sphere)
    have hg : ∀ x ∈ V, (x,g x) ∈ J := by
      rintro x ⟨w,hw,rfl⟩
      exact hFib w
    have hsph : {w : Sphere | ((z : Sphere),w) ∈ J} = {(F z : Sphere)} := by
      obtain ⟨v,hv⟩ := hres z (fun j hj => hz (mem_iUnion.mpr ⟨j,hj⟩))
      have hFz : F z = v := by
        have h := hFib z
        rwa [hv, mem_singleton_iff] at h
      ext w
      constructor
      · intro hw
        obtain ⟨w₀,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show w ≠ ∞ from fun h => hJi z (h ▸ hw))
        have hm : w₀ ∈ pointFiber J z := hw
        rw [hv, mem_singleton_iff] at hm
        exact congrArg OnePoint.some (hm.trans hFz.symm)
      · intro hw
        have e : w = (F z : Sphere) := hw
        rw [e]
        exact hFib z
    have ht := graph_singleton_tendsto hJ hg hsph
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.mpr
    change Tendsto (((↑) : ℂ → Sphere) ∘ F) (𝓝[A] z) (𝓝 (F z : Sphere))
    rw [show (((↑) : ℂ → Sphere) ∘ F) = g ∘ ((↑) : ℂ → Sphere) by rfl]
    rw [OnePoint.nhdsWithin_coe_image] at ht
    exact ht
  apply measurable_of_isOpen
  intro U hU
  have hA : MeasurableSet A := (MeasurableSet.iUnion fun j => measurableSet_closedBall).compl
  have hm : MeasurableSet ((F ⁻¹' U) ∩ A) := by
    obtain ⟨V,hV,hEq⟩ := continuousOn_iff'.mp hCont U hU
    rw [hEq]
    exact hV.measurableSet.inter hA
  have hEq : F ⁻¹' U = (F ⁻¹' U ∩ A) ∪ ⋃ j, if b j ∈ U then C j else ∅ := by
    ext z
    constructor
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inl ⟨hz,hzA⟩
      · right
        have hz' : z ∈ ⋃ j, C j := by simpa [A] using hzA
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
        have hb : b j ∈ U := hcenter j z hj ▸ hz
        exact mem_iUnion.mpr ⟨j,by simpa [hb] using hj⟩
    · rintro (hz | hz)
      · exact hz.1
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        by_cases hb : b j ∈ U
        · rw [if_pos hb] at hj
          change F z ∈ U
          rwa [hcenter j z hj]
        · simp [hb] at hj
  rw [hEq]
  exact hm.union (MeasurableSet.iUnion fun j => by
    split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.empty)


section
open scoped Interval RealInnerProductSpace

private def axis (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

private lemma norm_axis (i : Fin 2) : ‖axis i‖ = 1 := by
  by_cases hi : i = 0 <;> simp [axis, hi]

private lemma line_add_axis (i : Fin 2) (y x t : ℝ) :
    planeLine i y (x + t) = planeLine i y x + t • axis i := by
  by_cases hi : i = 0 <;> apply Complex.ext <;> simp [planeLine, axis, hi]

private def annulus (a : ℂ) (A B : ℝ) : Set ℂ := ball a B \ closedBall a A

/-- A cutoff equal to one on the inner disk and zero outside the outer disk. -/
private noncomputable def ramp (a : ℂ) (A B : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 ((B ^ 2 - (min B (dist z a)) ^ 2) / (B ^ 2 - A ^ 2)))

private lemma ramp_range (a : ℂ) (A B : ℝ) (z : ℂ) : 0 ≤ ramp a A B z ∧ ramp a A B z ≤ 1 := by
  unfold ramp
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma ramp_one {a z : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hz : dist z a ≤ A) :
    ramp a A B z = 1 := by
  have hd : 0 < B ^ 2 - A ^ 2 := by nlinarith
  rw [ramp, min_eq_right (hz.trans hAB.le), min_eq_left]
  apply le_max_of_le_right
  apply (le_div_iff₀ hd).mpr
  nlinarith [dist_nonneg (x := z) (y := a)]

private lemma ramp_zero {a z : ℂ} {A B : ℝ} (hz : B ≤ dist z a) : ramp a A B z = 0 := by
  simp [ramp, min_eq_left hz]

private lemma ramp_mid {a z : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hz : z ∈ annulus a A B) :
    ramp a A B z = (B ^ 2 - dist z a ^ 2) / (B ^ 2 - A ^ 2) := by
  have hza : A < dist z a := lt_of_not_ge hz.2
  have hzb : dist z a < B := hz.1
  have hd : 0 < B ^ 2 - A ^ 2 := by nlinarith
  rw [ramp, min_eq_right hzb.le, max_eq_right (by apply div_nonneg <;> nlinarith), min_eq_right]
  apply (div_le_iff₀ hd).mpr
  nlinarith

private lemma ramp_lipschitz {a : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    LipschitzWith (Real.toNNReal (2 * B / (B ^ 2 - A ^ 2))) (ramp a A B) := by
  have hb : 0 < B := hA.trans_lt hAB
  have hd : 0 < B ^ 2 - A ^ 2 := by nlinarith
  apply LipschitzWith.of_dist_le_mul
  intro z w
  let u := min B (dist z a)
  let v := min B (dist w a)
  have huv : |u - v| ≤ dist z w := by
    apply le_trans (abs_min_sub_min_le_max _ _ _ _)
    simpa using abs_dist_sub_le z w a
  have hu : 0 ≤ u := le_min hb.le dist_nonneg
  have hv : 0 ≤ v := le_min hb.le dist_nonneg
  have hsum : u + v ≤ 2 * B := by
    have h₁ : u ≤ B := min_le_left _ _
    have h₂ : v ≤ B := min_le_left _ _
    linarith
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  unfold ramp
  change |min 1 (max 0 ((B^2-u^2)/(B^2-A^2))) - min 1 (max 0 ((B^2-v^2)/(B^2-A^2)))| ≤ _
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hd]
  rw [show B ^ 2 - u ^ 2 - (B ^ 2 - v ^ 2) = (v - u) * (u + v) by ring,
    abs_mul, abs_sub_comm v u, abs_of_nonneg (add_nonneg hu hv)]
  calc
    _ ≤ (dist z w * (2 * B)) / (B ^ 2 - A ^ 2) := by gcongr
    _ = _ := by ring

private noncomputable def rampDeriv (a : ℂ) (A B : ℝ) (i : Fin 2) (z : ℂ) : ℝ :=
  (annulus a A B).indicator (fun z => 2 * planeProj i (z - a) / (B ^ 2 - A ^ 2)) z

private lemma ramp_lineDeriv {a : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (i : Fin 2) :
    ∀ᵐ z : ℂ ∂volume, HasLineDerivAt ℝ (ramp a A B) (rampDeriv a A B i z) z (-axis i) := by
  have hn (t : ℝ) : ∀ᵐ z : ℂ ∂volume, z ∉ sphere a t :=
    ae_iff.mpr (by
      rw [show {z : ℂ | ¬ z ∉ sphere a t} = sphere a t by ext; simp]
      exact Measure.addHaar_sphere (volume : Measure ℂ) a t)
  filter_upwards [hn A, hn B] with z hzA hzB
  let p : ℝ → ℂ := fun t => z + t • (-axis i)
  have hp : Continuous p := by fun_prop
  have hp0 : p 0 = z := by simp [p]
  have hdc : Continuous (fun t => dist (p t) a) := hp.dist continuous_const
  change HasDerivAt ((ramp a A B) ∘ p) _ 0
  by_cases hlt : dist z a < A
  · have hn : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p t) a < A :=
      hdc.continuousAt.eventually_lt continuousAt_const (by simpa [hp0] using hlt)
    rw [rampDeriv, indicator_of_notMem (show z ∉ annulus a A B from fun hz => hz.2 hlt.le)]
    apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    exact hn.mono fun t ht => ramp_one hA hAB ht.le
  by_cases hgt : B < dist z a
  · have hn : ∀ᶠ t in 𝓝 (0 : ℝ), B < dist (p t) a :=
      continuousAt_const.eventually_lt hdc.continuousAt (by simpa [hp0] using hgt)
    rw [rampDeriv, indicator_of_notMem (show z ∉ annulus a A B from fun hz => hgt.not_gt hz.1)]
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    exact hn.mono fun t ht => ramp_zero ht.le
  have hza : A < dist z a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hzA)
  have hzb : dist z a < B := lt_of_le_of_ne (le_of_not_gt hgt) hzB
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ annulus a A B := by
    have hl : ∀ᶠ t in 𝓝 (0 : ℝ), A < dist (p t) a :=
      continuousAt_const.eventually_lt hdc.continuousAt (by simpa [hp0] using hza)
    have hu : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p t) a < B :=
      hdc.continuousAt.eventually_lt continuousAt_const (by simpa [hp0] using hzb)
    filter_upwards [hl, hu] with t ht hu
    exact ⟨hu, not_le.mpr ht⟩
  rw [rampDeriv, indicator_of_mem (show z ∈ annulus a A B from ⟨hzb, not_le.mpr hza⟩)]
  have hlin : HasDerivAt (fun t : ℝ => p t - a) (-axis i) 0 := by
    simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const (-axis i)).const_add z |>.sub_const a
  have hinner : ⟪z - a, -axis i⟫ = -planeProj i (z - a) := by
    by_cases hi : i = 0
    · simp [axis, planeProj, Complex.inner, hi]
    · simp [axis, planeProj, Complex.inner, hi, Complex.mul_re]
      ring
  have hd := ((hlin.norm_sq.const_sub (B ^ 2)).div_const (B ^ 2 - A ^ 2))
  simp only [hp0, hinner, mul_neg, neg_neg] at hd
  apply hd.congr_of_eventuallyEq
  exact hn.mono fun t ht => by simpa [Function.comp_def, dist_eq_norm] using ramp_mid hA ht

private noncomputable def planeParam (i : Fin 2) : ℝ × ℝ ≃ᵐ ℂ :=
  if i = 0 then MeasurableEquiv.prodComm.trans Complex.measurableEquivRealProd.symm
  else Complex.measurableEquivRealProd.symm

private lemma planeParam_apply (i : Fin 2) (p : ℝ × ℝ) :
    planeParam i p = planeLine i p.1 p.2 := by
  by_cases hi : i = 0
  · rw [planeParam, if_pos hi, planeLine, if_pos hi]; rfl
  · rw [planeParam, if_neg hi, planeLine, if_neg hi]; rfl

private lemma planeParam_preserving (i : Fin 2) :
    MeasurePreserving (planeParam i) volume volume := by
  have h := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  by_cases hi : i = 0
  · rw [planeParam, if_pos hi, Measure.volume_eq_prod]
    exact h.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  · simp [planeParam, hi, h]

/-- A coordinate difference integrated against the cutoff. Each unselected disk contributes
at most the length of its target projection times the measure of the starting points that hit its
boundary. -/
private lemma bounded_difference_integral {I : Type} [Countable I]
    {D : Set ℂ} {f F U : ℂ → ℂ} {J : Set (Sphere × Sphere)}
    {a b : I → ℂ} {r s : I → ℝ} {R : ℝ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hJ : IsClosed J) (hJc : ∀ p : Sphere, IsConnected {q : Sphere | (p,q) ∈ J})
    (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    (hJD : ∀ z ∈ D, pointFiber J z = {f z})
    (hF : ∀ z, F z ∈ pointFiber J z)
    (hFb : ∀ j, ∀ z ∈ closedBall (a j) (r j), F z = b j)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hball : ∀ j, ∀ z ∈ closedBall (a j) (r j), pointFiber J z = closedBall (b j) (s j))
    (i : Fin 2)
    (htrace : ∀ᵐ y ∂volume,
      volume (⋃ x ∈ {x : ℝ | planeLine i y x ∈ Dᶜ ∧
        ∀ j, planeLine i y x ∉ closedBall (a j) (r j)},
        planeProj i '' pointFiber J (planeLine i y x)) = 0)
    (S : Finset I) (hrs : Summable (fun j => r j * s j))
    (hU : EqOn U F (ball 0 R)) (hUmeas : Measurable U) (hUm : Integrable (planeProj i ∘ U))
    (hInt : IntegrableOn (fun z => ‖deriv f z‖) (D ∩ ball 0 R))
    {ψ : ℂ → ℝ} (hψ : Measurable ψ) (hψr : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1)
    {h : ℝ} (hh : 0 < h)
    (hseg : ∀ z, ψ z ≠ 0 → ∀ t ∈ Icc (0 : ℝ) h,
      z + t • axis i ∈ ball 0 R ∧
        ∀ j ∈ S, z + t • axis i ∉ closedBall (a j) (r j)) :
    (∫ z, ψ z * (planeProj i (U (z + h • axis i)) - planeProj i (U z))) ≤
      h * ((∫ z in D ∩ ball 0 R, ‖deriv f z‖) + 8 * ∑' j : {j // j ∉ S}, r j * s j) := by
  classical
  let E := planeParam i
  let H : ℂ → ENNReal := (D ∩ ball 0 R).indicator (fun z => ENNReal.ofReal ‖deriv f z‖)
  have hDm := (hD.inter (isOpen_ball : IsOpen (ball (0 : ℂ) R))).measurableSet
  have hHm : Measurable H := by
    rw [show H = (D ∩ ball 0 R).piecewise (fun z => ENNReal.ofReal ‖deriv f z‖) 0 from
      piecewise_eq_indicator.symm]
    apply ContinuousOn.measurable_piecewise _ _ hDm
    · exact (ENNReal.continuous_ofReal.comp continuous_norm).comp_continuousOn
        ((hf.deriv hD).mono inter_subset_left).continuousOn
    · exact continuous_const.continuousOn
  let G := H ∘ E
  have hGm : Measurable G := hHm.comp E.measurable
  let P := planeProj i ∘ U
  let A (z : ℂ) := ψ z * (P (z + h • axis i) - P z)
  let C (p : ℝ × ℝ) := ∫⁻ t in Icc (0 : ℝ) h, G (p.1, p.2 + t)
  let V (p : ℝ × ℝ) := ∑' j : {j // j ∉ S},
    ({p | circleSweep (a j) (r j) i h p} : Set (ℝ × ℝ)).indicator
      (fun _ => ENNReal.ofReal (2 * s j)) p
  have hAint : Integrable A := by
    have hshift : Integrable (fun z => P (z + h • axis i)) :=
      (measurePreserving_add_right volume (h • axis i)).integrable_comp_of_integrable hUm
    apply (hshift.sub hUm).bdd_mul hψ.aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hψr z).1] using (hψr z).2)
  have htrans (y x : ℝ) : C (y,x) = ∫⁻ t in Icc x (x+h), G (y,t) := by
    have hpre : (fun t : ℝ => t + x) ⁻¹' Icc x (x+h) = Icc 0 h := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
    have he := (measurePreserving_add_right volume x).setLIntegral_comp_preimage
      (f := fun t => G (y,t)) (s := Icc x (x+h)) measurableSet_Icc (hGm.comp (by fun_prop))
    rw [hpre] at he
    simpa [C, add_comm x] using he
  have hCm : Measurable C := by
    let tF : (ℝ × ℝ) × ℝ → ENNReal := fun q => G (q.1.1,q.1.2+q.2)
    have htF : Measurable tF := hGm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
    exact htF.lintegral_prod_right' (ν := volume.restrict (Icc 0 h))
  have hpBound : ∀ᵐ p : ℝ × ℝ ∂volume, ENNReal.ofReal |A (E p)| ≤ C p + V p := by
    have hm : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal |A (E p)| ≤ C p + V p} := by
      apply measurableSet_le
      · have hPm : Measurable P := (planeProj_continuous i).measurable.comp hUmeas
        have hAm : Measurable A := hψ.mul ((hPm.comp (measurable_id.add_const _)).sub hPm)
        exact (hAm.comp E.measurable).abs.ennreal_ofReal
      · apply Measurable.add
        · exact hCm
        · exact Measurable.tsum (fun j => measurable_const.indicator (circleSweep_measurable _ _ _ _))
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [htrace] with y hy
    apply ae_of_all
    intro x
    rw [show E (y,x) = planeLine i y x from planeParam_apply i _]
    let z := planeLine i y x
    by_cases hz : ψ z = 0
    · simp [A, z, hz]
    have hline (v : ℝ) (hv : v ∈ Icc x (x+h)) :
        planeLine i y v ∈ ball 0 R ∧
          ∀ j ∈ S, planeLine i y v ∉ closedBall (a j) (r j) := by
      have he : z + (v-x) • axis i = planeLine i y v := by
        rw [← line_add_axis]; congr 2; ring
      rw [← he]
      apply hseg z hz (v-x)
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hu := hline x (left_mem_Icc.mpr (by linarith : x ≤ x + h))
    have hv := hline (x+h) (right_mem_Icc.mpr (by linarith : x ≤ x+h))
    have hbnd := slice_difference_bound hD hf hJ hJc hJi hJD hF hFb hs hball
      (show x ≤ x+h by linarith) hy S (fun j hj t ht => (hline t ht).2 j hj)
    calc
      ENNReal.ofReal |A z| ≤ ENNReal.ofReal |planeProj i (F (planeLine i y (x + h))) - planeProj i (F z)| := by
        change ENNReal.ofReal |ψ z * (planeProj i (U (z + h • axis i)) - planeProj i (U z))| ≤ _
        rw [← line_add_axis, hU hv.1, hU hu.1, abs_mul, abs_of_nonneg (hψr z).1]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hψr z).2)
      _ ≤ C (y,x) + V (y,x) := hbnd.trans (add_le_add ?_ ?_)
    · rw [htrans]
      rw [← setLIntegral_indicator (hD.measurableSet.preimage (planeLine_continuous i y).measurable)]
      apply le_of_eq
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp [G, H, E]
      rw [planeParam_apply]
      by_cases hDt : t ∈ (planeLine i y) ⁻¹' D
      · have hm : planeLine i y t ∈ D ∩ ball 0 R := ⟨hDt, (hline t ht).1⟩
        rw [indicator_of_mem hDt, indicator_of_mem hm]
      · have hm : planeLine i y t ∉ D ∩ ball 0 R := fun h => hDt h.1
        rw [indicator_of_notMem hDt, indicator_of_notMem hm]
    · change (∑' j : {j // j ∉ S}, _) ≤ ∑' j : {j // j ∉ S}, _
      apply ENNReal.tsum_le_tsum
      intro j
      by_cases hj : hitsCircle (a j) (r j) i y x (x+h)
      · have hhj : (y,x) ∈ {p | circleSweep (a j) (r j) i h p} := circleSweep_of_hits (hr j) hj
        rw [if_pos hj, indicator_of_mem hhj]
      · simp [hj]
  have hC : ∫⁻ p, C p = ENNReal.ofReal h * ENNReal.ofReal (∫ z in D ∩ ball 0 R, ‖deriv f z‖) := by
    rw [integrated_translates hGm]
    simp only [G, E, Function.comp_apply]
    rw [(planeParam_preserving i).lintegral_comp hHm,
      lintegral_indicator hDm, ← ofReal_integral_eq_lintegral_ofReal hInt]
    exact ae_of_all _ (fun z => norm_nonneg _)
  have hV : ∫⁻ p, V p ≤ ENNReal.ofReal (8*h) * ENNReal.ofReal (∑' j : {j // j ∉ S}, r j * s j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j : {j // j ∉ S} => mul_nonneg (hr j) (hs j)) (hrs.subtype _)]
    exact integrated_disk_sweeps (fun j : {j // j ∉ S} => hr j) (fun j => hs j) i hh.le
  have hpos : 0 ≤ (∫ z in D ∩ ball 0 R, ‖deriv f z‖) := integral_nonneg (fun _ => norm_nonneg _)
  have hpos' : 0 ≤ ∑' j : {j // j ∉ S}, r j * s j := tsum_nonneg (fun j => mul_nonneg (hr j) (hs j))
  have habs : ENNReal.ofReal (∫ z, |A z|) ≤
      ENNReal.ofReal (h * ((∫ z in D ∩ ball 0 R, ‖deriv f z‖) + 8 * ∑' j : {j // j ∉ S}, r j * s j)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [Real.norm_eq_abs] using hAint.norm)
      (ae_of_all _ (fun z => abs_nonneg (A z))), ← (planeParam_preserving i).lintegral_comp_emb E.measurableEmbedding]
    refine (lintegral_mono_ae hpBound).trans ?_
    rw [lintegral_add_left hCm]
    refine (add_le_add (le_of_eq hC) hV).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hh.le, ← ENNReal.ofReal_mul (show 0 ≤ 8*h by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact (integral_mono hAint (by simpa [Real.norm_eq_abs] using hAint.norm) (fun z => le_abs_self _)).trans
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp habs)

/-- Translation moves the coordinate difference from the map to the cutoff. -/
private lemma transfer_difference {ψ P : ℂ → ℝ} (hP : Integrable P)
    {K : NNReal} (hψ : LipschitzWith K ψ) (hψr : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1)
    (v : ℂ) (h : ℝ) :
    (∫ z, (h⁻¹ • (ψ (z + h • (-v)) - ψ z)) * P z) =
      h⁻¹ * ∫ z, ψ z * (P (z + h • v) - P z) := by
  have hab (w : ℂ) : Integrable (fun z => ψ (z + w) * P z) := by
    apply hP.bdd_mul ((hψ.continuous.comp (continuous_add_const _)).aestronglyMeasurable)
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hψr _).1] using (hψr (z+w)).2)
  have hp : Integrable (fun z => ψ z * P z) := by simpa using hab 0
  have hA : Integrable (fun z => ψ z * P (z + h • v)) := by
    have he := (measurePreserving_add_right volume (h • v)).integrable_comp_of_integrable (hab (h • (-v)))
    simpa [Function.comp_def, add_assoc] using he
  simp only [smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  simp only [sub_mul, mul_sub]
  rw [integral_sub (hab _) hp, integral_sub hA hp]
  congr 2
  rw [← integral_add_right_eq_self (fun z => ψ (z + h • (-v)) * P z) (h • v)]
  simp [add_assoc]

private lemma annulus_measurable (a : ℂ) (A B : ℝ) : MeasurableSet (annulus a A B) :=
  measurableSet_ball.diff measurableSet_closedBall

private lemma annulus_area {a : ℂ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) :
    (volume : Measure ℂ).real (annulus a A B) = Real.pi * (B ^ 2 - A ^ 2) := by
  have hB := hA.trans hAB.le
  rw [annulus, measureReal_sdiff (closedBall_subset_ball hAB) measurableSet_closedBall,
    measureReal_def, measureReal_def, Complex.volume_ball, Complex.volume_closedBall]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal, hA, hB, NNReal.coe_real_pi]
  ring

private lemma rampDeriv_integrable_mul {U : ℂ → ℂ} {a : ℂ} {A B : ℝ} (i : Fin 2)
    (hU : Integrable (planeProj i ∘ U)) :
    Integrable (fun z => rampDeriv a A B i z * planeProj i (U z)) := by
  apply hU.bdd_mul
  · apply Measurable.aestronglyMeasurable
    exact (((planeProj_continuous i).comp (continuous_id.sub continuous_const)).measurable.const_mul 2 |>.div_const _).indicator
      (annulus_measurable _ _ _)
  · apply ae_of_all
    intro z
    change ‖rampDeriv a A B i z‖ ≤ 2 * max 0 B / |B^2-A^2|
    by_cases hz : z ∈ annulus a A B
    · rw [rampDeriv, indicator_of_mem hz, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
      exact (proj_le_norm i _).trans ((by simpa [dist_eq_norm] using (mem_ball.mp hz.1).le : ‖z-a‖ ≤ B).trans (le_max_right _ _))
    · rw [rampDeriv, indicator_of_notMem hz, norm_zero]
      positivity

private lemma rampDeriv_flux {U : ℂ → ℂ} {a : ℂ} {A B : ℝ}
    (hU : ∀ i, Integrable (planeProj i ∘ U)) :
    (∑ i : Fin 2, ∫ z, rampDeriv a A B i z * planeProj i (U z)) =
      (2 / (B^2 - A^2)) * (∫ z in annulus a A B, ⟪z-a, U z⟫) := by
  rw [← integral_finsetSum _ (fun i _ => rampDeriv_integrable_mul i (hU i)), ← integral_const_mul,
    ← integral_indicator (annulus_measurable a A B)]
  apply congrArg (fun (u : ℂ → ℝ) => ∫ z, u z)
  funext z
  by_cases hz : z ∈ annulus a A B
  · simp [rampDeriv, hz, Fin.sum_univ_two, planeProj, Complex.inner, Complex.mul_re]
    ring
  · simp [rampDeriv, hz]

private lemma annulus_integrable_inner {U : ℂ → ℂ} {a : ℂ} {A B : ℝ} {M : ℝ}
    (hU : Measurable U) (hM : ∀ z ∈ annulus a A B, ‖U z‖ ≤ M) :
    IntegrableOn (fun z => ⟪z-a, U z⟫) (annulus a A B) := by
  have hfin : volume (annulus a A B) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono sdiff_subset)
  apply (integrableOn_const (C := max 0 B * max 0 M) hfin).mono'
  · exact (((continuous_id.sub continuous_const : Continuous (fun z : ℂ => z - a)).measurable).inner hU).aestronglyMeasurable
  · rw [ae_restrict_iff' (annulus_measurable _ _ _)]
    apply ae_of_all
    intro z hz
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hz' : ‖z-a‖ ≤ max 0 B := ((by simpa [dist_eq_norm] using (mem_ball.mp hz.1).le : ‖z-a‖ ≤ B)).trans (le_max_right _ _)
    exact mul_le_mul hz' ((hM z hz).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

/-- Constant vectors have zero normal flux on a centered annulus. -/
private lemma annulus_const_flux (a b : ℂ) (A B : ℝ) :
    (∫ z in annulus a A B, ⟪z-a,b⟫) = 0 := by
  rw [← integral_indicator (annulus_measurable a A B),
    ← integral_add_right_eq_self (fun z => (annulus a A B).indicator (fun z => ⟪z-a,b⟫) z) a]
  let u : ℂ → ℝ := (annulus 0 A B).indicator (fun z => ⟪z,b⟫)
  have he (z : ℂ) : z + a ∈ annulus a A B ↔ z ∈ annulus 0 A B := by
    simp [annulus, mem_ball, mem_closedBall, dist_eq_norm]
  have hfun (z : ℂ) : (annulus a A B).indicator (fun z => ⟪z-a,b⟫) (z+a) = u z := by
    by_cases hz : z ∈ annulus 0 A B <;> simp [u, hz, he]
  simp only [hfun]
  have hodd (z : ℂ) : u (-z) = -u z := by
    have he : -z ∈ annulus (0 : ℂ) A B ↔ z ∈ annulus (0 : ℂ) A B := by
      simp [annulus, mem_ball, mem_closedBall, dist_eq_norm]
    by_cases hz : z ∈ annulus 0 A B <;> simp [u, hz, he, add_comm]
  have hu := integral_neg_eq_self u (volume : Measure ℂ)
  simp only [hodd, integral_neg] at hu
  linarith

private lemma inner_flux_bound {U : ℂ → ℂ} {a b : ℂ} {A B c : ℝ}
    (hU : Measurable U) (hA : 0 ≤ A) (hAB : A < B)
    (hcol : ∀ z ∈ annulus a A B, dist (U z) b ≤ c) :
    (2 / (B^2 - A^2)) * (∫ z in annulus a A B, ⟪z-a,U z⟫) ≤ 2 * Real.pi * B * c := by
  have hB := hA.trans_lt hAB
  have hd : 0 < B^2 - A^2 := by nlinarith
  have hcb (z : ℂ) (hz : z ∈ annulus a A B) : ‖U z-b‖ ≤ c := by
    simpa [dist_eq_norm] using hcol z hz
  have hUi := annulus_integrable_inner (hU.sub_const b) hcb
  have hbi := annulus_integrable_inner (U := fun _ => b) (a := a) (A := A) (B := B) measurable_const (M := ‖b‖) (fun _ _ => le_rfl)
  have hEq : (∫ z in annulus a A B, ⟪z-a, U z⟫) = ∫ z in annulus a A B, ⟪z-a, U z-b⟫ := by
    simp_rw [inner_sub_right] at hUi ⊢
    have hui : IntegrableOn (fun z => ⟪z-a, U z⟫) (annulus a A B) := by
      have := hUi.add hbi
      change IntegrableOn (fun z => (⟪z-a,U z⟫ - ⟪z-a,b⟫) + ⟪z-a,b⟫) (annulus a A B) at this
      simpa only [sub_add_cancel] using this
    rw [integral_sub hui hbi, annulus_const_flux, sub_zero]
  have hfin : volume (annulus a A B) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono sdiff_subset)
  have hint := setIntegral_mono_on hUi (integrableOn_const (C := B*c) hfin)
    (annulus_measurable a A B) (fun z hz => by
      refine (real_inner_le_norm _ _).trans ?_
      have hz' : ‖z-a‖ ≤ B := by simpa [dist_eq_norm] using (mem_ball.mp hz.1).le
      exact mul_le_mul hz' (hcb z hz) (norm_nonneg _) hB.le)
  rw [setIntegral_const, smul_eq_mul, annulus_area hA hAB] at hint
  rw [hEq]
  calc
    _ ≤ (2 / (B^2-A^2)) * ((Real.pi * (B^2-A^2)) * (B*c)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by field_simp

private lemma annulus_polar (g : ℂ → ℝ) {A B : ℝ} (hA : 0 ≤ A) :
    (∫ z in annulus 0 A B, g z) =
      ∫ p : ℝ × ℝ in Ioo A B ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * g (circleMap 0 p.1 p.2) := by
  rw [← integral_indicator (annulus_measurable 0 A B), ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have hm : MeasurableSet (Ioo A B ×ˢ Ioo (-Real.pi) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Ioo A B ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi :=
    fun p hp => ⟨hA.trans_lt hp.1.1, hp.2⟩
  rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator hm]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hρ : 0 < p.1 := hp.1
  have he : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hmem : Complex.polarCoord.symm p ∈ annulus 0 A B ↔ p ∈ Ioo A B ×ˢ Ioo (-Real.pi) Real.pi := by
    simp [annulus, abs_of_pos hρ, hp.2, and_comm]
  dsimp only
  by_cases hz : Complex.polarCoord.symm p ∈ annulus 0 A B
  · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz), he, smul_eq_mul]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz), smul_zero]

private lemma circle_integral_from_mean {f : ℂ → ℂ} {ρ : ℝ}
    (hm : Real.circleAverage (fun z : ℂ => f ((ρ : ℂ) * z) / ((ρ : ℂ) * z)) 0 1 = 1) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      f (circleMap 0 ρ θ) / circleMap 0 ρ θ) = (2 * Real.pi : ℝ) • (1 : ℂ) := by
  let u : ℝ → ℂ := fun θ => f (circleMap 0 ρ θ) / circleMap 0 ρ θ
  have he (θ : ℝ) : (ρ : ℂ) * circleMap 0 1 θ = circleMap 0 ρ θ := by
    simp [circleMap_zero]
  rw [Real.circleAverage_def] at hm
  simp only [he] at hm
  change (2 * Real.pi)⁻¹ • (∫ θ in 0..2 * Real.pi, u θ) = 1 at hm
  have hi : (∫ θ in 0..2 * Real.pi, u θ) = (2 * Real.pi : ℝ) • (1 : ℂ) := by
    rw [← hm, smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
  have hp : Periodic u (2 * Real.pi) := (periodic_circleMap 0 ρ).comp (fun z => f z / z)
  have hs := hp.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hs
  change (∫ θ in Ioo (-Real.pi) Real.pi, u θ) = _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← hs, hi]

/-- The normalized circle mean gives the same radial flux as the identity on the outer annulus. -/
private lemma outer_annulus_mean {f : ℂ → ℂ} {R₀ A B : ℝ} (hR₀ : 0 < R₀) (hA : R₀ < A)
    (hf : ContinuousOn f (closedBall 0 R₀)ᶜ)
    (hMean : ∀ ρ > R₀, Real.circleAverage (fun z : ℂ => f ((ρ : ℂ) * z) / ((ρ : ℂ) * z)) 0 1 = 1) :
    (∫ z in annulus 0 A B, ⟪z,f z⟫) = ∫ z in annulus 0 A B, ‖z‖^2 := by
  let P := Ioo A B ×ˢ Ioo (-Real.pi) Real.pi
  let K := Icc A B ×ˢ Icc (-Real.pi) Real.pi
  let Z : ℝ × ℝ → ℂ := fun p => circleMap 0 p.1 p.2
  have hZ : Continuous Z := by unfold Z; simp only [circleMap_zero]; fun_prop
  have hnorm (p : ℝ × ℝ) (hp : A ≤ p.1) : ‖Z p‖ = p.1 := by
    change ‖circleMap 0 p.1 p.2‖ = p.1
    rw [norm_circleMap_zero, abs_of_nonneg ((hR₀.trans hA).le.trans hp)]
  have hZmaps : MapsTo Z K (closedBall 0 R₀)ᶜ := by
    intro p hp
    rw [mem_compl_iff, mem_closedBall_zero_iff, hnorm p hp.1.1]
    exact not_le.mpr (hA.trans_le hp.1.1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hPK : P ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hci : ContinuousOn (fun p : ℝ × ℝ => p.1 * ⟪Z p, f (Z p)⟫) K :=
    continuous_fst.continuousOn.mul (hZ.continuousOn.inner (hf.comp hZ.continuousOn hZmaps))
  have hcj : Continuous (fun p : ℝ × ℝ => p.1 * ‖Z p‖^2) := by fun_prop
  rw [annulus_polar _ (hR₀.trans hA).le, annulus_polar _ (hR₀.trans hA).le]
  change (∫ p in P, p.1 * ⟪Z p, f (Z p)⟫) = ∫ p in P, p.1 * ‖Z p‖^2
  have hPi := (hci.integrableOn_compact (μ := volume) hK).mono_set hPK
  have hPj := (hcj.continuousOn.integrableOn_compact (μ := volume) hK).mono_set hPK
  have hμ : (volume : Measure (ℝ × ℝ)).restrict P =
      (volume.restrict (Ioo A B)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold IntegrableOn at hPi hPj
  rw [hμ] at hPi hPj ⊢
  rw [integral_prod _ hPi, integral_prod _ hPj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro ρ hρ
  have hρ' : 0 < ρ := hR₀.trans (hA.trans hρ.1)
  have hval (θ : ℝ) : ⟪Z (ρ,θ), f (Z (ρ,θ))⟫ = ρ ^ 2 * (f (Z (ρ,θ)) / Z (ρ,θ)).re := by
    have hn := hnorm (ρ,θ) hρ.1.le
    have hm : Complex.normSq (Z (ρ,θ)) = ρ ^ 2 := by rw [Complex.normSq_eq_norm_sq, hn]
    rw [Complex.inner, Complex.mul_re, Complex.div_re, hm]
    simp
    field_simp [hρ'.ne']
  have hInt : (∫ θ in Ioo (-Real.pi) Real.pi, (f (Z (ρ, θ)) / Z (ρ, θ)).re) = 2*Real.pi := by
    have hcont : Continuous fun θ => f (Z (ρ,θ)) / Z (ρ,θ) := by
      have hc : Continuous (fun θ : ℝ => Z (ρ,θ)) := hZ.comp (by fun_prop)
      apply Continuous.div
      · apply hf.comp_continuous hc
        intro θ
        rw [mem_compl_iff, mem_closedBall_zero_iff, hnorm (ρ,θ) hρ.1.le]
        exact not_le.mpr (hA.trans hρ.1)
      · exact hc
      · intro θ he
        have hn := hnorm (ρ,θ) hρ.1.le
        rw [he, norm_zero] at hn
        exact hρ'.ne' hn.symm
    have hh := circle_integral_from_mean (hMean ρ (hA.trans hρ.1))
    change (∫ θ in Ioo (-Real.pi) Real.pi, f (Z (ρ,θ)) / Z (ρ,θ)) = _ at hh
    have hi : IntegrableOn (fun θ : ℝ => f (Z (ρ,θ)) / Z (ρ,θ)) (Ioo (-Real.pi) Real.pi) :=
      (hcont.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set
        Ioo_subset_Icc_self
    calc
      _ = Complex.reCLM (∫ θ in Ioo (-Real.pi) Real.pi, f (Z (ρ,θ)) / Z (ρ,θ)) :=
        Complex.reCLM.integral_comp_comm hi
      _ = _ := by simp [hh]
  have hnorm' (θ : ℝ) : ‖Z (ρ,θ)‖ = ρ := hnorm (ρ,θ) hρ.1.le
  simp_rw [hval, hnorm', ← mul_assoc, integral_const_mul, hInt]
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

private lemma outer_flux_bound {f U : ℂ → ℂ} {R₀ A B : ℝ} (hR₀ : 0 < R₀) (hA : R₀ < A) (hAB : A < B)
    (hf : ContinuousOn f (closedBall 0 R₀)ᶜ) (hU : EqOn U f (annulus 0 A B))
    (hMean : ∀ ρ > R₀, Real.circleAverage (fun z : ℂ => f ((ρ : ℂ) * z) / ((ρ : ℂ) * z)) 0 1 = 1) :
    2 * Real.pi * A ^ 2 ≤ (2 / (B^2 - A^2)) * (∫ z in annulus 0 A B, ⟪z-0,U z⟫) := by
  have hA' := hR₀.trans hA
  have hd : 0 < B^2-A^2 := by nlinarith
  have hEq : (∫ z in annulus 0 A B, ⟪z-0,U z⟫) = ∫ z in annulus 0 A B, ⟪z,f z⟫ := by
    apply setIntegral_congr_fun (annulus_measurable _ _ _)
    intro z hz
    simp only [sub_zero, hU hz]
  rw [hEq, outer_annulus_mean hR₀ hA hf hMean]
  have hfin : volume (annulus (0 : ℂ) A B) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono sdiff_subset)
  have hi : IntegrableOn (fun z : ℂ => ‖z‖^2) (annulus 0 A B) :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  have hb := setIntegral_mono_on (integrableOn_const (C := A^2) hfin) hi
    (annulus_measurable 0 A B) (fun z hz => by
      have h := lt_of_not_ge (mem_closedBall_zero_iff.not.mp hz.2)
      nlinarith)
  rw [setIntegral_const, smul_eq_mul, annulus_area hA'.le hAB] at hb
  calc
    _ = (2 / (B^2-A^2)) * ((Real.pi * (B^2-A^2)) * A^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- The two coordinate slices estimate the flux through the outer circle and the selected disks. -/
private lemma planar_flux_estimate {I : Type} [Countable I]
    {D : Set ℂ} {f : ℂ → ℂ} {J : Set (Sphere × Sphere)}
    {a b : I → ℂ} {r s : I → ℝ} {R : ℝ}
    (hR : 0 < R) (hD : IsOpen D) (hK : IsCompact Dᶜ)
    (hKsub : Dᶜ ⊆ ball 0 (R - 1))
    (hf : DifferentiableOn ℂ f D) (hfi : InjOn f D)
    (hn : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹))
    (hJ : IsClosed J) (hJc : ∀ p : Sphere, IsConnected {q : Sphere | (p,q) ∈ J})
    (hJi : ∀ z : ℂ, ((z : Sphere),∞) ∉ J)
    (hJD : ∀ z ∈ D, pointFiber J z = {f z})
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (ha : ∀ j, closedBall (a j) (r j) ⊆ Dᶜ)
    (hpa : Pairwise (Disjoint on fun j => closedBall (a j) (r j)))
    (hpb : Pairwise (Disjoint on fun j => closedBall (b j) (s j)))
    (hball : ∀ j, ∀ z ∈ closedBall (a j) (r j), pointFiber J z = closedBall (b j) (s j))
    (hres : ∀ z : ℂ, (∀ j, z ∉ closedBall (a j) (r j)) → ∃ w, pointFiber J z = {w})
    (htrace : ∀ i, ∀ᵐ y ∂volume,
      volume (⋃ x ∈ {x : ℝ | planeLine i y x ∈ Dᶜ ∧
        ∀ j, planeLine i y x ∉ closedBall (a j) (r j)},
        planeProj i '' pointFiber J (planeLine i y x)) = 0) :
    ∀ S : Finset I, 2 * (Real.pi * R^2) ≤ 2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑ j ∈ S, r j * s j) + 16 * (∑' j : {j // j ∉ S}, r j * s j) := by
  classical
  intro S
  obtain ⟨F,hFmeas,hF,hFcenters⟩ := graph_select_center hJ hJi hs hpa hball hres
  obtain ⟨B,hBc,hB⟩ := graph_images_compact hJ hJi (isCompact_closedBall (0 : ℂ) R)
  have hfr : IsBounded (f '' (D ∩ ball 0 R)) := by
    apply hBc.isBounded.subset
    rintro _ ⟨z,hz,rfl⟩
    apply hB z (ball_subset_closedBall hz.2)
    rw [hJD z hz.1]
    exact mem_singleton _
  have hInt := derivative_integrable hD hf hfi hfr
  obtain ⟨B',hB'c,hB'⟩ := graph_images_compact hJ hJi hK
  have hrs : Summable (fun j => r j * s j) := by
    have h₁ := disk_square_summable hr hK.isBounded
      (fun j => ball_subset_closedBall.trans (ha j)) (family_disjoint hpa)
    have h₂ := disk_square_summable hs hB'c.isBounded (fun j => by
      have hj := mem_closedBall_self (hr j) (x := a j)
      apply ball_subset_closedBall.trans
      rw [← hball j (a j) hj]
      exact hB' _ (ha j hj)) (family_disjoint hpb)
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hr j) (hs j))
      (fun j => by nlinarith [sq_nonneg (r j - s j)]) ((h₁.add h₂).div_const 2)
  let R₀ := max (R - 1) (R / 2)
  have hR₀ : 0 < R₀ := (by linarith : 0 < R / 2).trans_le (le_max_right _ _)
  have hext : (closedBall (0 : ℂ) R₀)ᶜ ⊆ D := by
    intro z hz
    by_contra hn'
    exact hz (ball_subset_closedBall (ball_subset_ball (le_max_left _ _) (hKsub hn')))
  have hMean (ρ : ℝ) (hρ : R₀ < ρ) :
      Real.circleAverage (fun z : ℂ => f ((ρ : ℂ) * z) / ((ρ : ℂ) * z)) 0 1 = 1 :=
    normalized_circle_mean hR₀ hρ (hf.mono hext) hn
  have hCollar (j : I) {ε : ℝ} (hε : 0 < ε) :
      ∃ δ > 0, ∀ z ∈ closedBall (a j) (r j + δ), dist (F z) (b j) < s j + ε := by
    obtain ⟨δ,hδ,hsub⟩ := graph_disk_collars hJ hJi (hr j) (hball j) hε
    exact ⟨δ,hδ,fun z hz => mem_ball.mp (hsub z hz (hF z))⟩
  let U := (ball (0 : ℂ) R).indicator F
  have hU : EqOn U F (ball 0 R) := fun z hz => indicator_of_mem hz F
  have hUm : Measurable U := hFmeas.indicator measurableSet_ball
  obtain ⟨M,hM0,hM⟩ := hBc.isBounded.exists_pos_norm_le
  have hUint (i : Fin 2) : Integrable (planeProj i ∘ U) := by
    have hbnd : Integrable ((ball (0 : ℂ) R).indicator (fun _ => M)) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_ne_top)
    apply hbnd.mono' ((planeProj_continuous i).measurable.comp hUm).aestronglyMeasurable
    apply ae_of_all
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hz]
      simp only [Function.comp_apply, Real.norm_eq_abs, hU hz]
      exact (proj_le_norm i _).trans (hM _ (hB _ (ball_subset_closedBall hz) (hF z)))
    · simp [U, hz, planeProj]
  let C := (∫ z in D ∩ ball 0 R, ‖deriv f z‖) + 8 * ∑' j : {j // j ∉ S}, r j * s j
  have hR₀R : R₀ < R := max_lt (by linarith) (by linarith)
  have finite_width (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        2 * Real.pi * (R - 2*δ)^2 ≤ 2*C + ∑ j ∈ S, 2 * Real.pi * (r j + 2*δ) * (s j + ε) := by
    choose d hd hdf using fun j => hCollar j hε
    have ecollar : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j ∈ S, 2*δ < d j := by
      apply S.eventually_all.mpr
      intro j hj
      filter_upwards [Ioo_mem_nhdsGT (half_pos (hd j))] with δ hδ
      linarith [hδ.2]
    have edisj : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
        r j + r k + 4*δ < dist (a j) (a k) := by
      apply S.eventually_all.mpr
      intro j hj
      apply S.eventually_all.mpr
      intro k hk
      by_cases hjk : j = k
      · exact Filter.Eventually.of_forall (fun _ h => (h hjk).elim)
      have hz := (disjoint_closedBall_closedBall_iff (hr j) (hr k)).mp (hpa hjk)
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (dist (a j) (a k) - r j - r k) / 4 by linarith)] with δ hδ _
      linarith [hδ.2]
    filter_upwards [ecollar, edisj, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4),
      Ioo_mem_nhdsGT (show 0 < (R-R₀)/2 by linarith)] with δ hc hsep hδ hδR
    have hδ0 : 0 < δ := hδ.1
    let A := R - 2*δ
    let B₀ := R - δ
    let A' (j : I) := r j + δ
    let B' (j : I) := r j + 2*δ
    have hA : R₀ < A := by dsimp [A]; linarith [hδR.2]
    have hAB : A < B₀ := by dsimp [A, B₀]; linarith
    have hA' (j : I) : 0 ≤ A' j := add_nonneg (hr j) hδ0.le
    have hA'B' (j : I) : A' j < B' j := by dsimp [A', B']; linarith
    have hBB : B₀ < R := by dsimp [B₀]; linarith
    have hIn (j : I) : closedBall (a j) (B' j) ⊆ ball 0 A := by
      intro z hz
      have hd' : 0 ≤ 2*δ := by positivity
      have hth := (isCompact_closedBall (a j) (r j)).cthickening_eq_biUnion_closedBall hd'
      rw [cthickening_closedBall hd' (hr j), add_comm (2*δ)] at hth
      have hz' : z ∈ ⋃ w ∈ closedBall (a j) (r j), closedBall w (2*δ) := hth ▸ hz
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz'
      have hw' := mem_ball.mp (hKsub (ha j hw))
      exact mem_ball.mpr (by dsimp [A]; linarith [dist_triangle z w (0 : ℂ), mem_closedBall.mp hzw, hδ.2])
    have hdis (j k : I) (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k) :
        Disjoint (closedBall (a j) (B' j)) (closedBall (a k) (B' k)) :=
      closedBall_disjoint_closedBall (by dsimp [B']; linarith [hsep j hj k hk hne])
    -- Subtract the cutoffs of the disjoint disk collars from the outer cutoff.
    let ψ (z : ℂ) := ramp 0 A B₀ z - ∑ j ∈ S, ramp (a j) (A' j) (B' j) z
    have hψL : ∃ K : NNReal, LipschitzWith K ψ := by
      have hsum (Q : Finset I) : ∃ K : NNReal,
          LipschitzWith K (fun z => ∑ j ∈ Q, ramp (a j) (A' j) (B' j) z) := by
        induction Q using Finset.induction_on with
        | empty =>
          refine ⟨0, ?_⟩
          simp only [Finset.sum_empty]
          exact LipschitzWith.const (0 : ℝ)
        | insert j Q hj ih =>
          obtain ⟨K,hK⟩ := ih
          exact ⟨_, by simpa only [Finset.sum_insert hj] using (ramp_lipschitz (a := a j) (hA' j) (hA'B' j)).add hK⟩
      obtain ⟨K,hK⟩ := hsum S
      exact ⟨_, (ramp_lipschitz (a := (0 : ℂ)) (hR₀.le.trans hA.le) hAB).sub hK⟩
    obtain ⟨K,hψL⟩ := hψL
    have hsum_eq {z : ℂ} {j : I} (hj : j ∈ S) (hz : z ∈ closedBall (a j) (B' j)) :
        (∑ k ∈ S, ramp (a k) (A' k) (B' k) z) = ramp (a j) (A' j) (B' j) z := by
      apply Finset.sum_eq_single_of_mem j hj
      intro k hk hkj
      apply ramp_zero
      exact le_of_not_ge (fun h => disjoint_left.mp (hdis k j hk hj hkj) h hz)
    have hψr (z : ℂ) : 0 ≤ ψ z ∧ ψ z ≤ 1 := by
      by_cases hz : ∃ j ∈ S, z ∈ closedBall (a j) (B' j)
      · obtain ⟨j,hj,hz⟩ := hz
        dsimp [ψ]
        rw [hsum_eq hj hz, ramp_one (hR₀.le.trans hA.le) hAB (mem_ball.mp (hIn j hz)).le]
        constructor <;> linarith [(ramp_range (a j) (A' j) (B' j) z).1,
          (ramp_range (a j) (A' j) (B' j) z).2]
      · have he : (∑ j ∈ S, ramp (a j) (A' j) (B' j) z) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          exact ramp_zero (le_of_not_ge (fun h => hz ⟨j,hj,h⟩))
        simpa [ψ, he] using ramp_range 0 A B₀ z
    have hsupport {z : ℂ} (hz : ψ z ≠ 0) :
        dist z 0 < B₀ ∧ ∀ j ∈ S, A' j < dist z (a j) := by
      constructor
      · by_contra! h
        have hs0 (j : I) (hj : j ∈ S) : ramp (a j) (A' j) (B' j) z = 0 := by
          apply ramp_zero
          exact le_of_not_ge (fun hn => not_lt_of_ge h ((mem_ball.mp (hIn j hn)).trans hAB))
        apply hz
        simp [ψ, ramp_zero h, Finset.sum_eq_zero hs0]
      · intro j hj
        by_contra! hn
        have hzj : z ∈ closedBall (a j) (B' j) := hn.trans (hA'B' j).le
        apply hz
        simp only [ψ, hsum_eq hj hzj, ramp_one (hA' j) (hA'B' j) hn,
          ramp_one (hR₀.le.trans hA.le) hAB (mem_ball.mp (hIn j hzj)).le, sub_self]
    have hseg (i : Fin 2) {h : ℝ} (hh : h < δ) (z : ℂ) (hz : ψ z ≠ 0) (t : ℝ) (ht : t ∈ Icc 0 h) :
        z + t • axis i ∈ ball 0 R ∧
          ∀ j ∈ S, z + t • axis i ∉ closedBall (a j) (r j) := by
      have ht' : ‖t • axis i‖ = t := by simp [norm_axis, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hd' : dist (z + t • axis i) z = t := by rw [dist_eq_norm, add_sub_cancel_left, ht']
      have hz' := hsupport hz
      refine ⟨mem_ball.mpr ?_,?_⟩
      · have hl := dist_triangle (z + t • axis i) z (0 : ℂ)
        rw [hd'] at hl
        dsimp [B₀] at hz'
        linarith [hl, hz'.1, ht.2]
      · intro j hj hcontra
        have hl := dist_triangle z (z + t • axis i) (a j)
        rw [dist_comm z (z + t • axis i), hd'] at hl
        have hj' := hz'.2 j hj
        dsimp [A'] at hj'
        linarith [mem_closedBall.mp hcontra, ht.2]
    have hDir (i : Fin 2) :
        (∫ z, (rampDeriv 0 A B₀ i z - ∑ j ∈ S, rampDeriv (a j) (A' j) (B' j) i z) * planeProj i (U z)) ≤ C := by
      have hAi : ∀ᵐ z : ℂ ∂volume,
          ∀ j : I, HasLineDerivAt ℝ (ramp (a j) (A' j) (B' j))
            (rampDeriv (a j) (A' j) (B' j) i z) z (-axis i) :=
        ae_all_iff.mpr (fun j => ramp_lineDeriv (hA' j) (hA'B' j) i)
      have hDψ : ∀ᵐ z : ℂ ∂volume, lineDeriv ℝ ψ z (-axis i) =
          rampDeriv 0 A B₀ i z - ∑ j ∈ S, rampDeriv (a j) (A' j) (B' j) i z := by
        filter_upwards [ramp_lineDeriv (a := 0) (hR₀.le.trans hA.le) hAB i, hAi] with z h₁ h₂
        apply HasLineDerivAt.lineDeriv
        exact (show HasDerivAt (fun t : ℝ => ramp 0 A B₀ (z + t • (-axis i))) _ 0 from h₁).sub
          (HasDerivAt.fun_sum fun j (_ : j ∈ S) => h₂ j)
      have hLim := hψL.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (hUint i) (-axis i)
      have hEq : (∫ z, lineDeriv ℝ ψ z (-axis i) * (planeProj i ∘ U) z) =
          ∫ z, (rampDeriv 0 A B₀ i z - ∑ j ∈ S, rampDeriv (a j) (A' j) (B' j) i z) * planeProj i (U z) :=
        integral_congr_ae (hDψ.mono (fun z hz => congrArg (· * planeProj i (U z)) hz))
      rw [hEq] at hLim
      apply le_of_tendsto hLim
      filter_upwards [Ioo_mem_nhdsGT hδ0] with h hh
      rw [transfer_difference (hUint i) hψL hψr (axis i) h]
      have hb := bounded_difference_integral hD hf hJ hJc hJi hJD hF hFcenters hr hs hball
        i (htrace i) S hrs hU hUm (hUint i) hInt hψL.continuous.measurable hψr hh.1
        (hseg i hh.2)
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.1.le)).trans_eq (by
        change h⁻¹ * (h * C) = C
        rw [← mul_assoc, inv_mul_cancel₀ hh.1.ne', one_mul])
    have hDir' (i : Fin 2) :
        (∫ z, rampDeriv 0 A B₀ i z * planeProj i (U z)) -
          (∑ j ∈ S, ∫ z, rampDeriv (a j) (A' j) (B' j) i z * planeProj i (U z)) ≤ C := by
      have he := hDir i
      simp_rw [sub_mul, Finset.sum_mul] at he
      rwa [integral_sub (rampDeriv_integrable_mul i (hUint i))
        (integrable_finsetSum _ fun j _ => rampDeriv_integrable_mul i (hUint i)),
        integral_finsetSum _ (fun j _ => rampDeriv_integrable_mul i (hUint i))] at he
    have hBoth := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hDir' i)
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := S), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, two_nsmul] at hBoth
    simp_rw [rampDeriv_flux hUint] at hBoth
    have hout : EqOn U f (annulus 0 A B₀) := by
      intro z hz
      have hzball : z ∈ ball (0 : ℂ) R := ball_subset_ball hBB.le hz.1
      have hzD := hext (show z ∈ (closedBall (0 : ℂ) R₀)ᶜ from
        fun hn => hz.2 (closedBall_subset_closedBall hA.le hn))
      rw [hU hzball]
      simpa only [hJD z hzD, mem_singleton_iff] using hF z
    have hout' := outer_flux_bound hR₀ hA hAB (hf.continuousOn.mono hext) hout hMean
    have hin (j : I) (hj : j ∈ S) :
        (2 / ((B' j)^2-(A' j)^2)) * (∫ z in annulus (a j) (A' j) (B' j), ⟪z-a j,U z⟫) ≤
          2 * Real.pi * B' j * (s j + ε) := by
      apply inner_flux_bound hUm (hA' j) (hA'B' j)
      intro z hz
      have hz₀ : z ∈ closedBall (a j) (B' j) := ball_subset_closedBall hz.1
      have hb : z ∈ ball (0 : ℂ) R := (ball_subset_ball (hAB.trans hBB).le) (hIn j hz₀)
      rw [hU hb]
      exact (hdf j z (closedBall_subset_closedBall (by dsimp [B']; linarith [hc j hj]) hz₀)).le
    have hin' := Finset.sum_le_sum hin
    change 2 * Real.pi * A^2 ≤ 2*C + ∑ j ∈ S, 2 * Real.pi * B' j * (s j + ε)
    linarith only [hout', hBoth, hin']
  have lim_width (ε : ℝ) (hε : 0 < ε) :
      2 * Real.pi * R^2 ≤ 2*C + ∑ j ∈ S, 2 * Real.pi * r j * (s j + ε) := by
    have hl : Continuous (fun δ : ℝ => 2 * Real.pi * (R-2*δ)^2) := by fun_prop
    have hr' : Continuous (fun δ : ℝ => 2*C + ∑ j ∈ S, 2 * Real.pi * (r j + 2*δ) * (s j + ε)) := by
      fun_prop
    have hh := le_of_tendsto_of_tendsto (hl.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (hr'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (finite_width ε hε)
    simpa using hh
  have hlim : 2 * Real.pi * R^2 ≤ 2*C + ∑ j ∈ S, 2 * Real.pi * r j * s j := by
    have hr' : Continuous (fun ε : ℝ => 2*C + ∑ j ∈ S, 2 * Real.pi * r j * (s j + ε)) := by
      fun_prop
    have hh := le_of_tendsto_of_tendsto (f := fun _ : ℝ => 2 * Real.pi * R^2) tendsto_const_nhds
      (hr'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * Real.pi * R^2 ≤ 2*C + ∑ j ∈ S, 2 * Real.pi * r j * (s j + ε) from by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact lim_width ε hε)
    simpa using hh
  have hsum : (∑ j ∈ S, 2 * Real.pi * r j * s j) = 2 * Real.pi * ∑ j ∈ S, r j * s j := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hsum] at hlim
  dsimp [C] at hlim
  linarith

end

theorem h1 : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H1 := by
  classical
  intro G g hG hi hg hf hn hG' L S T ht D f
  let W := g '' G
  have hiW : ∞ ∈ W := hf ▸ mem_image_of_mem g hi
  obtain ⟨k,hk,hkG,hkg,hgk⟩ := hg.2.2
  have hgcont : ContinuousOn g G := fun p hp => (hg.1 p hp).1.continuousWithinAt
  have hkcont : ContinuousOn k W := fun p hp => (hk p hp).1.continuousWithinAt
  have hgW : MapsTo g G W := hg.2.1
  obtain ⟨hDo,hDc,hK⟩ := planar_domain hG.1 hG.2.1.2 hi
  change IsOpen D at hDo
  change IsPreconnected D at hDc
  change IsCompact Dᶜ at hK
  obtain ⟨hfinite,hd,hinj⟩ := finite_map hi hg hf
  change (∀ z ∈ D, (f z : Sphere) = g (z : Sphere)) at hfinite
  change InjOn f D at hinj
  have hd' : DifferentiableOn ℂ f D := fun z hz => (hd z hz).1.differentiableAt.differentiableWithinAt
  let J := matchedGraph G W g
  have hJ : IsClosed J := matchedGraph_closed hG.1 hG'.1 g
  have hJdom {p : Sphere} (hp : p ∈ G) : matchedFiber G W g p = {g p} :=
    matchedFiber_domain hG.1 hgcont hgW hp
  have hJp {p : Sphere} (hp : p ∉ G) :
      ∃ q ∈ Wᶜ, matchedFiber G W g p = componentFiber W q :=
    matchedFiber_component hG.1 hG.2.1.2 hi hgcont hgW hkcont hG'.1 hkg hgk hkG hp
  have hJp' {q : Sphere} (hq : q ∉ W) :
      ∃ p ∈ Gᶜ, matchedFiber W G k q = componentFiber G p :=
    matchedFiber_component hG'.1 hG'.2.1.2 hiW hkcont hkG hgcont hG.1 hgk hkg hgW hq
  have hJc (p : Sphere) : IsConnected {q : Sphere | (p,q) ∈ J} := by
    change IsConnected (matchedFiber G W g p)
    by_cases hp : p ∈ G
    · rw [hJdom hp]
      exact isConnected_singleton
    · obtain ⟨q,hq,he⟩ := hJp hp
      rw [he]
      exact componentFiber_connected W q
  have hJin {z : ℂ} (hz : z ∈ D) : pointFiber J z = {f z} := by
    change ((↑) : ℂ → Sphere) ⁻¹' matchedFiber G W g (z : Sphere) = _
    rw [hJdom hz, ← hfinite z hz]
    ext w
    simp [OnePoint.coe_injective.eq_iff]
  have hJinf (z : ℂ) : ((z : Sphere),∞) ∉ J := by
    change ∞ ∉ matchedFiber G W g (z : Sphere)
    by_cases hz : (z : Sphere) ∈ G
    · rw [hJdom hz, ← hfinite z hz]
      exact fun he => OnePoint.coe_ne_infty _ he.symm
    · obtain ⟨q,hq,he⟩ := hJp hz
      rw [he, componentFiber, if_neg (show q ∉ W from hq)]
      exact fun hi' => (connectedComponentIn_subset _ _ hi' : (∞ : Sphere) ∈ Wᶜ) hiW
  let C := {C : Set Sphere // ∃ p ∉ G, C = componentFiber G p}
  have hw (j : C) : ∃ z : ℂ, (z : Sphere) ∉ G ∧ j.val = componentFiber G (z : Sphere) := by
    obtain ⟨p,hp,he⟩ := j.2
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show p ≠ ∞ from fun h => hp (h.symm ▸ hi))
    exact ⟨z,hp,he⟩
  choose x hx he using hw
  have hw' (j : C) : ∃ z : ℂ, (z : Sphere) ∉ W ∧
      matchedFiber G W g (x j : Sphere) = componentFiber W (z : Sphere) := by
    obtain ⟨p,hp,he⟩ := hJp (hx j)
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp
      (show p ≠ ∞ from fun h => (show p ∉ W from hp) (h.symm ▸ hiW))
    exact ⟨z,hp,he⟩
  choose y hy hm using hw'
  choose a₀ r₀ hr₀ ha₀ using fun j => planar_components hG hi (hx j)
  choose b₀ s₀ hs₀ hb₀ using fun j => planar_components hG' hiW (hy j)
  have hA (j : C) : ((↑) : ℂ → Sphere) ⁻¹' j.val = closedBall (a₀ j) (r₀ j) := by
    rw [he j, pullback_comp hi (hx j), ha₀ j]
  have hB (j : C) :
      ((↑) : ℂ → Sphere) ⁻¹' componentFiber W (y j : Sphere) = closedBall (b₀ j) (s₀ j) := by
    rw [pullback_comp hiW (hy j), hb₀ j]
  have hAs (j : C) : closedBall (a₀ j) (r₀ j) ⊆ Dᶜ := by
    rw [← ha₀ j]
    exact connectedComponentIn_subset _ _
  have hBs (j : C) : closedBall (b₀ j) (s₀ j) ⊆ (f '' D)ᶜ := by
    rw [← hb₀ j]
    rintro w hw ⟨z,hz,heq⟩
    have hw' : (w : Sphere) ∈ Wᶜ := by
      change w ∈ ((↑) : ℂ → Sphere) ⁻¹' Wᶜ
      exact connectedComponentIn_subset _ _ hw
    exact hw' ⟨(z : Sphere),hz, (hfinite z hz).symm.trans (congrArg OnePoint.some heq)⟩
  have hAm {j : C} {z : ℂ} (hz : z ∈ closedBall (a₀ j) (r₀ j)) :
      componentFiber G (z : Sphere) = j.val := by
    rw [← hA j, he j] at hz
    exact (componentFiber_eq hz).symm.trans (he j).symm
  have hpa : Pairwise (Disjoint on fun j => closedBall (a₀ j) (r₀ j)) := by
    intro j l hne
    apply disjoint_left.mpr
    intro z hz hz'
    exact hne (Subtype.ext ((hAm hz).symm.trans (hAm hz')))
  have hDmatch (j : C) {z : ℂ} (hz : z ∈ closedBall (a₀ j) (r₀ j)) :
      matchedFiber G W g (z : Sphere) = componentFiber W (y j : Sphere) := by
    rw [← hm j]
    have heq : componentFiber G (z : Sphere) = componentFiber G (x j : Sphere) :=
      (hAm hz).trans (he j)
    ext w
    constructor <;> rintro ⟨v,⟨u,hu,huv⟩,hvw⟩
    · have h' : u ∈ componentFiber G (z : Sphere) := hu
      exact ⟨v,⟨u,show u ∈ componentFiber G (x j : Sphere) from heq ▸ h',huv⟩,hvw⟩
    · have h' : u ∈ componentFiber G (x j : Sphere) := hu
      exact ⟨v,⟨u,show u ∈ componentFiber G (z : Sphere) from heq.symm ▸ h',huv⟩,hvw⟩
  have hpb : Pairwise (Disjoint on fun j => closedBall (b₀ j) (s₀ j)) := by
    intro j l hne
    apply disjoint_left.mpr
    intro z hzj hzl
    have hzj' : (z : Sphere) ∈ matchedFiber G W g (x j : Sphere) := by
      rw [hm j]
      change z ∈ ((↑) : ℂ → Sphere) ⁻¹' componentFiber W (y j : Sphere)
      rwa [hB j]
    have hzl' : (z : Sphere) ∈ matchedFiber G W g (x l : Sphere) := by
      rw [hm l]
      change z ∈ ((↑) : ℂ → Sphere) ⁻¹' componentFiber W (y l : Sphere)
      rwa [hB l]
    have hzW : (z : Sphere) ∉ W := by
      have h : z ∈ connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' (g '' G))ᶜ (y j) := by
        rwa [hb₀ j]
      exact (connectedComponentIn_subset _ _ h : z ∈ (((↑) : ℂ → Sphere) ⁻¹' (g '' G))ᶜ)
    obtain ⟨p,hp,heqp⟩ := hJp' hzW
    have hjp : (x j : Sphere) ∈ componentFiber G p := heqp ▸ matchedGraph_invert hgW hkg hgk hkG hzj'
    have hlp : (x l : Sphere) ∈ componentFiber G p := heqp ▸ matchedGraph_invert hgW hkg hgk hkG hzl'
    exact hne (Subtype.ext ((he j).trans ((componentFiber_eq hjp).symm.trans
      ((componentFiber_eq hlp).trans (he l).symm))))
  let P : Set C := {j | 0 < r₀ j}
  let Q : Set C := {j | 0 < s₀ j}
  have hP : P.Countable := Set.PairwiseDisjoint.countable_of_isOpen (s := fun j => ball (a₀ j) (r₀ j))
    ((family_disjoint hpa).set_pairwise P) (fun _ _ => isOpen_ball) (fun _ hj => nonempty_ball.mpr hj)
  have hQ : Q.Countable := Set.PairwiseDisjoint.countable_of_isOpen (s := fun j => ball (b₀ j) (s₀ j))
    ((family_disjoint hpb).set_pairwise Q) (fun _ _ => isOpen_ball) (fun _ hj => nonempty_ball.mpr hj)
  let I : Type := ↑(P ∪ Q)
  have hI : Countable I := (hP.union hQ).to_subtype
  let a : I → ℂ := fun j => a₀ j
  let b : I → ℂ := fun j => b₀ j
  let r : I → ℝ := fun j => r₀ j
  let s : I → ℝ := fun j => s₀ j
  have hsmall {z : ℂ} (hz : (z : Sphere) ∉ G)
      (hav : ∀ j : I, z ∉ closedBall (a j) (r j)) :
      ∃ w : ℂ, componentFiber G (z : Sphere) = {(z : Sphere)} ∧
        matchedFiber G W g (z : Sphere) = {(w : Sphere)} := by
    let j : C := ⟨componentFiber G (z : Sphere),z,hz,rfl⟩
    have hzj : z ∈ closedBall (a₀ j) (r₀ j) := hA j ▸ componentFiber_mem G (z : Sphere)
    have hj : j ∉ P ∪ Q := fun h => hav ⟨j,h⟩ hzj
    have hrj : r₀ j = 0 := le_antisymm (le_of_not_gt fun h => hj (Or.inl h)) (hr₀ j)
    have hsj : s₀ j = 0 := le_antisymm (le_of_not_gt fun h => hj (Or.inr h)) (hs₀ j)
    have hj₁ : componentFiber G (z : Sphere) = {(z : Sphere)} := by
      have hh := hA j
      rw [hrj, closedBall_zero] at hh
      have hza : z = a₀ j := by simpa [hrj] using hzj
      rw [← hza] at hh
      have hsub : j.val ⊆ range ((↑) : ℂ → Sphere) := by
        intro p hp
        apply OnePoint.ne_infty_iff_exists.mp
        intro h
        have hpn : ∞ ∈ Gᶜ := connectedComponentIn_subset _ _
          (by simpa only [j, componentFiber, if_neg hz, h] using hp)
        exact hpn hi
      have := congrArg (fun A : Set ℂ => ((↑) : ℂ → Sphere) '' A) hh
      rwa [image_preimage_eq_of_subset hsub, image_singleton] at this
    have hj₂ : matchedFiber G W g (z : Sphere) = {(b₀ j : Sphere)} := by
      rw [hDmatch j hzj]
      have hh := hB j
      rw [hsj,closedBall_zero] at hh
      have hsub : componentFiber W (y j : Sphere) ⊆ range ((↑) : ℂ → Sphere) := by
        intro p hp
        apply OnePoint.ne_infty_iff_exists.mp
        intro h
        have hpn : ∞ ∈ Wᶜ := connectedComponentIn_subset _ _
          (by simpa only [componentFiber, if_neg (hy j), h] using hp)
        exact hpn hiW
      have := congrArg (fun A : Set ℂ => ((↑) : ℂ → Sphere) '' A) hh
      rwa [image_preimage_eq_of_subset hsub, image_singleton] at this
    exact ⟨b₀ j,hj₁,hj₂⟩
  have hres : ∀ z : ℂ, (∀ j : I, z ∉ closedBall (a j) (r j)) → ∃ w, pointFiber J z = {w} := by
    intro z hz
    by_cases h : z ∈ D
    · exact ⟨f z,hJin h⟩
    · obtain ⟨w,_,hw⟩ := hsmall h hz
      refine ⟨w,?_⟩
      change ((↑) : ℂ → Sphere) ⁻¹' matchedFiber G W g (z : Sphere) = _
      rw [hw]
      ext v
      simp [OnePoint.coe_injective.eq_iff]
  have htrace : ∀ i, ∀ᵐ y₀ ∂volume,
      volume (⋃ x₀ ∈ {u : ℝ | planeLine i y₀ u ∈ Dᶜ ∧
        ∀ j : I, planeLine i y₀ u ∉ closedBall (a j) (r j)},
        planeProj i '' pointFiber J (planeLine i y₀ x₀)) = 0 := by
    intro i
    filter_upwards [ht i] with y₀ hy₀
    refine measure_mono_null ?_ hy₀
    intro v hv
    obtain ⟨x₀,hx₀,w,hw,rfl⟩ := mem_iUnion₂.mp hv
    let z := planeLine i y₀ x₀
    have hz : (z : Sphere) ∉ G := hx₀.1
    obtain ⟨w₀,hj₁,hj₂⟩ := hsmall hz hx₀.2
    have hclose : (z : Sphere) ∈ closure G := by
      obtain ⟨w,hw,hwG⟩ := sphere_component_meets_closure hG.1 hi hz
      change componentFiber G (z : Sphere) = _ at hj₁
      have hw' : w ∈ componentFiber G (z : Sphere) := by simpa [componentFiber,hz] using hw
      rw [hj₁, mem_singleton_iff] at hw'
      exact hw' ▸ hwG
    have : NeBot (𝓝[G] (z : Sphere)) := mem_closure_iff_nhdsWithin_neBot.mp hclose
    have hlim : limUnder (𝓝[G] (z : Sphere)) g = (w₀ : Sphere) :=
      (graph_singleton_tendsto hJ (fun p hp => by
        change g p ∈ matchedFiber G W g p
        rw [hJdom hp]
        exact mem_singleton _) hj₂).limUnder_eq
    have hw' : w = w₀ := by
      apply OnePoint.coe_injective
      have hw' : (w : Sphere) ∈ matchedFiber G W g (z : Sphere) := hw
      rwa [hj₂, mem_singleton_iff] at hw'
    refine ⟨x₀,⟨hz, ?_⟩,?_⟩
    · change connectedComponentIn Gᶜ (z : Sphere) = {(z : Sphere)}
      simpa only [componentFiber, if_neg hz] using hj₁
    · change planeProj i (finiteCoord (limUnder (𝓝[G] (z : Sphere)) g)) = planeProj i w
      rw [hlim,hw']
      rfl
  obtain ⟨R₀,hR₀⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R := max R₀ 1 + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hKR : Dᶜ ⊆ ball 0 (R - 1) := hR₀.trans
    (ball_subset_ball (by dsimp [R]; linarith [le_max_left R₀ 1]))
  have hne : (D ∩ ball 0 R).Nonempty := by
    let w : ℂ := (R - 1 : ℝ)
    have hw : ‖w‖ = R - 1 := by
      change ‖((R - 1 : ℝ) : ℂ)‖ = R - 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      dsimp [R]
      linarith [le_max_right R₀ (1 : ℝ)]
    refine ⟨w, ?_, ?_⟩
    · exact of_not_not fun h => (by simpa [mem_ball_zero_iff, hw] using hKR h : False)
    · rw [mem_ball_zero_iff, hw]
      linarith
  refine ⟨I,hI,a,b,r,s,R,hR,hDo,hDc,hd',hinj,?_,hne,fun j => hr₀ j,
    fun j => hs₀ j,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    apply of_not_not
    intro h
    exact hz (ball_subset_closedBall (ball_subset_ball (by linarith) (hKR h)))
  · intro j l h
    exact family_disjoint hpa (fun he => h (Subtype.ext he))
  · intro j
    exact disjoint_left.mpr fun z hz hw => hAs j (ball_subset_closedBall hw) hz
  · intro j
    exact ball_subset_closedBall.trans ((hAs j).trans (hKR.trans (ball_subset_ball (by linarith))))
  · intro j l h
    exact family_disjoint hpb (fun he => h (Subtype.ext he))
  · intro j
    exact disjoint_left.mpr fun z hz hw => hBs j (ball_subset_closedBall hw) hz
  · apply planar_flux_estimate (I := I) (a := a) (b := b) (r := r) (s := s)
      hR hDo hK hKR hd' hinj hn hJ hJc hJinf
      (fun z hz => hJin hz) (fun j => hr₀ j) (fun j => hs₀ j) (fun j => hAs j)
      (fun j l h => hpa (fun he => h (Subtype.ext he)))
      (fun j l h => hpb (fun he => h (Subtype.ext he)))
    · intro j z hz
      change ((↑) : ℂ → Sphere) ⁻¹' matchedFiber G W g (z : Sphere) = _
      rw [hDmatch j hz, hB j]
    · exact hres
    · exact htrace

end OMA.CircleDomainLengthArea

theorem arxiv2409CircleDomainAreaProof : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H1 :=
  OMA.CircleDomainLengthArea.h1



namespace OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1

namespace Proof_H2

open Set Function Metric Bornology Filter MeasureTheory Complex
open scoped Topology

private lemma det_toSpanSingleton_real (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma lintegral_complex_polar (F : ℂ → ENNReal) :
    ∫⁻ z : ℂ, F z =
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * F ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding F]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
  simp only [smul_eq_mul, polarCoord_symm_apply]
  congr 2
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma norm_ofReal_mul_exp_I {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arg_ofReal_mul_exp_I {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  rw [Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ.1, by linarith [hθ.2]⟩

private lemma annulus_measurable_image {f : ℂ → ℂ} {R r M : ℝ}
    (hRr : R < r) (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ) :
    MeasurableSet (f '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}) := by
  let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
  let C : ℕ → Set ℂ := fun k =>
    {z : ℂ | r + 1 / ((k : ℝ) + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ M - 1 / ((k : ℝ) + 1)}
  have hA_eq : A = ⋃ k : ℕ, C k := by
    ext z
    simp only [A, C, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hrz, hzM⟩
      have hmin : 0 < min (‖z‖ - r) (M - ‖z‖) := lt_min (by linarith) (by linarith)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmin
      refine ⟨k, ?_, ?_⟩
      · have := lt_of_lt_of_le hk (min_le_left _ _)
        linarith
      · have := lt_of_lt_of_le hk (min_le_right _ _)
        linarith
    · rintro ⟨k, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  change MeasurableSet (f '' A)
  rw [hA_eq, image_iUnion]
  refine MeasurableSet.iUnion fun k => ?_
  have hclosed : IsClosed (C k) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hbdd : IsBounded (C k) :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset (fun z hz => by
      simp only [mem_closedBall_zero_iff]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hz.2])
  have hcomp : IsCompact (C k) := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hsub : C k ⊆ (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hz.1]
  exact (hcomp.image_of_continuousOn (hf_diff.continuousOn.mono hsub)).isClosed.measurableSet

private lemma inv_mem_compl_closedBall {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw0 : w ≠ 0) (hw : w ∈ ball (0 : ℂ) R⁻¹) :
    w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_lt : ‖w‖ < R⁻¹ := by simpa [mem_ball_zero_iff] using hw
  exact (lt_inv_comm₀ hR hw_pos).mpr hw_lt

private lemma g_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hf_asymp : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹)) :
    DifferentiableOn ℂ (fun w : ℂ => if w = 0 then 0 else f w⁻¹ - w⁻¹) (ball (0 : ℂ) R⁻¹) := by
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hball_nhds : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR))
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball_nhds]
  constructor
  · intro w hw
    have hw0 : w ≠ 0 := by simpa using hw.2
    have hwinv : w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := inv_mem_compl_closedBall hR hw0 hw.1
    have hdiff_inv : DifferentiableAt ℂ (fun u : ℂ => f u⁻¹ - u⁻¹) w := by
      have hf' : DifferentiableAt ℂ f w⁻¹ :=
        hf_diff.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hwinv)
      exact (hf'.comp w (differentiableAt_inv hw0)).sub (differentiableAt_inv hw0)
    have hev : g =ᶠ[𝓝 w] fun u : ℂ => f u⁻¹ - u⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      simp only [g, if_neg hu]
    exact (hdiff_inv.congr_of_eventuallyEq hev).differentiableWithinAt
  · change ContinuousAt g 0
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨C, hC_ev⟩ := hf_asymp.bound
    obtain ⟨M₀, _, hM₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hC_ev
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set δ : ℝ := min (ε / C') (1 / (max M₀ 0 + 1))
    have hδ_pos : 0 < δ := lt_min (div_pos hε hC'_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    simp only [dist_eq_norm, g, if_pos rfl, sub_zero]
    by_cases hw0 : w = 0
    · simpa [hw0] using hε
    · rw [if_neg hw0]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < δ := by simpa [dist_eq_norm] using hw
      have hw_lt1 : ‖w‖ < 1 / (max M₀ 0 + 1) := lt_of_lt_of_le hw_lt (min_le_right _ _)
      have hwinv_gt : M₀ < ‖w⁻¹‖ := by
        rw [norm_inv]
        have hpos1 : 0 < max M₀ 0 + 1 := by positivity
        have h1 : max M₀ 0 + 1 < ‖w‖⁻¹ := by
          rw [lt_inv_comm₀ hpos1 hw_pos]
          simpa [one_div] using hw_lt1
        linarith [le_max_left M₀ 0]
      have hbound : ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖(w⁻¹)⁻¹‖ :=
        hM₀ (by simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hwinv_gt)
      rw [inv_inv] at hbound
      have hw_lt2 : ‖w‖ < ε / C' := lt_of_lt_of_le hw_lt (min_le_left _ _)
      have hC_le : C ≤ C' := le_max_left C 1
      calc ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖w‖ := hbound
        _ ≤ C' * ‖w‖ := mul_le_mul_of_nonneg_right hC_le (le_of_lt hw_pos)
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left hw_lt2 hC'_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC'_pos)

private lemma circle_mean_deriv_f {f g : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ∫ θ in (-Real.pi)..Real.pi, deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) := by
  have hρ : 0 < ρ := lt_trans hR hRρ
  set s : ℝ := ρ⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hρ
  have hs_lt : s < R⁻¹ := inv_strictAnti₀ hR hRρ
  let ψ : ℂ → ℂ := fun w => 1 - w ^ 2 * deriv g w
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R⁻¹) := by
    have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R⁻¹) := hg_diff.deriv isOpen_ball
    exact (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).mul hdg)
  have hsub_closed : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) R⁻¹ := by
    intro w hw
    simp only [mem_closedBall_zero_iff] at hw
    simp only [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw hs_lt
  have hsub_open : ball (0 : ℂ) s ⊆ ball (0 : ℂ) R⁻¹ :=
    Subset.trans ball_subset_closedBall hsub_closed
  have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (w := (0 : ℂ)) (R := s) (s := ∅)
    countable_empty (mem_ball_self hs_pos)
    (hψ_diff.continuousOn.mono hsub_closed)
    (fun w hw => hψ_diff.differentiableAt (isOpen_ball.mem_nhds (hsub_open hw.1)))
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  rw [hψ0, mul_one] at hci
  have hci_eq : ∮ z in C((0 : ℂ), s), ψ z / (z - 0) =
      Complex.I * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [deriv_circleMap, smul_eq_mul, sub_zero]
    have hcm_eq : circleMap (0 : ℂ) s t = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      simp [circleMap]
    have hcm_ne : circleMap (0 : ℂ) s t ≠ 0 := by
      rw [hcm_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) (Complex.exp_ne_zero _)
    rw [hcm_eq] at hcm_ne ⊢
    field_simp [hcm_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)]
  rw [hci_eq] at hci
  have hint_0_2pi : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hci]
    ring
  have hper : Function.Periodic (fun t : ℝ => ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (2 * Real.pi) := by
    intro t
    have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]
  have hint_sym : ∫ t in (-Real.pi)..Real.pi,
      ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h3 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h2, h3, hint_0_2pi] at h1
    exact h1
  have hint_neg : ∫ θ in (-Real.pi)..Real.pi,
      ψ ((s : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at hcomp
    rw [hcomp, hint_sym]
  rw [← hint_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  set z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = ρ := norm_ofReal_mul_exp_I hρ θ
  have hz_ne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hz_norm]
    exact ne_of_gt hρ
  have hz_inv : z⁻¹ = (s : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    simp only [z, s, mul_inv, Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
    simp only [mem_ball_zero_iff, norm_inv, hz_norm]
    exact hs_lt
  have hdg : HasDerivAt g (deriv g z⁻¹) z⁻¹ :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).hasDerivAt
  have hd_comp : HasDerivAt (fun u : ℂ => u + g u⁻¹) (1 + deriv g z⁻¹ * -(z ^ 2)⁻¹) z :=
    (hasDerivAt_id z).add (hdg.comp z (hasDerivAt_inv hz_ne))
  have hev : f =ᶠ[𝓝 z] fun u : ℂ => u + g u⁻¹ := by
    have hopen : IsOpen {u : ℂ | R < ‖u‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (by simpa [hz_norm] using hRρ)] with u hu
    exact hfg u hu
  have hdf : HasDerivAt f (1 + deriv g z⁻¹ * -(z ^ 2)⁻¹) z := hd_comp.congr_of_eventuallyEq hev
  rw [hdf.deriv]
  simp only [ψ, hz_inv]
  rw [← hz_inv]
  ring

private lemma circle_sq_deriv_ge {f g : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ENNReal.ofReal (2 * Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
  have hρ : 0 < ρ := lt_trans hR hRρ
  let φ : ℝ → ℂ := fun θ => deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hφ_cont : Continuous φ := by
    have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R)ᶜ :=
      (hf_diff.deriv isClosed_closedBall.isOpen_compl).continuousOn
    refine hdf_cont.comp_continuous (by fun_prop) (fun θ => ?_)
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_ofReal_mul_exp_I hρ θ]
    exact hRρ
  have hnorm_int : IntegrableOn (fun θ => ‖φ θ‖ ^ 2) (Ioo (-Real.pi) Real.pi) :=
    (((continuous_norm.comp hφ_cont).pow 2).continuousOn.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hlhs : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖φ θ‖ ^ 2) =
      ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ 2) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hnorm_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hlhs]
  apply ENNReal.ofReal_le_ofReal
  have hre_int : IntervalIntegrable (fun θ => (φ θ).re) volume (-Real.pi) Real.pi :=
    (Complex.continuous_re.comp hφ_cont).intervalIntegrable _ _
  have hsq_int : IntervalIntegrable (fun θ => ‖φ θ‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((continuous_norm.comp hφ_cont).pow 2).intervalIntegrable _ _
  have hmono : ∫ θ in (-Real.pi)..Real.pi, (2 * (φ θ).re - 1) ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((hre_int.const_mul 2).sub intervalIntegrable_const) hsq_int (fun θ _ => ?_)
    have hns : ‖φ θ‖ ^ 2 = (φ θ).re ^ 2 + (φ θ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith [sq_nonneg ((φ θ).re - 1), sq_nonneg (φ θ).im]
  have hre_val : ∫ θ in (-Real.pi)..Real.pi, (φ θ).re = 2 * Real.pi := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hφ_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    have hmean := circle_mean_deriv_f hR hRρ hg_diff hfg
    simpa [Complex.reCLM_apply, φ, hmean] using hcomm
  have hlin : ∫ θ in (-Real.pi)..Real.pi, (2 * (φ θ).re - 1) = 2 * Real.pi := by
    rw [intervalIntegral.integral_sub (hre_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hre_val, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private lemma volume_image_annulus_ge {f g : ℂ → ℂ} {R r M : ℝ}
    (hR : 0 < R) (hRr : R < r) (hrM : r < M)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hf_inj : InjOn f (closedBall (0 : ℂ) R)ᶜ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) ≤
      volume (f '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}) := by
  let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith [hz.1]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (s := A) (f := f)
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
    hA_open.measurableSet
    (fun z hz =>
      ((hf_diff.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (hA_sub hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hf_inj.mono hA_sub) (fun _ => 1)
  have hvol_eq : volume (f '' A) =
      ∫⁻ z in A, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
    have h1 : ∫⁻ x in f '' A, (1 : ENNReal) = volume (f '' A) := by simp
    rw [← h1, hcov]
    refine setLIntegral_congr_fun hA_open.measurableSet (fun z _ => ?_)
    rw [det_toSpanSingleton_real, abs_of_nonneg (sq_nonneg _), mul_one]
  rw [hvol_eq, ← lintegral_indicator hA_open.measurableSet, lintegral_complex_polar]
  have hS_sub : Ioo r M ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun ρ hρ => lt_trans (lt_trans hR hRr) hρ.1) Subset.rfl
  have hstep1 :
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * A.indicator (fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2))
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
      ∫⁻ p : ℝ × ℝ in Ioo r M ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioo r M ×ˢ Ioo (-Real.pi) Real.pi
    · have hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := hS_sub hp
      have hρ : 0 < p.1 := lt_trans (lt_trans hR hRr) hp.1.1
      have hmem : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ A := by
        simp only [A, mem_ofPred_eq, norm_ofReal_mul_exp_I hρ p.2]
        exact hp.1
      simp only [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hmem]
    · rw [indicator_of_notMem hp]
      by_cases hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [indicator_of_mem hp']
        have hnotA : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ A := by
          intro hmem
          apply hp
          simp only [A, mem_ofPred_eq, norm_ofReal_mul_exp_I hp'.1 p.2] at hmem
          exact ⟨hmem, hp'.2⟩
        simp only [indicator_of_notMem hnotA, mul_zero]
      · rw [indicator_of_notMem hp']
  rw [hstep1]
  have hae_prod : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
        ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2))
      ((volume.prod volume).restrict (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R)ᶜ :=
      (hf_diff.deriv isClosed_closedBall.isOpen_compl).continuousOn
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) (closedBall (0 : ℂ) R)ᶜ := by
      intro p hp
      have hρ : 0 < p.1 := lt_trans (lt_trans hR hRr) hp.1.1
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_ofReal_mul_exp_I hρ p.2]
      exact lt_trans hRr hp.1.1
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) :=
      (ENNReal.continuous_ofReal.comp continuous_fst).continuousOn
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2))
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((continuous_norm.comp_continuousOn (hdf_cont.comp hmap.continuousOn hmaps)).pow 2))
    exact (h1.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mul
      (h2.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hae_prod]
  have hradial :
      ∫⁻ ρ in Ioo r M, ENNReal.ofReal (2 * Real.pi * ρ) ≤
      ∫⁻ ρ in Ioo r M, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * ENNReal.ofReal (‖deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun ρ hρ => ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hρ_pos : 0 < ρ := lt_trans (lt_trans hR hRr) hρ.1
    have h2pi : ENNReal.ofReal (2 * Real.pi * ρ) = ENNReal.ofReal ρ * ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_mul (le_of_lt hρ_pos)]
      congr 1; ring
    rw [h2pi]
    exact mul_le_mul' le_rfl (circle_sq_deriv_ge hR (lt_trans hRr hρ.1) hf_diff hg_diff hfg)
  refine le_trans ?_ hradial
  have hint_rad : IntegrableOn (fun ρ : ℝ => 2 * Real.pi * ρ) (Ioo r M) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rad
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ_pos : 0 < ρ := lt_trans (lt_trans hR hRr) hρ.1
      positivity)]
  have hval : ∫ ρ in Ioo r M, 2 * Real.pi * ρ = Real.pi * (M ^ 2 - r ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hrM)]
    have hd : ∀ ρ ∈ uIcc r M, HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * ρ) ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (Real.pi * (((2 : ℕ) : ℝ) * ρ ^ (2 - 1))) ρ :=
        (hasDerivAt_pow 2 ρ).const_mul Real.pi
      have hval' : Real.pi * (((2 : ℕ) : ℝ) * ρ ^ (2 - 1)) = 2 * Real.pi * ρ := by
        norm_num
        ring
      rwa [hval'] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable r M)]
    ring
  rw [hval]

private lemma g_local_bounds {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹)) (hg0 : g 0 = 0) :
    ∃ δ C₁ C₂ : ℝ, 0 < δ ∧ δ < R⁻¹ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁) ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖) ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2) := by
  set δ : ℝ := R⁻¹ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < R⁻¹ := half_lt_self (inv_pos.mpr hR)
  have hsub : closedBall (0 : ℂ) δ ⊆ ball (0 : ℂ) R⁻¹ := by
    intro w hw
    simp only [mem_closedBall_zero_iff] at hw
    simp only [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw hδ_lt
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R⁻¹) := hg_diff.deriv isOpen_ball
  have hd2g_diff : DifferentiableOn ℂ (deriv (deriv g)) (ball (0 : ℂ) R⁻¹) :=
    hdg_diff.deriv isOpen_ball
  have hcomp : IsCompact (closedBall (0 : ℂ) δ) := isCompact_closedBall 0 δ
  have hne : (closedBall (0 : ℂ) δ).Nonempty := ⟨0, mem_closedBall_self (le_of_lt hδ_pos)⟩
  obtain ⟨w₁, _, hw₁⟩ := hcomp.exists_isMaxOn hne
    ((continuous_norm.comp_continuousOn (hdg_diff.continuousOn.mono hsub)))
  obtain ⟨w₂, _, hw₂⟩ := hcomp.exists_isMaxOn hne
    ((continuous_norm.comp_continuousOn (hd2g_diff.continuousOn.mono hsub)))
  set C₁ : ℝ := ‖deriv g w₁‖
  set C₂ : ℝ := ‖deriv (deriv g) w₂‖
  have hC₁_nn : 0 ≤ C₁ := norm_nonneg _
  have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
  have hdg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁ := fun w hw => hw₁ hw
  have hd2g_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv (deriv g) w‖ ≤ C₂ := fun w hw => hw₂ hw
  have hg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖ := by
    intro w hw
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := g) (s := closedBall (0 : ℂ) δ) (C := C₁)
      (fun u hu => hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu)))
      hdg_le (convex_closedBall 0 δ) (mem_closedBall_self (le_of_lt hδ_pos)) hw
    simpa [hg0] using hmvt
  have hg_quad : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2 := by
    intro w hw
    let φ : ℂ → ℂ := fun u => g u - deriv g 0 * u
    have hφ_diff : ∀ u ∈ closedBall (0 : ℂ) δ, DifferentiableAt ℂ φ u := by
      intro u hu
      exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu))).sub
        (differentiableAt_id.const_mul (deriv g 0))
    have hφ_deriv : ∀ u ∈ closedBall (0 : ℂ) δ, deriv φ u = deriv g u - deriv g 0 := by
      intro u hu
      have h1 := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu))).hasDerivAt
      have h2 := (hasDerivAt_id u).const_mul (deriv g 0)
      have h3 : HasDerivAt φ (deriv g u - deriv g 0 * 1) u := h1.sub h2
      simpa using h3.deriv
    have hdg_sub : ∀ u ∈ closedBall (0 : ℂ) δ, ‖deriv g u - deriv g 0‖ ≤ C₂ * ‖u‖ := by
      intro u hu
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := deriv g) (s := closedBall (0 : ℂ) δ) (C := C₂)
        (fun v hv => hdg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hv)))
        hd2g_le (convex_closedBall 0 δ) (mem_closedBall_self (le_of_lt hδ_pos)) hu
      simpa using hmvt
    have hseg : ∀ u ∈ closedBall (0 : ℂ) ‖w‖, ‖deriv φ u‖ ≤ C₂ * ‖w‖ := by
      intro u hu
      have huδ : u ∈ closedBall (0 : ℂ) δ := by
        simp only [mem_closedBall_zero_iff] at hu hw ⊢
        exact le_trans hu hw
      rw [hφ_deriv u huδ]
      calc ‖deriv g u - deriv g 0‖ ≤ C₂ * ‖u‖ := hdg_sub u huδ
        _ ≤ C₂ * ‖w‖ := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hu) hC₂_nn
    have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := φ) (s := closedBall (0 : ℂ) ‖w‖) (C := C₂ * ‖w‖) (x := (0 : ℂ)) (y := w)
      (fun u hu => hφ_diff u (by
        simp only [mem_closedBall_zero_iff] at hu hw ⊢
        exact le_trans hu hw))
      hseg (convex_closedBall 0 ‖w‖)
      (mem_closedBall_self (norm_nonneg w))
      (mem_closedBall_zero_iff.mpr le_rfl)
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    rw [hφ0, sub_zero, sub_zero] at hmvt2
    calc ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ * ‖w‖ := hmvt2
      _ = C₂ * ‖w‖ ^ 2 := by ring
  exact ⟨δ, C₁, C₂, hδ_pos, hδ_lt, hC₁_nn, hC₂_nn, hdg_le, hg_le, hg_quad⟩

private lemma norm_sq_add_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (htri : a - b ≤ c) : a ^ 2 - 2 * a * b ≤ c ^ 2 := by
  by_cases hsign : 0 ≤ a - b
  · have hsq := pow_le_pow_left₀ hsign htri 2
    nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg c]

private lemma le_of_sq_lt_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a ≤ b := by
  nlinarith

private lemma exists_large_preimage {f g : ℂ → ℂ} {R δ C₁ C₂ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R⁻¹) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹)
    (hdg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁)
    (hg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖)
    (hg_quad : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2) :
    ∃ M₁ K_err : ℝ, 0 < M₁ ∧ 0 ≤ K_err ∧
      ∀ M ≥ M₁, ∀ w : ℂ,
        M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M < ‖w‖ ^ 2 →
        ∃ z : ℂ, M ≤ ‖z‖ ∧ f z = w := by
  set b₁ : ℂ := deriv g 0
  set C₃ : ℝ := 32 * ‖b₁‖ * C₁ + 16 * C₂
  set K_err : ℝ := 6 * C₃ + 1
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hK_pos : 0 < K_err := by linarith
  set M₁ : ℝ := max (max (4 * (R + 1)) (4 * δ⁻¹))
    (max (max (32 * C₁ + 4) (4 * ‖b₁‖ + 4)) (4 * K_err + 4))
  have hM₁_pos : 0 < M₁ := by
    have : (4 : ℝ) ≤ M₁ := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  refine ⟨M₁, K_err, hM₁_pos, le_of_lt hK_pos, fun M hM w hw_gt => ?_⟩
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ M₁ := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hMR : 4 * (R + 1) ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMδ : 4 * δ⁻¹ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMC₁ : 32 * C₁ + 4 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hMb₁ : 4 * ‖b₁‖ + 4 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hMK : 4 * K_err + 4 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_pos : 0 < M := by linarith
  have hre_bound : |(b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re| ≤ ‖b₁‖ := by
    calc |(b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re|
        ≤ ‖b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)‖ := Complex.abs_re_le_norm _
      _ = ‖b₁‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_lo : -‖b₁‖ ≤ (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re :=
    (abs_le.mp hre_bound).1
  have hnorm_w_ge : M / 2 ≤ ‖w‖ := by
    have hsq_ge : (M / 2) ^ 2 < ‖w‖ ^ 2 := by
      have h1 : 2 * ‖b₁‖ ≤ M / 2 := by linarith
      have h2 : M / 2 ≤ M ^ 2 / 4 := by nlinarith
      have hK_nn : 0 ≤ K_err / M := by positivity
      nlinarith
    nlinarith [norm_nonneg w]
  let T : ℂ → ℂ := fun z => w - g z⁻¹
  let s : Set ℂ := closedBall w 1
  have hz_large : ∀ z ∈ s, M / 4 ≤ ‖z‖ ∧ R < ‖z‖ ∧ z⁻¹ ∈ closedBall (0 : ℂ) δ := by
    intro z hz
    have hzw : ‖z - w‖ ≤ 1 := by simpa [s, mem_closedBall, dist_eq_norm] using hz
    have hz_ge : M / 4 ≤ ‖z‖ := by
      have htri : ‖w‖ - ‖z - w‖ ≤ ‖z‖ := by
        have := norm_sub_norm_le w z
        rw [norm_sub_rev] at this
        linarith
      linarith
    have hzR : R < ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    have hz_inv_δ : z⁻¹ ∈ closedBall (0 : ℂ) δ := by
      simp only [mem_closedBall_zero_iff, norm_inv]
      have h1 : δ⁻¹ ≤ ‖z‖ := by linarith
      rw [inv_le_comm₀ hz_pos hδ]
      exact h1
    exact ⟨hz_ge, hzR, hz_inv_δ⟩
  have hmaps : MapsTo T s s := by
    intro z hz
    obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    simp only [s, mem_closedBall, dist_eq_norm, T, sub_sub_cancel_left, norm_neg]
    calc ‖g z⁻¹‖ ≤ C₁ * ‖z⁻¹‖ := hg_le z⁻¹ hz_inv_δ
      _ = C₁ / ‖z‖ := by rw [norm_inv, div_eq_mul_inv]
      _ ≤ C₁ / (M / 4) := div_le_div_of_nonneg_left hC₁ (by linarith) hz_ge
      _ ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
  have hlip : LipschitzOnWith (1 / 2 : NNReal) T s := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_ (convex_closedBall w 1)
    · intro z hz
      obtain ⟨_, hzR, hz_inv_δ⟩ := hz_large z hz
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hR hzR))
      have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
        simp only [mem_closedBall_zero_iff] at hz_inv_δ
        simp only [mem_ball_zero_iff]
        exact lt_of_le_of_lt hz_inv_δ hδR
      exact (differentiableAt_const w).sub
        ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).comp z (differentiableAt_inv hz0))
    · intro z hz
      obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz
      have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
      have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
        simp only [mem_closedBall_zero_iff] at hz_inv_δ
        simp only [mem_ball_zero_iff]
        exact lt_of_le_of_lt hz_inv_δ hδR
      have hdg : HasDerivAt g (deriv g z⁻¹) z⁻¹ :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).hasDerivAt
      have hdT : HasDerivAt T (deriv g z⁻¹ * (z ^ 2)⁻¹) z := by
        have h1 : HasDerivAt T (0 - deriv g z⁻¹ * -(z ^ 2)⁻¹) z :=
          (hasDerivAt_const z w).sub (hdg.comp z (hasDerivAt_inv hz0))
        have hval : 0 - deriv g z⁻¹ * -(z ^ 2)⁻¹ = deriv g z⁻¹ * (z ^ 2)⁻¹ := by ring
        rwa [hval] at h1
      rw [← NNReal.coe_le_coe, coe_nnnorm, hdT.deriv]
      push_cast
      rw [norm_mul, norm_inv, norm_pow]
      calc ‖deriv g z⁻¹‖ * (‖z‖ ^ 2)⁻¹
          ≤ C₁ * (‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (hdg_le z⁻¹ hz_inv_δ) (by positivity)
        _ = C₁ / ‖z‖ ^ 2 := by rw [div_eq_mul_inv]
        _ ≤ C₁ / (M / 4) ^ 2 := div_le_div_of_nonneg_left hC₁ (by positivity)
            (pow_le_pow_left₀ (by linarith) hz_ge 2)
        _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T s s) :=
    ⟨by norm_num, fun x y => hlip x.2 y.2⟩
  obtain ⟨z, hz_mem, hz_fix, _, _⟩ := hcontr.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps (mem_closedBall_self zero_le_one) (edist_ne_top w (T w))
  obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz_mem
  have hfz : f z = w := by
    rw [hfg z hzR]
    have h1 : w - g z⁻¹ = z := hz_fix
    linear_combination -h1
  refine ⟨z, ?_, hfz⟩
  by_cases hw_huge : 2 * M < ‖w‖
  · have hzw : ‖z - w‖ ≤ 1 := by simpa [s, mem_closedBall, dist_eq_norm] using hz_mem
    have htri : ‖w‖ - ‖z - w‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    linarith
  · push Not at hw_huge
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    have hw_pos : 0 < ‖w‖ := by linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hw_pos)
    set e : ℂ := (b₁ * w⁻¹ - b₁ * z⁻¹) - (g z⁻¹ - b₁ * z⁻¹)
    have hz_decomp : z = (w - b₁ * w⁻¹) + e := by
      have h1 : w - g z⁻¹ = z := hz_fix
      linear_combination -h1
    have hgz_le : ‖g z⁻¹‖ ≤ C₁ / ‖z‖ := by
      calc ‖g z⁻¹‖ ≤ C₁ * ‖z⁻¹‖ := hg_le z⁻¹ hz_inv_δ
        _ = C₁ / ‖z‖ := by rw [norm_inv, div_eq_mul_inv]
    have hdiff_inv : ‖b₁ * w⁻¹ - b₁ * z⁻¹‖ ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 := by
      have hzw_eq : z - w = -g z⁻¹ := by
        have h1 : w - g z⁻¹ = z := hz_fix
        linear_combination -h1
      have hid : b₁ * w⁻¹ - b₁ * z⁻¹ = b₁ * (z - w) * w⁻¹ * z⁻¹ := by
        field_simp [hw0, hz0]
      rw [hid, hzw_eq, norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv]
      have h1 : ‖b₁‖ * ‖g z⁻¹‖ * ‖w‖⁻¹ * ‖z‖⁻¹ ≤ ‖b₁‖ * (C₁ / ‖z‖) * ‖w‖⁻¹ * ‖z‖⁻¹ := by
        have hnn : 0 ≤ ‖b₁‖ := norm_nonneg _
        have hinv_nn : 0 ≤ ‖w‖⁻¹ * ‖z‖⁻¹ := by positivity
        have := mul_le_mul_of_nonneg_left hgz_le hnn
        have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hw_pos))
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hz_pos))
      have h2 : ‖b₁‖ * (C₁ / ‖z‖) * ‖w‖⁻¹ * ‖z‖⁻¹ = ‖b₁‖ * C₁ / (‖w‖ * ‖z‖ ^ 2) := by
        field_simp [ne_of_gt hw_pos, ne_of_gt hz_pos]
      have hden : (M / 2) * (M / 4) ^ 2 ≤ ‖w‖ * ‖z‖ ^ 2 :=
        mul_le_mul hnorm_w_ge (pow_le_pow_left₀ (by linarith) hz_ge 2) (by positivity) (by linarith)
      have h3 : ‖b₁‖ * C₁ / (‖w‖ * ‖z‖ ^ 2) ≤ ‖b₁‖ * C₁ / ((M / 2) * (M / 4) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h4 : ‖b₁‖ * C₁ / ((M / 2) * (M / 4) ^ 2) = 32 * ‖b₁‖ * C₁ / M ^ 3 := by
        field_simp [ne_of_gt hM_pos]
        ring
      have h5 : 32 * ‖b₁‖ * C₁ / M ^ 3 ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith
      linarith
    have hquad_le : ‖g z⁻¹ - b₁ * z⁻¹‖ ≤ 16 * C₂ / M ^ 2 := by
      calc ‖g z⁻¹ - b₁ * z⁻¹‖ ≤ C₂ * ‖z⁻¹‖ ^ 2 := hg_quad z⁻¹ hz_inv_δ
        _ = C₂ / ‖z‖ ^ 2 := by rw [norm_inv, inv_pow, div_eq_mul_inv]
        _ ≤ C₂ / (M / 4) ^ 2 := div_le_div_of_nonneg_left hC₂ (by positivity)
            (pow_le_pow_left₀ (by linarith) hz_ge 2)
        _ = 16 * C₂ / M ^ 2 := by field_simp [ne_of_gt hM_pos]; ring
    have he_le : ‖e‖ ≤ C₃ / M ^ 2 := by
      calc ‖e‖ ≤ ‖b₁ * w⁻¹ - b₁ * z⁻¹‖ + ‖g z⁻¹ - b₁ * z⁻¹‖ := norm_sub_le _ _
        _ ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 + 16 * C₂ / M ^ 2 := add_le_add hdiff_inv hquad_le
        _ = C₃ / M ^ 2 := by simp only [C₃]; ring
    have hu_norm : ‖w - b₁ * w⁻¹‖ ≤ 3 * M := by
      calc ‖w - b₁ * w⁻¹‖ ≤ ‖w‖ + ‖b₁ * w⁻¹‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖b₁‖ / ‖w‖ := by rw [norm_mul, norm_inv, div_eq_mul_inv]
        _ ≤ 2 * M + ‖b₁‖ / (M / 2) :=
            add_le_add hw_huge (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hnorm_w_ge)
        _ ≤ 3 * M := by
          have : ‖b₁‖ / (M / 2) ≤ M := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
    have hcross : (starRingEnd ℂ w * (b₁ * w⁻¹)).re =
        (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re := by
      congr 1
      have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      have hconj : starRingEnd ℂ w = (‖w‖ : ℂ) * Complex.exp (-(w.arg : ℂ) * Complex.I) := by
        conv_lhs => rw [hw_polar]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        ring_nf
      have hwinv_polar : w⁻¹ = (‖w‖ : ℂ)⁻¹ * Complex.exp (-(w.arg : ℂ) * Complex.I) := by
        conv_lhs => rw [hw_polar]
        rw [mul_inv, ← Complex.exp_neg, neg_mul]
      rw [hconj, hwinv_polar]
      have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
      calc (‖w‖ : ℂ) * Complex.exp (-(w.arg : ℂ) * Complex.I) *
            (b₁ * ((‖w‖ : ℂ)⁻¹ * Complex.exp (-(w.arg : ℂ) * Complex.I)))
          = b₁ * ((‖w‖ : ℂ) * (‖w‖ : ℂ)⁻¹) *
            (Complex.exp (-(w.arg : ℂ) * Complex.I) * Complex.exp (-(w.arg : ℂ) * Complex.I)) := by
            ring
        _ = b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I) := by
            rw [mul_inv_cancel₀ hnorm_ne, mul_one, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    have hu_sq : ‖w‖ ^ 2 - 2 * (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re ≤
        ‖w - b₁ * w⁻¹‖ ^ 2 := by
      have hexp : ‖w - b₁ * w⁻¹‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * (starRingEnd ℂ w * (b₁ * w⁻¹)).re + ‖b₁ * w⁻¹‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hexp, hcross]
      linarith [sq_nonneg ‖b₁ * w⁻¹‖]
    have hz_sq : ‖w - b₁ * w⁻¹‖ ^ 2 - 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖ ≤ ‖z‖ ^ 2 := by
      rw [hz_decomp]
      have htri : ‖w - b₁ * w⁻¹‖ - ‖e‖ ≤ ‖(w - b₁ * w⁻¹) + e‖ := by
        have := norm_sub_norm_le (w - b₁ * w⁻¹) (-e)
        simpa [sub_neg_eq_add] using this
      exact norm_sq_add_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) htri
    have herr : 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖ ≤ 6 * C₃ / M := by
      calc 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖
          ≤ 2 * (3 * M) * (C₃ / M ^ 2) := by
            apply mul_le_mul (by linarith only [hu_norm]) he_le (norm_nonneg e) (by linarith only [hM_pos])
        _ = 6 * C₃ / M := by field_simp [ne_of_gt hM_pos]; ring
    have hz_sq_gt : M ^ 2 < ‖z‖ ^ 2 := by
      have hK_lt : 6 * C₃ < K_err := by
        dsimp only [K_err]
        linarith
      have h1 : 6 * C₃ / M < K_err / M := div_lt_div_of_pos_right hK_lt hM_pos
      linarith only [hw_gt, hu_sq, hz_sq, herr, h1]
    exact le_of_sq_lt_sq_nonneg (le_of_lt hM_pos) (norm_nonneg z) hz_sq_gt

private lemma volume_star_domain_eq (b₁ : ℂ) {M K_err : ℝ}
    (hpos : ∀ θ : ℝ, 0 < M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M) :
    volume {w : ℂ | ‖w‖ ^ 2 ≤
        M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M} =
      ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) := by
  let q : ℝ → ℝ := fun θ =>
    M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M
  let Ω : Set ℂ := {w : ℂ | ‖w‖ ^ 2 ≤ q w.arg}
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  have hΩ_vol : volume Ω = ∫⁻ z : ℂ, Ω.indicator 1 z := by
    rw [lintegral_indicator_one]
    have hΩ_meas : MeasurableSet Ω :=
      measurableSet_le (continuous_norm.pow 2).measurable (hq_cont.measurable.comp Complex.measurable_arg)
    exact hΩ_meas
  rw [hΩ_vol, lintegral_complex_polar]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ q p.2}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_fst.pow 2) (hq_cont.comp continuous_snd)).measurableSet
  have hcongr :
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * Ω.indicator 1 ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * S.indicator 1 p := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    have hiff : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Ω ↔ p ∈ S := by
      simp only [Ω, S, mem_ofPred_eq, norm_ofReal_mul_exp_I hp.1 p.2, arg_ofReal_mul_exp_I hp.1 hp.2]
    by_cases h : p ∈ S
    · simp only [indicator_of_mem (hiff.mpr h), indicator_of_mem h, Pi.one_apply]
    · simp only [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
  rw [hcongr]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * S.indicator 1 p) :=
    (ENNReal.continuous_ofReal.comp continuous_fst).measurable.mul (measurable_const.indicator hS_meas)
  rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod_symm _ hmeas.aemeasurable]
  have hinner : ∀ θ : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
        ENNReal.ofReal (q θ / 2) := by
    intro θ
    have hqθ : 0 < q θ := hpos θ
    have hsq_pos : 0 < Real.sqrt (q θ) := Real.sqrt_pos.mpr hqθ
    have hcut :
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
        ∫⁻ ρ in Ioc (0 : ℝ) (Real.sqrt (q θ)), ENNReal.ofReal ρ := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun ρ => ?_
      by_cases hρ : ρ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hρ]
        have hρ0 : 0 < ρ := hρ
        have hle_iff : ρ ^ 2 ≤ q θ ↔ ρ ≤ Real.sqrt (q θ) := by
          constructor
          · intro h
            rw [← Real.sqrt_sq (le_of_lt hρ0)]
            exact Real.sqrt_le_sqrt h
          · intro h
            calc ρ ^ 2 ≤ Real.sqrt (q θ) ^ 2 := pow_le_pow_left₀ (le_of_lt hρ0) h 2
              _ = q θ := Real.sq_sqrt (le_of_lt hqθ)
        by_cases h2 : ρ ≤ Real.sqrt (q θ)
        · have hSmem : (ρ, θ) ∈ S := hle_iff.mpr h2
          have hIoc : ρ ∈ Ioc (0 : ℝ) (Real.sqrt (q θ)) := ⟨hρ0, h2⟩
          simp only [indicator_of_mem hSmem, indicator_of_mem hIoc, Pi.one_apply, mul_one]
        · have hSnot : (ρ, θ) ∉ S := fun hm => h2 (hle_iff.mp hm)
          have hnot : ρ ∉ Ioc 0 (Real.sqrt (q θ)) := fun hm => h2 hm.2
          simp only [indicator_of_notMem hSnot, mul_zero, indicator_of_notMem hnot]
      · have hnot : ρ ∉ Ioc 0 (Real.sqrt (q θ)) := fun hm => hρ hm.1
        rw [indicator_of_notMem hρ, indicator_of_notMem hnot]
    rw [hcut]
    have hint_r : IntegrableOn (fun ρ : ℝ => ρ) (Ioc 0 (Real.sqrt (q θ))) :=
      (continuous_id.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ; exact le_of_lt hρ.1)]
    congr 1
    rw [← intervalIntegral.integral_of_le (le_of_lt hsq_pos)]
    have hd : ∀ ρ ∈ uIcc (0 : ℝ) (Real.sqrt (q θ)), HasDerivAt (fun t : ℝ => t ^ 2 / 2) ρ ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (((2 : ℕ) : ℝ) * ρ ^ (2 - 1) / 2) ρ :=
        (hasDerivAt_pow 2 ρ).div_const 2
      have hval : ((2 : ℕ) : ℝ) * ρ ^ (2 - 1) / 2 = ρ := by norm_num
      rwa [hval] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    rw [Real.sq_sqrt (le_of_lt hqθ)]
    ring
  have houter :
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (q θ / 2) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => hinner θ)
  rw [houter]
  have hint_q : IntegrableOn (fun θ => q θ / 2) (Ioo (-Real.pi) Real.pi) :=
    ((hq_cont.div_const 2).continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_q
    (Filter.Eventually.of_forall fun θ => show (0 : ℝ) ≤ q θ / 2 by linarith [hpos θ])]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have htrig : ∫ θ in (-Real.pi)..Real.pi,
      (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re = 0 := by
    have hre : ∀ θ : ℝ, (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re =
        b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ) := by
      intro θ
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        neg_mul, Real.cos_neg, Real.sin_neg]
      ring
    simp_rw [hre]
    let F : ℝ → ℝ := fun θ => b₁.re / 2 * Real.sin (2 * θ) - b₁.im / 2 * Real.cos (2 * θ)
    have hdF : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => b₁.re / 2 * Real.sin (2 * t))
          (b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1))) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul (b₁.re / 2)
      have h2 : HasDerivAt (fun t : ℝ => b₁.im / 2 * Real.cos (2 * t))
          (b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1))) θ :=
        ((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul (b₁.im / 2)
      have h3 : HasDerivAt F
          (b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1)) - b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1))) θ :=
        h1.sub h2
      have hval : b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1)) -
          b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1)) =
          b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ) := by ring
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((show Continuous (fun x : ℝ => b₁.re * Real.cos (2 * x) + b₁.im * Real.sin (2 * x)) by
        fun_prop).intervalIntegrable _ _)]
    simp [F, mul_neg, Real.sin_neg, Real.cos_neg, Real.sin_two_pi, Real.cos_two_pi]
  have hsplit : (fun θ : ℝ => q θ / 2) =
      fun θ => (M ^ 2 + K_err / M) / 2 + (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re := by
    funext θ
    dsimp only [q]
    ring
  rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const
    (by
      have hcont_t : Continuous (fun θ : ℝ => (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re) := by
        fun_prop
      exact hcont_t.intervalIntegrable _ _),
    htrig, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem gronwall_area : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 := by
  intro f R hR hf_diff hf_inj hf_asymp
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹) :=
    g_differentiableOn hR hf_diff hf_asymp
  have hg0 : g 0 = 0 := if_pos rfl
  have hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hR hz))
    have hinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    simp only [g, if_neg hinv0, inv_inv]
    ring
  obtain ⟨δ, C₁, C₂, hδ, hδR, hC₁, hC₂, hdg_le, hg_le, hg_quad⟩ :=
    g_local_bounds hR hg_diff hg0
  obtain ⟨M₁, K_err, hM₁_pos, hK_nn, hpre⟩ :=
    exists_large_preimage hR hδ hδR hC₁ hC₂ hg_diff hfg hdg_le hg_le hg_quad
  set K : Set ℂ := (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ
  have hbound_r : ∀ r : ℝ, R < r → volume K ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r hRr
    set M₂ : ℝ := max M₁ (max (r + 1) (2 * ‖deriv g 0‖ + 2))
    have hbound_M : ∀ M : ℝ, M₂ ≤ M →
        volume K ≤ ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M) := by
      intro M hM
      have hMM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
      have hrM : r < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM))
      have hMb : 2 * ‖deriv g 0‖ + 2 ≤ M :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
      have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos hMM₁
      let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
      let U : Set ℂ := (f '' {z : ℂ | M ≤ ‖z‖})ᶜ
      let Ω : Set ℂ := {w : ℂ | ‖w‖ ^ 2 ≤
          M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M}
      have hA_sub : A ⊆ (closedBall (0 : ℂ) R)ᶜ := fun z hz => by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith [hz.1]
      have hM_sub : {z : ℂ | M ≤ ‖z‖} ⊆ (closedBall (0 : ℂ) R)ᶜ := fun z hz => by
        have hz' : M ≤ ‖z‖ := hz
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith
      have hK_sub_U : K ⊆ U := by
        intro w hw hmem
        exact hw (image_mono hM_sub hmem)
      have hfA_sub_U : f '' A ⊆ U := by
        rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hfeq⟩
        have hzeq : z₁ = z₂ := hf_inj (hA_sub hz₁) (hM_sub hz₂) hfeq.symm
        subst hzeq
        have h1 : ‖z₁‖ < M := hz₁.2
        have h2 : M ≤ ‖z₁‖ := hz₂
        linarith
      have hdisj : Disjoint K (f '' A) := by
        rw [Set.disjoint_left]
        intro w hwK hwA
        exact hwK (image_mono hA_sub hwA)
      have hU_sub_Ω : U ⊆ Ω := by
        intro w hwU
        by_contra hnot
        simp only [Ω, mem_ofPred_eq, not_le] at hnot
        obtain ⟨z, hzM, hfz⟩ := hpre M hMM₁ w hnot
        exact hwU ⟨z, hzM, hfz⟩
      have hq_pos : ∀ θ : ℝ,
          0 < M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M := by
        intro θ
        have hre_b : |(deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re| ≤ ‖deriv g 0‖ := by
          calc |(deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re|
              ≤ ‖deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)‖ := Complex.abs_re_le_norm _
            _ = ‖deriv g 0‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_lo := (abs_le.mp hre_b).1
        have hK_div : 0 ≤ K_err / M := div_nonneg hK_nn (le_of_lt hM_pos)
        nlinarith
      have h1 : volume K + ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) ≤ volume (K ∪ f '' A) := by
        rw [measure_union hdisj (annulus_measurable_image hRr hf_diff)]
        exact add_le_add le_rfl (volume_image_annulus_ge hR hRr hrM hf_diff hf_inj hg_diff hfg)
      have h2 : volume (K ∪ f '' A) ≤ ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) := by
        calc volume (K ∪ f '' A) ≤ volume U := measure_mono (union_subset hK_sub_U hfA_sub_U)
          _ ≤ volume Ω := measure_mono hU_sub_Ω
          _ = ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) :=
              volume_star_domain_eq (deriv g 0) hq_pos
      have h3 : ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) =
          ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M) +
            ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) := by
        have hdiff_nn : 0 ≤ Real.pi * (M ^ 2 - r ^ 2) :=
          mul_nonneg (le_of_lt Real.pi_pos) (by nlinarith [lt_trans hR hRr, hrM])
        rw [← ENNReal.ofReal_add (by positivity) hdiff_nn]
        congr 1; ring
      have htot := le_trans h1 h2
      rw [h3] at htot
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
    have htend : Tendsto (fun M : ℝ => ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M))
        atTop (𝓝 (ENNReal.ofReal (Real.pi * r ^ 2))) := by
      have hdiv : Tendsto (fun M : ℝ => Real.pi * K_err / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Tendsto (fun M : ℝ => Real.pi * r ^ 2 + Real.pi * K_err / M) atTop
          (𝓝 (Real.pi * r ^ 2 + 0)) := tendsto_const_nhds.add hdiv
      rw [add_zero] at hadd
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨M₂, hbound_M⟩)
  have htend_r : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.pi * (R + 1 / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 (ENNReal.ofReal (Real.pi * R ^ 2))) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.pi * (R + 1 / ((n : ℝ) + 1)) ^ 2) atTop
        (𝓝 (Real.pi * (R + 0) ^ 2)) :=
      ((tendsto_const_nhds.add h1).pow 2).const_mul Real.pi
    rw [add_zero] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  refine ge_of_tendsto htend_r (Filter.Eventually.of_forall fun n => ?_)
  exact hbound_r (R + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

end Proof_H2

end OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1

theorem arxiv2409ExteriorAreaProof : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 :=
  OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.Proof_H2.gronwall_area



namespace OMA.P_arxiv_2409_19103_H3

open Set Function Metric Bornology Filter MeasureTheory
open scoped Topology

lemma zero_of_bound {a B T : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, T ≤ t → a * t ≤ B) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  set t := max T ((|B| + 1) / a)
  have h1 := h t (le_max_left _ _)
  have h2 : (|B| + 1) / a ≤ t := le_max_right _ _
  have h3 : |B| + 1 ≤ a * t := by
    rw [div_le_iff₀ hpos] at h2
    linarith
  linarith [le_abs_self B]

lemma rigid (D : Set ℂ) (f : ℂ → ℂ) (R : ℝ) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hf : DifferentiableOn ℂ f D) (hball : (closedBall 0 R)ᶜ ⊆ D)
    (hO : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹))
    (z0 : ℂ) (ε : ℝ) (hε : 0 < ε) (hsub : ball z0 ε ⊆ D)
    (hnorm : ∀ z ∈ ball z0 ε, ‖deriv f z‖ = 1) : ∀ z ∈ D, f z = z := by
  have hz0 : z0 ∈ D := hsub (mem_ball_self hε)
  have hd : DifferentiableOn ℂ (deriv f) D := hf.deriv hD
  set κ := deriv f z0 with hκ
  -- derivative constant on the small ball
  have hconst : EqOn (deriv f) (const ℂ κ) (ball z0 ε) := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z0 ε).isPreconnected
      isOpen_ball (hd.mono hsub) (mem_ball_self hε)
    intro z hz
    simp only [mem_setOf_eq, comp_apply]
    rw [hnorm z hz, hnorm z0 (mem_ball_self hε)]
  -- derivative constant on D
  have hconstD : EqOn (deriv f) (fun _ => κ) D := by
    have ha : AnalyticOnNhd ℂ (deriv f) D := hd.analyticOnNhd hD
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => κ) D := fun z _ => analyticAt_const
    refine ha.eqOn_of_preconnected_of_eventuallyEq hb hDc hz0 ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with z hz
    exact hconst hz
  -- f z = κ z + d on D
  have hg : DifferentiableOn ℂ (fun z => f z - κ * z) D :=
    hf.sub ((differentiableOn_id.const_mul κ))
  have hg' : EqOn (deriv (fun z => f z - κ * z)) 0 D := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      ((hf z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun z => f z - κ * z) (deriv f z - κ * 1) z :=
      h1.sub ((hasDerivAt_id z).const_mul κ)
    rw [h2.deriv, hconstD hz]
    simp
  set d := f z0 - κ * z0 with hd'
  have hlin : ∀ z ∈ D, f z = κ * z + d := by
    intro z hz
    have := hD.is_const_of_deriv_eq_zero hDc hg hg' hz hz0
    rw [hd']
    linear_combination this
  -- use the asymptotics
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨M, -, hM⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hC
  set T : ℝ := max (max M R) 1 + 1 with hT
  have key : ∀ t : ℝ, T ≤ t → ‖(κ - 1) * t + d‖ * t ≤ |C| := by
    intro t ht
    have hMt : M < t := by
      have := le_max_left M R
      have := le_max_left (max M R) 1
      linarith
    have hRt : R < t := by
      have := le_max_right M R
      have := le_max_left (max M R) 1
      linarith
    have ht1 : 1 < t := by
      have := le_max_right (max M R) 1
      linarith
    have hnt : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hz : (t : ℂ) ∈ (closedBall (0 : ℂ) M)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hnt, not_le]
      exact hMt
    have hzD : (t : ℂ) ∈ D := hball (by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hnt, not_le]
      exact hRt)
    have hb := hM hz
    rw [hlin _ hzD, norm_inv, hnt] at hb
    have e : κ * (t : ℂ) + d - t = (κ - 1) * t + d := by ring
    rw [e] at hb
    have htpos : 0 < t := by linarith
    have : ‖(κ - 1) * t + d‖ * t ≤ C := by
      calc ‖(κ - 1) * t + d‖ * t ≤ C * t⁻¹ * t := by
              exact mul_le_mul_of_nonneg_right hb htpos.le
        _ = C := by field_simp
    exact this.trans (le_abs_self C)
  have hκ1 : κ = 1 := by
    have h0 : ‖κ - 1‖ = 0 := by
      refine zero_of_bound (norm_nonneg _) (B := 2 * |C|) (T := T) fun t ht => ?_
      have hT1 : 1 ≤ T := by
        have := le_max_right (max M R) 1
        linarith
      have ht1 : 1 ≤ t := hT1.trans ht
      have k1 := key t ht
      have k2 := key (2 * t) (by linarith)
      have l1 : ‖(κ - 1) * t + d‖ ≤ |C| :=
        le_trans (le_mul_of_one_le_right (norm_nonneg _) ht1) k1
      have l2 : ‖(κ - 1) * ((2 * t : ℝ) : ℂ) + d‖ ≤ |C| :=
        le_trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith)) k2
      have e : (κ - 1) * (t : ℂ) = ((κ - 1) * ((2 * t : ℝ) : ℂ) + d) - ((κ - 1) * t + d) := by
        push_cast
        ring
      have hnt : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc ‖κ - 1‖ * t = ‖((κ - 1) * ((2 * t : ℝ) : ℂ) + d) - ((κ - 1) * t + d)‖ := by
            rw [← e, norm_mul, hnt]
        _ ≤ ‖(κ - 1) * ((2 * t : ℝ) : ℂ) + d‖ + ‖(κ - 1) * t + d‖ := norm_sub_le _ _
        _ ≤ 2 * |C| := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hd0 : d = 0 := by
    have h0 : ‖d‖ = 0 := by
      refine zero_of_bound (norm_nonneg _) (B := |C|) (T := T) fun t ht => ?_
      have := key t ht
      rw [hκ1, sub_self, zero_mul, zero_add] at this
      exact this
    exact norm_eq_zero.mp h0
  intro z hz
  rw [hlin z hz, hκ1, hd0]
  ring

lemma ball_vol (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma toReal_ineq {I : Type} {x : ENNReal} {g : I → ℝ} {c : ℝ} (hg : ∀ j, 0 ≤ g j) (hc : 0 ≤ c)
    (h : x + ∑' j, ENNReal.ofReal (g j) ≤ ENNReal.ofReal c) :
    x.toReal + ∑' j, g j ≤ c ∧ Summable g ∧ x ≠ ⊤ := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h)
  have hsum : ∑' j, ENNReal.ofReal (g j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self h)
  have hs := ENNReal.summable_toReal hsum
  simp only [ENNReal.toReal_ofReal (hg _)] at hs
  refine ⟨?_, hs, hx⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_add hx hsum, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hc] at this
  simpa only [ENNReal.toReal_ofReal (hg _)] using this

theorem h3main (I : Type) [Countable I] (a b : I → ℂ) (r s : I → ℝ) (R : ℝ) (D : Set ℂ)
    (f : ℂ → ℂ) (hR : 0 < R) (hO : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹))
    (hvol : volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi * R ^ 2))
    (h : IsOpen D ∧ IsPreconnected D ∧ DifferentiableOn ℂ f D ∧ InjOn f D ∧
      (closedBall 0 R)ᶜ ⊆ D ∧ (D ∩ ball 0 R).Nonempty ∧
      (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ s j) ∧
      Pairwise (Disjoint on fun j => ball (a j) (r j)) ∧ (∀ j, Disjoint D (ball (a j) (r j))) ∧
      (∀ j, ball (a j) (r j) ⊆ ball 0 R) ∧ Pairwise (Disjoint on fun j => ball (b j) (s j)) ∧
      (∀ j, Disjoint (f '' D) (ball (b j) (s j))) ∧
      ∀ S : Finset I, 2 * (Real.pi * R ^ 2) ≤ 2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
        2 * Real.pi * (∑ j ∈ S, r j * s j) + 16 * (∑' j : {j // j ∉ S}, r j * s j)) :
    ∀ z ∈ D, f z = z := by
  obtain ⟨hD, hDc, hf, hinj, hball, hne, hr, hs, hda, hDa, hab, hdb, hfb, hS⟩ := h
  set U := D ∩ ball (0 : ℂ) R with hUdef
  have hUo : IsOpen U := hD.inter isOpen_ball
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUD : U ⊆ D := inter_subset_left
  have hder : ∀ z ∈ U, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) U z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      ((hf z (hUD hz)).differentiableAt (hD.mem_nhds (hUD hz))).hasDerivAt
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ z, ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars
      ℝ).det = ‖deriv f z‖ ^ 2 := fun z => by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have harea : ∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2) = volume (f '' U) := by
    have := lintegral_abs_det_fderiv_eq_addHaar_image volume hUm hder (hinj.mono hUD)
    simpa [hdet] using this
  have hBa_m : MeasurableSet (⋃ j, ball (a j) (r j)) :=
    MeasurableSet.iUnion fun j => measurableSet_ball
  have hBb_m : MeasurableSet (⋃ j, ball (b j) (s j)) :=
    MeasurableSet.iUnion fun j => measurableSet_ball
  have hE1 : volume U + ∑' j, volume (ball (a j) (r j)) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hdisj : Disjoint U (⋃ j, ball (a j) (r j)) := by
      rw [disjoint_iUnion_right]
      intro j
      exact (hDa j).mono_left hUD
    rw [← measure_iUnion hda (fun j => measurableSet_ball), ← measure_union hdisj hBa_m]
    calc volume (U ∪ ⋃ j, ball (a j) (r j)) ≤ volume (ball (0 : ℂ) R) :=
          measure_mono (union_subset inter_subset_right (iUnion_subset hab))
      _ = _ := ball_vol 0 R hR.le
  have hW : f '' U ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    rintro y ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have : w = z := hinj (hball hw) (hUD hz) hwz
    subst this
    exact hw (ball_subset_closedBall hz.2)
  have hWb : ∀ j, ball (b j) (s j) ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    rintro j y hy ⟨w, hw, rfl⟩
    exact Set.disjoint_left.mp (hfb j) ⟨w, hball hw, rfl⟩ hy
  have hE2 : volume (f '' U) + ∑' j, volume (ball (b j) (s j)) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hdisj : Disjoint (f '' U) (⋃ j, ball (b j) (s j)) := by
      rw [disjoint_iUnion_right]
      intro j
      exact (hfb j).mono_left (Set.image_mono hUD)
    rw [← measure_iUnion hdb (fun j => measurableSet_ball), ← measure_union hdisj hBb_m]
    exact (measure_mono (union_subset hW (iUnion_subset hWb))).trans hvol
  simp only [fun j => ball_vol (a j) (r j) (hr j), fun j => ball_vol (b j) (s j) (hs j)] at hE1 hE2
  obtain ⟨hA1, hsr, hUfin⟩ := toReal_ineq (fun j => by positivity) (by positivity) hE1
  obtain ⟨hA2, hss, hfUfin⟩ := toReal_ineq (fun j => by positivity) (by positivity) hE2
  set A := (volume U).toReal with hA
  set A' := (volume (f '' U)).toReal with hA'
  -- integrability
  have hdc : ContinuousOn (deriv f) U := ((hf.deriv hD).mono hUD).continuousOn
  have hgm : AEStronglyMeasurable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict U) :=
    ((continuous_norm.comp_continuousOn hdc).pow 2).aestronglyMeasurable hUm
  have hnm : AEStronglyMeasurable (fun z => ‖deriv f z‖) (volume.restrict U) :=
    (continuous_norm.comp_continuousOn hdc).aestronglyMeasurable hUm
  have hg0 : 0 ≤ᵐ[volume.restrict U] fun z => ‖deriv f z‖ ^ 2 :=
    Eventually.of_forall fun z => by positivity
  have hgint : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) U := by
    refine ⟨hgm, (hasFiniteIntegral_iff_ofReal hg0).2 ?_⟩
    rw [harea]
    exact lt_top_iff_ne_top.mpr hfUfin
  have hgA' : ∫ z in U, ‖deriv f z‖ ^ 2 = A' := by
    rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm, harea]
  have h1int : IntegrableOn (fun _ : ℂ => (1 : ℝ)) U :=
    integrableOn_const hUfin
  have hnint : IntegrableOn (fun z => ‖deriv f z‖) U := by
    refine Integrable.mono' ((h1int.add hgint).div_const 2) hnm ?_
    filter_upwards with z
    rw [norm_norm]
    show ‖deriv f z‖ ≤ (1 + ‖deriv f z‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖deriv f z‖ - 1)]
  have hJint : IntegrableOn (fun z => (1 - ‖deriv f z‖) ^ 2) U := by
    have e : (fun z => (1 - ‖deriv f z‖) ^ 2) =
        fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2 - 2 * ‖deriv f z‖ := by
      funext z
      ring
    rw [e]
    exact (h1int.add hgint).sub (hnint.const_mul 2)
  set J := ∫ z in U, (1 - ‖deriv f z‖) ^ 2 with hJ
  have hJeq : J = A + A' - 2 * ∫ z in U, ‖deriv f z‖ := by
    have e : (fun z => (1 - ‖deriv f z‖) ^ 2) =
        fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2 - 2 * ‖deriv f z‖ := by
      funext z
      ring
    have i1 : IntegrableOn (fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2) U := h1int.add hgint
    have i2 : IntegrableOn (fun z => 2 * ‖deriv f z‖) U := hnint.const_mul 2
    rw [hJ, e, integral_sub i1 i2, integral_add h1int hgint,
      integral_const_mul, hgA', setIntegral_const]
    simp [Measure.real, hA]
  -- summability
  have hr2 : Summable fun j => r j ^ 2 := by
    have := hsr.mul_left (1 / Real.pi)
    refine this.congr fun j => ?_
    field_simp
  have hs2 : Summable fun j => s j ^ 2 := by
    have := hss.mul_left (1 / Real.pi)
    refine this.congr fun j => ?_
    field_simp
  have hrs : Summable fun j => r j * s j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hr j) (hs j))
      (fun j => by nlinarith [sq_nonneg (r j - s j)]) ((hr2.add hs2).div_const 2)
  have hJS : ∀ S : Finset I, J ≤ 16 * ∑' j : {j // j ∉ S}, r j * s j := by
    intro S
    have h1 := hS S
    have hsum : 2 * Real.pi * (∑ j ∈ S, r j * s j) ≤
        Real.pi * ∑' j, r j ^ 2 + Real.pi * ∑' j, s j ^ 2 := by
      have e1 : ∑ j ∈ S, r j * s j ≤ (∑ j ∈ S, r j ^ 2 + ∑ j ∈ S, s j ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (r j - s j)]
      have e2 : ∑ j ∈ S, r j ^ 2 ≤ ∑' j, r j ^ 2 :=
        hr2.sum_le_tsum S (fun j _ => sq_nonneg _)
      have e3 : ∑ j ∈ S, s j ^ 2 ≤ ∑' j, s j ^ 2 :=
        hs2.sum_le_tsum S (fun j _ => sq_nonneg _)
      have hpi := Real.pi_pos
      nlinarith
    have t1 : ∑' j, Real.pi * r j ^ 2 = Real.pi * ∑' j, r j ^ 2 := tsum_mul_left
    have t2 : ∑' j, Real.pi * s j ^ 2 = Real.pi * ∑' j, s j ^ 2 := tsum_mul_left
    rw [t1] at hA1
    rw [t2] at hA2
    linarith
  have hJle : J ≤ 0 := by
    have ht := (tendsto_tsum_compl_atTop_zero (fun j => r j * s j)).const_mul 16
    rw [mul_zero] at ht
    exact ge_of_tendsto' ht hJS
  have hJ0 : J = 0 := le_antisymm hJle (setIntegral_nonneg hUm fun z _ => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => sq_nonneg (1 - ‖deriv f z‖)) hJint).1 hJ0
  have heq := Measure.eqOn_open_of_ae_eq hae hUo
    (((continuous_const.continuousOn).sub (continuous_norm.comp_continuousOn hdc)).pow 2)
    continuousOn_const
  have hn1 : ∀ z ∈ U, ‖deriv f z‖ = 1 := by
    intro z hz
    have := heq hz
    simp only [Pi.zero_apply] at this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo z0 hz0
  exact rigid D f R hD hDc hf hball hO z0 ε hε (hεU.trans hUD) fun z hz => hn1 z (hεU hz)

end OMA.P_arxiv_2409_19103_H3

theorem arxiv2409RigidityProof : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H3 := by
  intro I _ a b r s R D f hR hO hvol h
  exact OMA.P_arxiv_2409_19103_H3.h3main I a b r s R D f hR hO hvol h


theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1.H1 :=
  OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.main
    arxiv2409CircleDomainAreaProof arxiv2409ExteriorAreaProof arxiv2409RigidityProof
