import OMAStatements.S_mo_143925
import Mathlib

open scoped Topology

private lemma isSymplecticAt_congr {n : ℕ}
    {f g : OMA.S_mo_143925.Model n → OMA.S_mo_143925.Model n}
    {x : OMA.S_mo_143925.Model n} (hfg : f =ᶠ[𝓝 x] g)
    (hf : OMA.S_mo_143925.IsSymplecticAt f x) :
    OMA.S_mo_143925.IsSymplecticAt g x := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, ?_⟩
  intro u v
  rw [← hfg.fderiv_eq]
  exact hf.2 u v

private lemma isSymplecticAt_comp {n : ℕ}
    {g f : OMA.S_mo_143925.Model n → OMA.S_mo_143925.Model n}
    {x : OMA.S_mo_143925.Model n}
    (hg : OMA.S_mo_143925.IsSymplecticAt g (f x))
    (hf : OMA.S_mo_143925.IsSymplecticAt f x) :
    OMA.S_mo_143925.IsSymplecticAt (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  intro u v
  have hdf : DifferentiableAt ℝ f x := hf.1.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g (f x) := hg.1.differentiableAt (by simp)
  rw [fderiv_comp x hdg hdf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hg.2, hf.2]

private lemma isSymplecticAt_add_const {n : ℕ} (c x : OMA.S_mo_143925.Model n) :
    OMA.S_mo_143925.IsSymplecticAt (fun y => y + c) x := by
  refine ⟨contDiffAt_id.add contDiffAt_const, ?_⟩
  intro u v
  have hd : HasFDerivAt (fun y : OMA.S_mo_143925.Model n => y + c)
      (ContinuousLinearMap.id ℝ (OMA.S_mo_143925.Model n)) x :=
    (hasFDerivAt_id x).add_const c
  rw [hd.fderiv]
  rfl

private lemma isSymplecticEmbedding_iterate {M : Type*} [TopologicalSpace M] {n : ℕ}
    (S : OMA.S_mo_143925.SymplecticAtlas M n)
    (T : M ≃ₜ M) (hT : OMA.S_mo_143925.IsSymplectomorphism S T)
    {r : ℝ} {b : OMA.S_mo_143925.Model n → M}
    (hb : OMA.S_mo_143925.IsSymplecticEmbedding S r b) :
    ∀ k : ℕ, OMA.S_mo_143925.IsSymplecticEmbedding S r (T^[k] ∘ b)
  | 0 => by simpa using hb
  | k + 1 => by
    have ih := isSymplecticEmbedding_iterate S T hT hb k
    have hfun : (⇑T)^[k + 1] ∘ b = (⇑T) ∘ ((⇑T)^[k] ∘ b) := by
      funext z
      exact Function.iterate_succ_apply' (⇑T) k (b z)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun]
      exact T.continuous.comp_continuousOn ih.1
    · intro x hx y hy hxy
      rw [hfun] at hxy
      exact ih.2.1 hx hy (T.injective hxy)
    · intro s hsr hs
      have hopen : IsOpen ((T^[k] ∘ b) '' s) := ih.2.2.1 s hsr hs
      rw [hfun, Set.image_comp]
      exact T.isOpenMap _ hopen
    · intro y hy χ hχ hyχ
      have hprev_y : (T^[k + 1] ∘ b) y = T (T^[k] (b y)) :=
        Function.iterate_succ_apply' (⇑T) k (b y)
      rw [hprev_y] at hyχ
      rcases S.covering (T^[k] (b y)) with ⟨ψ, hψ, hψmem⟩
      have hsymp_prev : OMA.S_mo_143925.IsSymplecticAt (ψ ∘ (T^[k] ∘ b)) y :=
        ih.2.2.2 y hy ψ hψ hψmem
      have hsymp_T : OMA.S_mo_143925.IsSymplecticAt (χ ∘ T ∘ ψ.symm) (ψ (T^[k] (b y))) :=
        hT.1 ψ hψ χ hχ (T^[k] (b y)) hψmem hyχ
      have hcomp :
          OMA.S_mo_143925.IsSymplecticAt
            ((χ ∘ T ∘ ψ.symm) ∘ (ψ ∘ (T^[k] ∘ b))) y :=
        isSymplecticAt_comp hsymp_T hsymp_prev
      have hcontAt : ContinuousAt (T^[k] ∘ b) y :=
        ih.1.continuousAt (Metric.isOpen_ball.mem_nhds hy)
      have hnhds : (T^[k] ∘ b) ⁻¹' ψ.source ∈ 𝓝 y :=
        hcontAt.preimage_mem_nhds (ψ.open_source.mem_nhds hψmem)
      have hev : ((χ ∘ T ∘ ψ.symm) ∘ (ψ ∘ (T^[k] ∘ b))) =ᶠ[𝓝 y] (χ ∘ (T^[k + 1] ∘ b)) := by
        filter_upwards [hnhds] with z hz
        change χ (T (ψ.symm (ψ (T^[k] (b z))))) = χ ((T^[k + 1] ∘ b) z)
        have hz' : (⇑T)^[k] (b z) ∈ ψ.source := hz
        rw [ψ.left_inv hz', hfun]
        rfl
      exact isSymplecticAt_congr hev hcomp

theorem OMA.solution : type_of% @OMA.S_mo_143925.main := by
  intro M _ _ _ _ n _hn S hpack T hT U hUopen hUne
  rcases hUne with ⟨x, hxU⟩
  rcases S.covering x with ⟨φ, hφ, hxφ⟩
  have hopenV : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hUopen
  have hmemV : φ x ∈ φ.target ∩ φ.symm ⁻¹' U := by
    refine ⟨φ.map_source hxφ, ?_⟩
    simpa [φ.left_inv hxφ] using hxU
  rcases Metric.isOpen_iff.mp hopenV (φ x) hmemV with ⟨r, hr, hball⟩
  let b : OMA.S_mo_143925.Model n → M := fun y => φ.symm (y + φ x)
  have hb_maps : ∀ y ∈ Metric.ball (0 : OMA.S_mo_143925.Model n) r, y + φ x ∈ φ.target := by
    intro y hy
    have hdist : y + φ x ∈ Metric.ball (φ x) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (hball hdist).1
  have hb_memU : ∀ y ∈ Metric.ball (0 : OMA.S_mo_143925.Model n) r, b y ∈ U := by
    intro y hy
    have hdist : y + φ x ∈ Metric.ball (φ x) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (hball hdist).2
  have hb_emb : OMA.S_mo_143925.IsSymplecticEmbedding S r b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hadd : ContinuousOn (fun y : OMA.S_mo_143925.Model n => y + φ x) (Metric.ball 0 r) :=
        (continuous_id.add continuous_const).continuousOn
      exact φ.continuousOn_invFun.comp hadd hb_maps
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h1 := φ.symm.injOn (hb_maps y₁ hy₁) (hb_maps y₂ hy₂) hEq
      exact add_right_cancel h1
    · intro s hsr hs
      have hs' : IsOpen ((fun y : OMA.S_mo_143925.Model n => y + φ x) '' s) :=
        (Homeomorph.addRight (φ x)).isOpenMap s hs
      have hsub : (fun y : OMA.S_mo_143925.Model n => y + φ x) '' s ⊆ φ.target := by
        rintro _ ⟨y, hy, rfl⟩
        exact hb_maps y (hsr hy)
      have hEq : b '' s = φ.symm '' ((fun y : OMA.S_mo_143925.Model n => y + φ x) '' s) := by
        rw [Set.image_image]
      rw [hEq]
      exact φ.isOpen_image_symm_of_subset_target hs' hsub
    · intro y hy ψ hψ hbyψ
      have hytgt : y + φ x ∈ φ.target := hb_maps y hy
      have htrans_mem : y + φ x ∈ (φ.symm.trans ψ).source := ⟨hytgt, hbyψ⟩
      have htrans : OMA.S_mo_143925.IsSymplecticAt (ψ ∘ φ.symm) (y + φ x) :=
        S.symplectic_transition φ hφ ψ hψ (y + φ x) htrans_mem
      exact isSymplecticAt_comp (g := ψ ∘ φ.symm) (f := fun z => z + φ x)
        htrans (isSymplecticAt_add_const (φ x) y)
  by_contra hno
  apply hpack r hr
  refine ⟨fun k => T^[k] ∘ b, fun k => isSymplecticEmbedding_iterate S T hT hb_emb k, ?_⟩
  have hdisj_lt : ∀ i j : ℕ, i < j →
      Disjoint ((T^[i] ∘ b) '' Metric.ball 0 r) ((T^[j] ∘ b) '' Metric.ball 0 r) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    change (⇑T)^[j] (b y₂) = (⇑T)^[i] (b y₁) at hEq
    have hj : j = i + (j - i) := by omega
    rw [hj, Function.iterate_add_apply] at hEq
    have hEq' : (⇑T)^[j - i] (b y₂) = b y₁ := (T.injective.iterate i) hEq
    apply hno
    refine ⟨j - i, by omega, b y₁, ?_, hb_memU y₁ hy₁⟩
    exact ⟨b y₂, hb_memU y₂ hy₂, hEq'⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj_lt i j hlt
  · exact (hdisj_lt j i hgt).symm
