import OMAStatements.S_mo_310768
import Mathlib

/-!
# Conjugacy of group actions from an orbifold principal bibundle

We prove `OMA.S_mo_310768.main`. Over a simply connected, locally path-connected manifold `M`,
any covering map `p : P → M` has a unique continuous section `liftSection cov p₀ : C(M, P)`
passing through a chosen basepoint `p₀ : P`, constructed via path lifting (`IsCoveringMap.liftPath`)
and proved path-independent via homotopy lifting (`IsCoveringMap.liftHomotopy`) and continuity
on path-connected neighborhoods inside evenly covered sets.

Applying this to both anchors `a, b : Anchor P` at a common `p₀ : P` yields continuous sections
`s, t : C(M, P)` that are smooth by `a.detect` and `b.detect`, mutually inverse modulo `a.map`
and `b.map` by `IsCoveringMap.eq_of_comp_eq`, and hence define a diffeomorphism `F := b.map ∘ s`
with inverse `a.map ∘ t`. Unique transitive actions `L, R` on fibers conjugate `H` to `G` via `F`.
-/

namespace OMA.P_mo_310768

open OMA.S_mo_310768
open scoped ContDiff Manifold

section CoveringSection

lemma cov_eq_of_comp_eq {A P M : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace P] [TopologicalSpace M] {p : P → M} (cov : IsCoveringMap p)
    {g₁ g₂ : A → P} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (he : ∀ x, p (g₁ x) = p (g₂ x)) (a : A) (ha : g₁ a = g₂ a) : ∀ x, g₁ x = g₂ x :=
  congrFun (cov.eq_of_comp_eq h₁ h₂ (funext he) a ha)

lemma liftPath_one_eq_of_homotopic {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    {p : P → M} (cov : IsCoveringMap p) {m₀ m₁ : M} {γ₁ γ₂ : Path m₀ m₁}
    (h : γ₁.Homotopic γ₂) (p₀ : P) (hp₀ : p p₀ = m₀) :
    cov.liftPath γ₁.toContinuousMap p₀ (γ₁.source.trans hp₀.symm) 1 =
      cov.liftPath γ₂.toContinuousMap p₀ (γ₂.source.trans hp₀.symm) 1 := by
  rcases h with ⟨H⟩
  let f : C(unitInterval, P) := cov.liftPath γ₁.toContinuousMap p₀ (γ₁.source.trans hp₀.symm)
  have hf_at : ∀ t : unitInterval, p (f t) = γ₁ t := by
    intro t
    exact congrFun (cov.liftPath_lifts γ₁.toContinuousMap p₀ (γ₁.source.trans hp₀.symm)) t
  have H_0 : ∀ s : unitInterval, H (0, s) = p (f s) := by
    intro s
    rw [show H (0, s) = γ₁ s from H.apply_zero s]
    exact (hf_at s).symm
  let H_tilde : C(unitInterval × unitInterval, P) := cov.liftHomotopy H.toContinuousMap f H_0
  have hH_at : ∀ q : unitInterval × unitInterval, p (H_tilde q) = H q := by
    intro q
    exact congrFun (cov.liftHomotopy_lifts H.toContinuousMap f H_0) q
  have h10 : H_tilde (1, 0) = p₀ := by
    refine cov_eq_of_comp_eq cov
      (H_tilde.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun t => ?_) (0 : unitInterval) ?_ (1 : unitInterval)
    · change p (H_tilde (t, 0)) = p p₀
      rw [hH_at (t, 0)]
      change H (t, 0) = p p₀
      rw [H.eq_fst t (Set.mem_insert 0 {1})]
      change γ₁ 0 = p p₀
      rw [γ₁.source, hp₀]
    · change H_tilde (0, 0) = p₀
      rw [cov.liftHomotopy_zero]
      exact cov.liftPath_zero _ _ _
  have h11 : H_tilde (1, 1) = f 1 := by
    refine cov_eq_of_comp_eq cov
      (H_tilde.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun t => ?_) (0 : unitInterval) ?_ (1 : unitInterval)
    · change p (H_tilde (t, 1)) = p (f 1)
      rw [hH_at (t, 1), hf_at 1]
      change H (t, 1) = γ₁ 1
      exact H.eq_fst t (Set.mem_insert_of_mem 0 rfl)
    · change H_tilde (0, 1) = f 1
      exact cov.liftHomotopy_zero _ _ _ 1
  have h11' :
      H_tilde (1, 1) = cov.liftPath γ₂.toContinuousMap p₀ (γ₂.source.trans hp₀.symm) 1 := by
    refine cov_eq_of_comp_eq cov
      (H_tilde.continuous.comp (continuous_const.prodMk continuous_id))
      (ContinuousMap.continuous _) (fun s => ?_) (0 : unitInterval) ?_ (1 : unitInterval)
    · change p (H_tilde (1, s)) = p (cov.liftPath γ₂.toContinuousMap p₀ (γ₂.source.trans hp₀.symm) s)
      rw [hH_at (1, s)]
      have h2 : p (cov.liftPath γ₂.toContinuousMap p₀ (γ₂.source.trans hp₀.symm) s) = γ₂ s :=
        congrFun (cov.liftPath_lifts _ _ _) s
      rw [h2]
      exact H.apply_one s
    · change H_tilde (1, 0) = cov.liftPath γ₂.toContinuousMap p₀ (γ₂.source.trans hp₀.symm) 0
      rw [h10, cov.liftPath_zero]
  exact h11.symm.trans h11'

noncomputable def liftSectionFun {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] {p : P → M} (cov : IsCoveringMap p) (p₀ : P) (m : M) : P :=
  cov.liftPath (PathConnectedSpace.somePath (p p₀) m).toContinuousMap p₀
    (PathConnectedSpace.somePath (p p₀) m).source 1

lemma liftSectionFun_eq_of_path {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] {p : P → M} (cov : IsCoveringMap p) (p₀ : P)
    {m : M} (γ : Path (p p₀) m) :
    liftSectionFun cov p₀ m = cov.liftPath γ.toContinuousMap p₀ γ.source 1 :=
  liftPath_one_eq_of_homotopic cov (SimplyConnectedSpace.paths_homotopic _ γ) p₀ rfl

lemma liftSectionFun_base {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] {p : P → M} (cov : IsCoveringMap p) (p₀ : P) :
    liftSectionFun cov p₀ (p p₀) = p₀ := by
  rw [liftSectionFun_eq_of_path cov p₀ (Path.refl (p p₀))]
  refine cov_eq_of_comp_eq cov (ContinuousMap.continuous _) continuous_const
    (fun t => ?_) (0 : unitInterval) ?_ (1 : unitInterval)
  · have h := congrFun (cov.liftPath_lifts (Path.refl (p p₀)).toContinuousMap p₀
      (Path.refl (p p₀)).source) t
    exact h
  · exact cov.liftPath_zero _ _ _

lemma map_liftSectionFun {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] {p : P → M} (cov : IsCoveringMap p) (p₀ : P) (m : M) :
    p (liftSectionFun cov p₀ m) = m := by
  dsimp only [liftSectionFun]
  have h := congrFun (cov.liftPath_lifts (PathConnectedSpace.somePath (p p₀) m).toContinuousMap p₀
    (PathConnectedSpace.somePath (p p₀) m).source) 1
  exact h.trans (PathConnectedSpace.somePath (p p₀) m).target

lemma liftSectionFun_trans {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] {p : P → M} (cov : IsCoveringMap p) (p₀ : P)
    {m y : M} (δ : Path m y) :
    liftSectionFun cov p₀ y =
      cov.liftPath δ.toContinuousMap (liftSectionFun cov p₀ m)
        (δ.source.trans (map_liftSectionFun cov p₀ m).symm) 1 := by
  let α : Path (p p₀) m := PathConnectedSpace.somePath (p p₀) m
  rw [liftSectionFun_eq_of_path cov p₀ (α.trans δ)]
  have htrans := cov.liftPath_trans (rfl : p p₀ = p p₀) α δ
  have h1 := congrFun (congrArg DFunLike.coe htrans) 1
  exact h1.trans (Path.target _)

lemma continuous_liftSectionFun {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] {p : P → M}
    (cov : IsCoveringMap p) (p₀ : P) :
    Continuous (liftSectionFun cov p₀) := by
  rw [continuous_iff_continuousAt]
  intro m
  rcases cov m with ⟨_, U, hmU, hUo, _, H, hH⟩
  let V : Set M := pathComponentIn U m
  have hVo : IsOpen V := hUo.pathComponentIn m
  have hmV : m ∈ V := by
    change JoinedIn U m m
    exact JoinedIn.refl hmU
  have hVU : V ⊆ U := pathComponentIn_subset
  have hsmU : liftSectionFun cov p₀ m ∈ p ⁻¹' U := by
    change p (liftSectionFun cov p₀ m) ∈ U
    rw [map_liftSectionFun cov p₀ m]
    exact hmU
  let i₀ : ↥(p ⁻¹' {m}) := (H ⟨liftSectionFun cov p₀ m, hsmU⟩).2
  let g : V → P := fun y => (H.symm (⟨y.1, hVU y.2⟩, i₀)).1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp
      (H.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  have hg_m : g ⟨m, hmV⟩ = liftSectionFun cov p₀ m := by
    have hfst : (H ⟨liftSectionFun cov p₀ m, hsmU⟩).1 = ⟨m, hmU⟩ := by
      ext1
      exact (hH ⟨liftSectionFun cov p₀ m, hsmU⟩).trans (map_liftSectionFun cov p₀ m)
    have hprod : H ⟨liftSectionFun cov p₀ m, hsmU⟩ = (⟨m, hmU⟩, i₀) :=
      Prod.ext hfst rfl
    have hinv : H.symm (⟨m, hmU⟩, i₀) = ⟨liftSectionFun cov p₀ m, hsmU⟩ := by
      rw [← hprod, H.symm_apply_apply]
    exact congrArg Subtype.val hinv
  have hg_eq : ∀ y : V, g y = liftSectionFun cov p₀ y.1 := by
    intro y
    have hyJ : JoinedIn U m y.1 := y.2
    rcases hyJ with ⟨δ, hδ⟩
    let δ_tilde : unitInterval → P := fun t => (H.symm (⟨δ t, hδ t⟩, i₀)).1
    have hδ_cont : Continuous δ_tilde :=
      continuous_subtype_val.comp
        (H.symm.continuous.comp ((δ.continuous.subtype_mk hδ).prodMk continuous_const))
    have hδ_lifts : ∀ t : unitInterval, p (δ_tilde t) = δ t := by
      intro t
      have h1 := hH (H.symm (⟨δ t, hδ t⟩, i₀))
      rw [H.apply_symm_apply] at h1
      exact h1.symm
    have hδ_0 : δ_tilde 0 = liftSectionFun cov p₀ m := by
      have harg : (⟨δ 0, hδ 0⟩ : U) = ⟨m, hmU⟩ := Subtype.ext δ.source
      change (H.symm ((⟨δ 0, hδ 0⟩ : U), i₀)).1 = liftSectionFun cov p₀ m
      rw [harg]
      exact hg_m
    have hlift_eq :
        δ_tilde 1 =
          cov.liftPath δ.toContinuousMap (liftSectionFun cov p₀ m)
            (δ.source.trans (map_liftSectionFun cov p₀ m).symm) 1 := by
      refine cov_eq_of_comp_eq cov hδ_cont (ContinuousMap.continuous _) (fun t => ?_)
        (0 : unitInterval) ?_ (1 : unitInterval)
      · have hl := congrFun (cov.liftPath_lifts δ.toContinuousMap (liftSectionFun cov p₀ m)
          (δ.source.trans (map_liftSectionFun cov p₀ m).symm)) t
        exact (hδ_lifts t).trans hl.symm
      · rw [hδ_0, cov.liftPath_zero]
    have h1 : δ_tilde 1 = liftSectionFun cov p₀ y.1 := by
      rw [liftSectionFun_trans cov p₀ δ]
      exact hlift_eq
    rw [← h1]
    have h1arg : (⟨δ 1, hδ 1⟩ : U) = ⟨y.1, hVU y.2⟩ := Subtype.ext δ.target
    change (H.symm ((⟨y.1, hVU y.2⟩ : U), i₀)).1 = (H.symm ((⟨δ 1, hδ 1⟩ : U), i₀)).1
    rw [h1arg]
  have hcontOn : ContinuousOn (liftSectionFun cov p₀) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : V.domRestrict (liftSectionFun cov p₀) = g := by
      ext y
      exact (hg_eq y).symm
    rw [hfun]
    exact hg_cont
  exact hcontOn.continuousAt (hVo.mem_nhds hmV)

noncomputable def liftSection {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    {p : P → M} (cov : IsCoveringMap p) (p₀ : P) : C(M, P) :=
  ⟨liftSectionFun cov p₀, continuous_liftSectionFun cov p₀⟩

end CoveringSection

theorem main :
    ∀ {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
      [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
      [TopologicalSpace P] [ChartedSpace E P]
      (G H : Subgroup (Equiv.Perm M))
      (_gs : ∀ g : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (g.val : M → M))
      (_hs : ∀ h : H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (h.val : M → M))
      (a b : Anchor (E := E) (M := M) P)
      (L : G →* Homeomorph P P) (R : H →* Homeomorph P P),
      (∀ g x, a.map (L g x) = g.val (a.map x)) →
      (∀ g x, b.map (L g x) = b.map x) →
      (∀ h x, a.map (R h x) = a.map x) →
      (∀ h x, b.map (R h x) = h.val (b.map x)) →
      (∀ g h x, L g (R h x) = R h (L g x)) →
      (∀ x y, b.map x = b.map y → ∃! g, L g x = y) →
      (∀ x y, a.map x = a.map y → ∃! h, R h x = y) →
      ∃ F : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞,
        ∀ k : Equiv.Perm M, k ∈ H ↔ F.toEquiv.trans (k.trans F.toEquiv.symm) ∈ G := by
  intro E M P _ _ _ _ _ _ _ _ _ _ _ G H gs hs a b L R hLa hLb hRa hRb _hLR hLuniq hRuniq
  have _ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨p₀, _⟩ := a.onto (Classical.arbitrary M)
  let s : C(M, P) := liftSection a.cov p₀
  let t : C(M, P) := liftSection b.cov p₀
  have hsa : ∀ m : M, a.map (s m) = m := map_liftSectionFun a.cov p₀
  have htb : ∀ m : M, b.map (t m) = m := map_liftSectionFun b.cov p₀
  have hs0 : s (a.map p₀) = p₀ := liftSectionFun_base a.cov p₀
  have ht0 : t (b.map p₀) = p₀ := liftSectionFun_base b.cov p₀
  have hs_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s := by
    refine a.detect s ?_
    have hcomp : ((a.map : P → M) ∘ (s : M → P)) = id := funext hsa
    rw [hcomp]
    exact contMDiff_id
  have ht_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t := by
    refine b.detect t ?_
    have hcomp : ((b.map : P → M) ∘ (t : M → P)) = id := funext htb
    rw [hcomp]
    exact contMDiff_id
  have hsat : ∀ m : M, s (a.map (t m)) = t m := by
    refine cov_eq_of_comp_eq a.cov
      (s.continuous.comp (a.map.continuous.comp t.continuous)) t.continuous
      (fun x => hsa (a.map (t x))) (b.map p₀) ?_
    rw [ht0, hs0]
  have htbs : ∀ m : M, t (b.map (s m)) = s m := by
    refine cov_eq_of_comp_eq b.cov
      (t.continuous.comp (b.map.continuous.comp s.continuous)) s.continuous
      (fun x => htb (b.map (s x))) (a.map p₀) ?_
    rw [hs0, ht0]
  have hleft : Function.LeftInverse (a.map ∘ t) (b.map ∘ s) := by
    intro m
    change a.map (t (b.map (s m))) = m
    rw [htbs m, hsa m]
  have hright : Function.RightInverse (a.map ∘ t) (b.map ∘ s) := by
    intro m
    change b.map (s (a.map (t m))) = m
    rw [hsat m, htb m]
  let F : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞ :=
    { toFun := b.map ∘ s
      invFun := a.map ∘ t
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := b.smooth.comp hs_smooth
      contMDiff_invFun := a.smooth.comp ht_smooth }
  refine ⟨F, fun k => ?_⟩
  constructor
  · intro hkH
    let h : H := ⟨k, hkH⟩
    let m₀ : M := a.map p₀
    have hbm : b.map (R h p₀) = b.map (t (h.val (F m₀))) := by
      rw [hRb h p₀, htb]
      congr 1
      change b.map p₀ = b.map (s (a.map p₀))
      rw [hs0]
    rcases hLuniq (R h p₀) (t (h.val (F m₀))) hbm with ⟨g, hg, _⟩
    have hφψ : ∀ m : M, L g (R h (s m)) = t (h.val (F m)) := by
      refine cov_eq_of_comp_eq b.cov
        ((L g).continuous.comp ((R h).continuous.comp s.continuous))
        (t.continuous.comp ((hs h).continuous.comp F.continuous))
        (fun m => ?_) m₀ ?_
      · rw [hLb g _, hRb h _, htb]
        rfl
      · change L g (R h (s (a.map p₀))) = t (h.val (F m₀))
        rw [hs0, hg]
    have hconj : F.toEquiv.trans (k.trans F.toEquiv.symm) = g.val := by
      ext m
      have hm := congrArg a.map (hφψ m)
      rw [hLa g _, hRa h _, hsa m] at hm
      exact hm.symm
    rw [hconj]
    exact g.2
  · intro hkG
    let g : G := ⟨F.toEquiv.trans (k.trans F.toEquiv.symm), hkG⟩
    let m₁ : M := b.map p₀
    have ham : a.map (L g p₀) = a.map (s (g.val (F.symm m₁))) := by
      rw [hLa g p₀, hsa]
      congr 1
      change a.map p₀ = a.map (t (b.map p₀))
      rw [ht0]
    rcases hRuniq (L g p₀) (s (g.val (F.symm m₁))) ham with ⟨h, hh, _⟩
    have hφψ' : ∀ m : M, R h (L g (t m)) = s (g.val (F.symm m)) := by
      refine cov_eq_of_comp_eq a.cov
        ((R h).continuous.comp ((L g).continuous.comp t.continuous))
        (s.continuous.comp ((gs g).continuous.comp F.symm.continuous))
        (fun m => ?_) m₁ ?_
      · rw [hRa h _, hLa g _, hsa]
        rfl
      · change R h (L g (t (b.map p₀))) = s (g.val (F.symm m₁))
        rw [ht0, hh]
    have hconj : k = h.val := by
      ext m
      have hm := congrArg b.map (hφψ' m)
      rw [hRb h _, hLb g _, htb m] at hm
      have hF : F (g.val (F.symm m)) = k m := by
        change F (F.symm (k (F (F.symm m)))) = k m
        simp
      rw [← hF]
      exact hm.symm
    rw [hconj]
    exact h.2

end OMA.P_mo_310768

theorem OMA.solution : type_of% @OMA.S_mo_310768.main :=
  OMA.P_mo_310768.main
