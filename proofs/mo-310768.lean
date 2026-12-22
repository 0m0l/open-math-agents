import OMAStatements.S_mo_310768
open OMA.S_mo_310768
open scoped ContDiff Manifold

private lemma coveringSection {M P : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] [TopologicalSpace P]
    (a : C(P,M)) (ha : IsCoveringMap a) (p : P) :
    ∃ s : C(M,P), (∀ x, a (s x) = x) ∧ s (a p) = p := by
  obtain ⟨s, ⟨hp, hcomp⟩, _⟩ :=
    ha.existsUnique_continuousMap_lifts (ContinuousMap.id M) (a p) p rfl
  exact ⟨s, fun x => congrFun hcomp x, hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_310768.main := by
  intro E M P _ _ _ _ _ _ _ _ _ _ _ G H gs hsmooth a b L R haL hbL haR hbR
    hcomm bPrincipal aPrincipal
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨p, _⟩ := a.onto x₀
  obtain ⟨s, hs, hsp⟩ := coveringSection a.map a.cov p
  obtain ⟨t, ht, htp⟩ := coveringSection b.map b.cov p
  let f : C(M,M) := b.map.comp s
  let j : C(M,M) := a.map.comp t
  have htf : (t : M → P) ∘ f = s := by
    refine b.cov.eq_of_comp_eq (t.continuous.comp f.continuous) s.continuous ?_
      (a.map p) ?_
    · funext x
      exact ht (f x)
    · change t (b.map (s (a.map p))) = s (a.map p)
      rw [hsp, htp]
  have hsj : (s : M → P) ∘ j = t := by
    refine a.cov.eq_of_comp_eq (s.continuous.comp j.continuous) t.continuous ?_
      (b.map p) ?_
    · funext x
      exact hs (j x)
    · change s (a.map (t (b.map p))) = t (b.map p)
      rw [htp, hsp]
  have hleft : Function.LeftInverse j f := by
    intro x
    change a.map (t (f x)) = x
    rw [show t (f x) = s x from congrFun htf x, hs]
  have hright : Function.RightInverse j f := by
    intro x
    change b.map (s (j x)) = x
    rw [show s (j x) = t x from congrFun hsj x, ht]
  have hss : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s := a.detect s (by
    rw [show a.map ∘ (s : M → P) = id from funext hs]
    exact contMDiff_id)
  have htt : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ t := b.detect t (by
    rw [show b.map ∘ (t : M → P) = id from funext ht]
    exact contMDiff_id)
  let F : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞ :=
    { toEquiv := {
        toFun := f
        invFun := j
        left_inv := hleft
        right_inv := hright }
      contMDiff_toFun := b.smooth.comp hss
      contMDiff_invFun := a.smooth.comp htt }
  have intertwine (g : G) (h : H)
      (hbase : (R h) ((L g) p) = s (g.val (a.map p))) :
      ∀ x, f (g.val x) = h.val (f x) := by
    have hlift : (s : M → P) ∘ g.val = (R h) ∘ ((L g) ∘ s) := by
      refine a.cov.eq_of_comp_eq (s.continuous.comp (gs g).continuous)
        ((R h).continuous.comp ((L g).continuous.comp s.continuous)) ?_ (a.map p) ?_
      · funext x
        change a.map (s (g.val x)) = a.map ((R h) ((L g) (s x)))
        rw [hs, haR, haL, hs]
      · change s (g.val (a.map p)) = (R h) ((L g) (s (a.map p)))
        rw [hsp]
        exact hbase.symm
    intro x
    change b.map (s (g.val x)) = h.val (b.map (s x))
    rw [show s (g.val x) = (R h) ((L g) (s x)) from congrFun hlift x, hbR, hbL]
  refine ⟨F, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    let h : H := ⟨k, hk⟩
    let q := t (h.val (b.map p))
    have hq : b.map ((R h) p) = b.map q := by
      change b.map ((R h) p) = b.map (t (h.val (b.map p)))
      rw [hbR, ht]
    obtain ⟨g, hg, _⟩ := bPrincipal _ _ hq
    have heq : (R h) ((L g) p) = q := (hcomm g h p).symm.trans hg
    have haq : a.map q = g.val (a.map p) := by
      rw [← heq, haR, haL]
    have hsq : s (g.val (a.map p)) = q := by
      rw [← haq]
      exact congrFun hsj (h.val (b.map p))
    have he := intertwine g h (heq.trans hsq.symm)
    have hequiv : F.toEquiv.trans (k.trans F.toEquiv.symm) = g.val := by
      apply Equiv.ext
      intro x
      change j (k (f x)) = g.val x
      have hx : f (g.val x) = k (f x) := he x
      rw [← hx]
      exact hleft _
    rw [hequiv]
    exact g.property
  · intro hk
    let g : G := ⟨_, hk⟩
    have hq : a.map ((L g) p) = a.map (s (g.val (a.map p))) := by
      rw [haL, hs]
    obtain ⟨h, hh, _⟩ := aPrincipal _ _ hq
    have he := intertwine g h hh
    have hequiv : k = h.val := by
      apply Equiv.ext
      intro y
      have hx := he (j y)
      change f (j (k (f (j y)))) = h.val (f (j y)) at hx
      rw [hright (k (f (j y))), hright y] at hx
      exact hx
    rw [hequiv]
    exact h.property
