import OMAStatements.S_mo_310768
import Mathlib

namespace OMA.P310768

open OMA.S_mo_310768
open scoped ContDiff Manifold

theorem lift_unique {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [TopologicalSpace P] [ChartedSpace E P] (c : Anchor (E := E) (M := M) P)
    (f : C(M, M)) (m0 : M) (F1 F2 : C(M, P)) (h1 : ∀ m, c.map (F1 m) = f m)
    (h2 : ∀ m, c.map (F2 m) = f m) (h0 : F1 m0 = F2 m0) : F1 = F2 := by
  obtain ⟨F, _, huniq⟩ := c.cov.existsUnique_continuousMap_lifts f m0 (F1 m0) (h1 m0)
  have e1 := huniq F1 ⟨rfl, funext h1⟩
  have e2 := huniq F2 ⟨h0.symm, funext h2⟩
  rw [e1, e2]

theorem exists_section {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [TopologicalSpace P] [ChartedSpace E P] (c : Anchor (E := E) (M := M) P)
    (m0 : M) (x0 : P) (hx : c.map x0 = m0) :
    ∃ s : C(M, P), s m0 = x0 ∧ ∀ m, c.map (s m) = m := by
  obtain ⟨s, ⟨hs0, hs⟩, _⟩ := c.cov.existsUnique_continuousMap_lifts (ContinuousMap.id M) m0 x0
    (by simpa using hx)
  exact ⟨s, hs0, fun m => congrFun hs m⟩

theorem section_smooth {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace P] [ChartedSpace E P]
    (c : Anchor (E := E) (M := M) P) (s : C(M, P)) (hs : ∀ m, c.map (s m) = m) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ s := by
  apply c.detect s
  have : (c.map ∘ s) = id := funext hs
  rw [this]
  exact contMDiff_id

end OMA.P310768

open OMA.S_mo_310768 OMA.P310768 in
open scoped ContDiff Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_310768.main := by
  intro E M P _ _ _ _ _ _ _ _ _ _ _ G H gs hs a b L R haL hbL haR hbR hLR hbfib hafib
  obtain ⟨m0⟩ : Nonempty M := inferInstance
  obtain ⟨x0, hx0⟩ := a.onto m0
  obtain ⟨s, hs0, hsa⟩ := exists_section a m0 x0 hx0
  obtain ⟨t, ht0, htb⟩ := exists_section b (b.map x0) x0 rfl
  have hts : ∀ m, t (b.map (s m)) = s m := by
    have := lift_unique b (b.map.comp s) m0 (t.comp (b.map.comp s)) s
      (fun m => by simp [htb]) (fun m => rfl) (by simp [hs0, ht0])
    intro m
    exact congrArg (fun F : C(M, P) => F m) this
  have hst : ∀ m, s (a.map (t m)) = t m := by
    have := lift_unique a (a.map.comp t) (b.map x0) (s.comp (a.map.comp t)) t
      (fun m => by simp [hsa]) (fun m => rfl) (by simp [ht0, hx0, hs0])
    intro m
    exact congrArg (fun F : C(M, P) => F m) this
  let F : M → M := fun m => b.map (s m)
  let F' : M → M := fun m => a.map (t m)
  have hF'F : ∀ m, F' (F m) = m := fun m => by simp only [F, F', hts, hsa]
  have hFF' : ∀ m, F (F' m) = m := fun m => by simp only [F, F', hst, htb]
  have hG : ∀ g : G, ∃ h : H, ∀ m, F ((g⁻¹ : G).val m) = h.val (F m) := by
    intro g
    have hgc : Continuous ((g⁻¹ : G).val : M → M) := (gs (g⁻¹)).continuous
    let sec : C(M, P) := ⟨fun m => L g (s ((g⁻¹ : G).val m)),
      (L g).continuous.comp (s.continuous.comp hgc)⟩
    have hsec : ∀ m, a.map (sec m) = m := by
      intro m
      show a.map (L g (s ((g⁻¹ : G).val m))) = m
      rw [haL, hsa]
      simp
    obtain ⟨h, hh, -⟩ := hafib (s m0) (sec m0) (by rw [hsa, hsec])
    let sec2 : C(M, P) := ⟨fun m => R h (s m), (R h).continuous.comp s.continuous⟩
    have heq := lift_unique a (ContinuousMap.id M) m0 sec2 sec
      (fun m => by simp [sec2, haR, hsa]) (fun m => by simp [hsec]) hh
    refine ⟨h, fun m => ?_⟩
    have := congrArg (fun F : C(M, P) => b.map (F m)) heq
    simp only [sec2, sec, ContinuousMap.coe_mk] at this
    rw [hbR, hbL] at this
    exact this.symm
  have hH : ∀ k : H, ∃ g : G, ∀ m, F' ((k⁻¹ : H).val m) = g.val (F' m) := by
    intro k
    have hkc : Continuous ((k⁻¹ : H).val : M → M) := (hs (k⁻¹)).continuous
    let sec : C(M, P) := ⟨fun m => R k (t ((k⁻¹ : H).val m)),
      (R k).continuous.comp (t.continuous.comp hkc)⟩
    have hsec : ∀ m, b.map (sec m) = m := by
      intro m
      show b.map (R k (t ((k⁻¹ : H).val m))) = m
      rw [hbR, htb]
      simp
    obtain ⟨g, hg, -⟩ := hbfib (t (b.map x0)) (sec (b.map x0)) (by rw [htb, hsec])
    let sec2 : C(M, P) := ⟨fun m => L g (t m), (L g).continuous.comp t.continuous⟩
    have heq := lift_unique b (ContinuousMap.id M) (b.map x0) sec2 sec
      (fun m => by simp [sec2, hbL, htb]) (fun m => by simp [hsec]) hg
    refine ⟨g, fun m => ?_⟩
    have := congrArg (fun F : C(M, P) => a.map (F m)) heq
    simp only [sec2, sec, ContinuousMap.coe_mk] at this
    rw [haL, haR] at this
    exact this.symm
  let Fe : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞ :=
    { toFun := F
      invFun := F'
      left_inv := hF'F
      right_inv := hFF'
      contMDiff_toFun := b.smooth.comp (section_smooth a s hsa)
      contMDiff_invFun := a.smooth.comp (section_smooth b t htb) }
  refine ⟨Fe, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hH (⟨k, hk⟩ : H)⁻¹
    rw [inv_inv] at hg
    have e : Fe.toEquiv.trans (k.trans Fe.toEquiv.symm) = g.val := by
      ext m
      show F' (k (F m)) = g.val m
      have := hg (F m)
      simp only at this
      rw [this, hF'F]
    rw [e]; exact g.2
  · let gg : G := ⟨_, hk⟩
    obtain ⟨h, hh⟩ := hG gg⁻¹
    rw [inv_inv] at hh
    have e : k = h.val := by
      ext m
      have := hh (F' m)
      simp only [gg] at this
      have e2 : (Fe.toEquiv.trans (k.trans Fe.toEquiv.symm)) (F' m) = F' (k (F (F' m))) := rfl
      rw [e2, hFF', hFF'] at this
      exact this
    rw [e]; exact h.2
