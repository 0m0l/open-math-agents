import OMAStatements.S_mo_230603

open Filter Topology OMA.S_mo_230603

theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M Mt E F Γ _ _ _ _ _ _ p hp deck D hD
  have rep : ∀ (t : Mt → E) (x : Mt), ∃ s : M → E, t =ᶠ[𝓝 x] s ∘ p := by
    intro t x
    obtain ⟨e, hx, he⟩ := hp x
    refine ⟨t ∘ e.symm, ?_⟩
    rw [he]
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  choose r hr using rep
  let L := fun (t : Mt → E) (x : Mt) => D (r t x) (p x)
  have evalL (t : Mt → E) (x : Mt) (s : M → E) (h : t =ᶠ[𝓝 x] s ∘ p) :
      L t x = D s (p x) := by
    apply hD (r t x) s (p x)
    rw [← hp.map_nhds_eq x]
    exact eventually_map.mpr ((hr t x).symm.trans h)
  refine ⟨L, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t u x h
    exact evalL t x (r u x) (h.trans (hr u x))
  · intro s
    funext x
    exact evalL _ x s EventuallyEq.rfl
  · intro g t x
    let s := r t (g • x)
    change L _ x = D s (p (g • x))
    rw [deck]
    apply evalL
    have hg : Tendsto (fun y : Mt => g • y) (𝓝 x) (𝓝 (g • x)) :=
      (continuous_const_smul g).continuousAt
    filter_upwards [hg.eventually (hr t (g • x))] with y hy
    change t (g • y) = s (p (g • y)) at hy
    rw [deck] at hy
    exact hy
  · rintro K ⟨hK, liftK, _⟩
    funext t x
    rw [hK t (r t x ∘ p) x (hr t x), liftK]
    rfl
