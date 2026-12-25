import OMAStatements.S_mo_300372

open OMA.S_mo_300372

private theorem graph_closed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) : IsClosed (funcGraph f) :=
  isClosed_eq continuous_snd (hf.comp continuous_fst)

private theorem graph_continuous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : IsClosed (funcGraph f)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have he : Prod.fst '' (funcGraph f ∩ Prod.snd ⁻¹' s) = f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl⟩
      change b = f a at hab
      exact hab ▸ hb
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (hs.preimage continuous_snd))

private noncomputable def graph_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsClosed (funcGraph f)) (hb : Function.Bijective f) : X ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) (graph_continuous hf)

private theorem recip_mul (x : ℝ) (hx : x ≠ 0) : x * recipZero x = 1 := by
  rw [recipZero, if_neg hx, mul_inv_cancel₀ hx]

private theorem recip_closed : IsClosed (funcGraph recipZero) := by
  have he : funcGraph recipZero =
      {p : ℝ × ℝ | p.1 * p.2 = 1} ∪ {(0, 0)} := by
    ext ⟨x, y⟩
    change (y = recipZero x) ↔ (x * y = 1 ∨ (x, y) = (0, 0))
    constructor
    · rintro rfl
      by_cases hx : x = 0
      · right
        subst x
        simp [recipZero]
      · exact Or.inl (recip_mul x hx)
    · rintro (h | h)
      · have hx : x ≠ 0 := by
          rintro rfl
          norm_num at h
        exact mul_left_cancel₀ hx (h.trans (recip_mul x hx).symm)
      · cases h
        simp [recipZero]
  rw [he]
  exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union
    isClosed_singleton

private theorem recip_discontinuous : ¬ Continuous recipZero := by
  intro h
  have hc : IsClosed {x : ℝ | x * recipZero x = 1} :=
    isClosed_eq (continuous_id.mul h) continuous_const
  have h0 : (0 : ℝ) ∈ {x : ℝ | x * recipZero x = 1}ᶜ := by simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 0 h0
  have hm : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  exact (hball hm) (recip_mul (r / 2) (by linarith))

theorem OMA.solution : type_of% @OMA.S_mo_300372.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, recip_closed, recip_discontinuous⟩
  · intro X Y _ _ _ f hf
    exact graph_closed hf
  · intro X Y _ _ _ f hf
    exact graph_continuous hf
  · intro X Y _ _ _ _ f
    exact ⟨graph_continuous, graph_closed⟩
  · intro X Y _ _ _ _ _ f hf hb
    exact ⟨graph_homeomorph hf hb, fun _ => rfl⟩
  · intro X Y Z _ _ _ _ _ _ f g hf hg
    exact graph_closed ((graph_continuous hg).comp (graph_continuous hf))
  · intro C D _ _ _ _ _ f hf hb
    let e := fun d => graph_homeomorph (hf d) (hb d)
    let h : (Σ d, C d) ≃ₜ (Σ d, D d) :=
      { toEquiv := Equiv.sigmaCongrRight (fun d => (e d).toEquiv)
        continuous_toFun := continuous_sigma (fun d => continuous_sigmaMk.comp (e d).continuous)
        continuous_invFun := continuous_sigma (fun d => continuous_sigmaMk.comp (e d).symm.continuous) }
    exact ⟨h, fun _ _ => rfl⟩
  · intro X Y _ _ _ _ _ _ _ f
    let x := Classical.choice ‹Nonempty X›
    have he : f = fun _ => f x := funext fun _ => Subsingleton.elim _ _
    exact ⟨graph_closed (he ▸ continuous_const), fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨x, Subsingleton.elim _ y⟩⟩
