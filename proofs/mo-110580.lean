import OMAStatements.S_mo_110580
import Mathlib

namespace OMA.P110580

def RelX (x y : ℝ) : Prop :=
  x = y ∨ ((x ∈ Set.Icc (0:ℝ) 1 ∨ x = 2) ∧ (y = 10 ∨ y = 11)) ∨ (x ∈ Set.Ico (0:ℝ) 1 ∧ y = 2)

theorem rel_refl (x : ℝ) : RelX x x := Or.inl rfl

theorem rel_trans {x y z : ℝ} (h1 : RelX x y) (h2 : RelX y z) : RelX x z := by
  rcases h1 with rfl | ⟨hx, hy⟩ | ⟨hx, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨hy2, _⟩ | ⟨hy2, _⟩
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exfalso
      rcases hy with rfl | rfl <;> rcases hy2 with ⟨_, h⟩ | h <;> norm_num at h
    · exfalso
      rcases hy with rfl | rfl <;> obtain ⟨_, h⟩ := hy2 <;> norm_num at h
  · rcases h2 with rfl | ⟨_, hz⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inr ⟨hx, rfl⟩)
    · exact Or.inr (Or.inl ⟨Or.inl ⟨hx.1, hx.2.le⟩, hz⟩)
    · exfalso; obtain ⟨_, h⟩ := h; norm_num at h

end OMA.P110580

open Set Filter Topology OMA.P110580 in
theorem OMA.solution : type_of% @OMA.S_mo_110580.main := by
  refine ⟨RelX, rel_refl, fun h1 h2 => rel_trans h1 h2, ?_, ?_, ?_, ?_⟩
  · have e : {q : ℝ × ℝ | RelX q.1 q.2} =
        {q : ℝ × ℝ | q.1 = q.2} ∪
        {q : ℝ × ℝ | (q.1 ∈ Icc (0:ℝ) 1 ∨ q.1 = 2) ∧ (q.2 = 10 ∨ q.2 = 11)} ∪
        ({q : ℝ × ℝ | q.1 ∈ Icc (0:ℝ) 1 ∧ q.2 = 2} ∩ {q : ℝ × ℝ | q.1 < 1}) := by
      ext ⟨x, y⟩
      simp only [RelX, mem_ofPred_eq, mem_union, mem_inter_iff, mem_Icc]
      constructor
      · rintro (h | h | ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨⟨⟨h1, h2.le⟩, h3⟩, h2⟩
      · rintro ((h | h) | ⟨⟨⟨h1, _⟩, h3⟩, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, h3⟩)
    rw [e]
    have c1 : IsClosed {q : ℝ × ℝ | q.1 = q.2} := isClosed_eq continuous_fst continuous_snd
    have c2 : IsClosed {q : ℝ × ℝ | (q.1 ∈ Icc (0:ℝ) 1 ∨ q.1 = 2) ∧ (q.2 = 10 ∨ q.2 = 11)} := by
      apply IsClosed.inter
      · exact (isClosed_Icc.preimage continuous_fst).union (isClosed_eq continuous_fst continuous_const)
      · exact (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)
    have c3 : IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0:ℝ) 1 ∧ q.2 = 2} :=
      (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
    have o4 : IsOpen {q : ℝ × ℝ | q.1 < 1} := isOpen_lt continuous_fst continuous_const
    exact (c1.isGδ.union c2.isGδ).union (c3.isGδ.inter o4.isGδ)
  · exact Continuous.subtype_mk (continuous_id.prodMk continuous_id) _
  · apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).snd
  · refine ⟨10, 11, 2, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩),
      Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩), ?_, ?_⟩
    · -- residual
      let σ : OMA.S_mo_110580.Cones RelX 10 11 → ℝ := fun q => q.val.1.val.1
      have hσ : Continuous σ :=
        continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      have hsrc : ∀ q : OMA.S_mo_110580.Cones RelX 10 11,
          (σ q ∈ Icc (0:ℝ) 1 ∨ σ q = 2) := by
        intro q
        obtain ⟨⟨⟨⟨x1, y1⟩, h1⟩, ⟨⟨x2, y2⟩, h2⟩⟩, hs, ha, hb⟩ := q
        simp only at hs ha hb
        subst ha hb hs
        show x1 ∈ Icc (0:ℝ) 1 ∨ x1 = 2
        simp only at h1 h2
        rcases h1 with h | ⟨h, _⟩ | ⟨_, h⟩
        · subst h
          rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
          · norm_num at h
          · rcases h with ⟨_, h⟩ | h <;> norm_num at h
          · norm_num at h
        · exact h
        · norm_num at h
      let S : Set (OMA.S_mo_110580.Cones RelX 10 11) := σ ⁻¹' {1}ᶜ
      have hSo : IsOpen S := isOpen_compl_singleton.preimage hσ
      have hSR : ∀ q ∈ S, RelX q.val.1.val.1 2 := by
        intro q hq
        have hq' : σ q ≠ 1 := hq
        rcases hsrc q with ⟨h0, h1⟩ | h
        · exact Or.inr (Or.inr ⟨⟨h0, lt_of_le_of_ne h1 hq'⟩, rfl⟩)
        · exact Or.inl h
      -- the map from [0,1]
      let ψ : Icc (0:ℝ) 1 → OMA.S_mo_110580.Cones RelX 10 11 := fun x =>
        ⟨(⟨(x.1, 10), Or.inr (Or.inl ⟨Or.inl x.2, Or.inl rfl⟩)⟩,
          ⟨(x.1, 11), Or.inr (Or.inl ⟨Or.inl x.2, Or.inr rfl⟩)⟩), rfl, rfl, rfl⟩
      have hψ : Continuous ψ := by
        apply Continuous.subtype_mk
        apply Continuous.prodMk
        · exact Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
        · exact Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
      have hSd : Dense S := by
        intro q
        by_cases hq : σ q = 1
        · -- q = ψ 1
          have hq1 : q = ψ ⟨1, by norm_num⟩ := by
            obtain ⟨⟨⟨⟨x1, y1⟩, h1⟩, ⟨⟨x2, y2⟩, h2⟩⟩, hs, ha, hb⟩ := q
            simp only at hs ha hb
            subst ha hb hs
            have : x1 = 1 := hq
            subst this
            rfl
          rw [hq1]
          let xs : ℕ → Icc (0:ℝ) 1 := fun n => ⟨1 - 1 / ((n:ℝ) + 2), by
            constructor
            · rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
            · have : 0 ≤ 1 / ((n:ℝ) + 2) := by positivity
              linarith⟩
          have hxs : Tendsto xs atTop (𝓝 ⟨1, by norm_num⟩) := by
            rw [tendsto_subtype_rng]
            have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
              have h3 : Tendsto (fun n : ℕ => ((n:ℝ) + 2)) atTop atTop :=
                tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
              have h4 := h3.inv_tendsto_atTop
              refine h4.congr (fun n => ?_)
              simp [one_div]
            have := (tendsto_const_nhds (x := (1:ℝ))).sub h0
            rw [sub_zero] at this
            exact this
          apply mem_closure_of_tendsto ((hψ.tendsto _).comp hxs)
          refine Eventually.of_forall (fun n => ?_)
          show σ (ψ (xs n)) ≠ 1
          show 1 - 1 / ((n:ℝ) + 2) ≠ 1
          have : 0 < 1 / ((n:ℝ) + 2) := by positivity
          linarith
        · exact subset_closure hq
      have hres : S ∈ residual (OMA.S_mo_110580.Cones RelX 10 11) := residual_of_dense_open hSo hSd
      exact Filter.mem_of_superset hres hSR
    · rintro ⟨t, ht10, ht11, hmax⟩
      have hR1 : RelX 1 10 := Or.inr (Or.inl ⟨Or.inl ⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩)
      have hR1' : RelX 1 11 := Or.inr (Or.inl ⟨Or.inl ⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩)
      have hR2 : RelX 2 10 := Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
      have hR2' : RelX 2 11 := Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩)
      have h1 := hmax 1 hR1 hR1'
      have h2 := hmax 2 hR2 hR2'
      rcases ht10 with rfl | ⟨htI, _⟩ | ⟨_, h⟩
      · rcases ht11 with h | ⟨h, _⟩ | ⟨⟨_, h⟩, _⟩
        · norm_num at h
        · rcases h with ⟨_, h⟩ | h <;> norm_num at h
        · norm_num at h
      · rcases h2 with h | ⟨_, h⟩ | ⟨h, _⟩
        · subst h; rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
          · norm_num at h
          · rcases h with h | h <;> norm_num at h
          · norm_num at h
        · rcases htI with ⟨_, h'⟩ | h' <;> rcases h with h | h <;> subst h <;> norm_num at h'
        · norm_num at h
      · norm_num at h
