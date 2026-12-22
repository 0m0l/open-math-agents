import OMAStatements.S_mo_172965
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_172965
open Set Filter Topology

theorem no_semi {M I : Type} (C : I → ℝ → ℝ → M) (H : M → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (hC : ∀ i a y, 1 < y → C i (a + w i) y = C i a y ∧ H (C i a y) = y)
    (g : ℝ → M) (hinj : Function.Injective g) (hg : Geodesic C H g) (t : ℝ)
    (ht : 2 < H (g t)) :
    (∀ d : ℝ, 0 ≤ d → H (g (t + d)) = H (g t) * Real.exp d) ∨
    (∀ d : ℝ, 0 ≤ d → H (g (t - d)) = H (g t) * Real.exp d) := by
  have hexp : ∀ d : ℝ, 0 ≤ d → 1 < H (g t) * Real.exp d := fun d hd => by
    have := Real.one_le_exp hd; nlinarith
  rcases hg t ht with ⟨i, a, h | h⟩ | ⟨i, c, R, τ, hR, hτ, hcirc⟩
  · left; intro d hd; rw [h d hd]; exact (hC i a _ (hexp d hd)).2
  · right; intro d hd; rw [h d hd]; exact (hC i a _ (hexp d hd)).2
  · exfalso
    obtain ⟨hw0, hw1⟩ := hw i
    set u := w i / 2 with hu
    have hR2 : 4 < R ^ 2 := by nlinarith
    have hu2 : u ^ 2 ≤ 1 / 4 := by rw [hu]; nlinarith
    have h1 : 1 + u ^ 2 < R ^ 2 := by linarith
    have h2 : 1 + (-u) ^ 2 < R ^ 2 := by rw [neg_sq]; exact h1
    have hy : 1 < Real.sqrt (R ^ 2 - u ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have e1 := hcirc u h1
    have e2 := hcirc (-u) h2
    rw [neg_sq] at e2
    have hper := (hC i (c + -u) _ hy).1
    have hc : c + -u + w i = c + u := by rw [hu]; ring
    rw [hc] at hper
    have : g (τ u) = g (τ (-u)) := by rw [e1, e2, hper]
    have := hτ (hinj this)
    have : u = 0 := by linarith
    rw [hu] at this; linarith

theorem dist_bound {α β h d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hh : α ≤ h)
    (hb : h * Real.exp d ≤ β) : d ≤ β / α := by
  have h1 := Real.add_one_le_exp d
  have h2 : 0 < Real.exp d := Real.exp_pos d
  rw [le_div_iff₀ hα]
  have : α * Real.exp d ≤ h * Real.exp d := mul_le_mul_of_nonneg_right hh h2.le
  nlinarith

theorem high_compact {M I : Type} [TopologicalSpace M] (C : I → ℝ → ℝ → M) (H : M → ℝ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (hC : ∀ i a y, 1 < y → C i (a + w i) y = C i a y ∧ H (C i a y) = y)
    (g : ℝ → M) (hgc : Continuous g) (hHc : Continuous H)
    (hinj : Function.Injective g) (hg : Geodesic C H g)
    (α β : ℝ) (hα : 2 < α) :
    IsCompact {t | H (g t) ∈ Icc α β} := by
  set S := {t | H (g t) ∈ Icc α β} with hS
  have hcl : IsClosed S := isClosed_Icc.preimage (hHc.comp hgc)
  have hα0 : 0 < α := by linarith
  set K := β / α with hK
  have hdir : ∀ t ∈ S, (∀ d : ℝ, 0 ≤ d → H (g (t + d)) = H (g t) * Real.exp d) ∨
      (∀ d : ℝ, 0 ≤ d → H (g (t - d)) = H (g t) * Real.exp d) := fun t ht =>
    no_semi C H w hw hC g hinj hg t (by have := ht.1; linarith)
  have F1 : ∀ t ∈ S, (∀ d : ℝ, 0 ≤ d → H (g (t + d)) = H (g t) * Real.exp d) →
      ∀ t' ∈ S, t ≤ t' → t' ≤ t + K := by
    intro t ht hf t' ht' hle
    have hd : 0 ≤ t' - t := by linarith
    have e := hf (t' - t) hd
    rw [show t + (t' - t) = t' by ring] at e
    have := dist_bound (β := β) hα0 hd ht.1 (by rw [← e]; exact ht'.2)
    linarith
  have F2 : ∀ t ∈ S, (∀ d : ℝ, 0 ≤ d → H (g (t - d)) = H (g t) * Real.exp d) →
      ∀ t' ∈ S, t' ≤ t → t ≤ t' + K := by
    intro t ht hf t' ht' hle
    have hd : 0 ≤ t - t' := by linarith
    have e := hf (t - t') hd
    rw [show t - (t - t') = t' by ring] at e
    have := dist_bound (β := β) hα0 hd ht.1 (by rw [← e]; exact ht'.2)
    linarith
  -- upper bound
  have hup : ∃ B, ∀ t ∈ S, t ≤ B := by
    by_cases h : ∃ t1 ∈ S, ∀ d : ℝ, 0 ≤ d → H (g (t1 + d)) = H (g t1) * Real.exp d
    · obtain ⟨t1, ht1, hf⟩ := h
      refine ⟨t1 + K, fun t ht => ?_⟩
      by_cases hle : t1 ≤ t
      · exact F1 t1 ht1 hf t ht hle
      · have : 0 ≤ K := by
          have := ht1.1; have := ht1.2
          exact div_nonneg (by linarith) hα0.le
        linarith
    · push Not at h
      by_cases hSn : S.Nonempty
      · obtain ⟨t0, ht0⟩ := hSn
        refine ⟨t0 + K, fun t ht => ?_⟩
        have hb : ∀ d : ℝ, 0 ≤ d → H (g (t - d)) = H (g t) * Real.exp d := by
          rcases hdir t ht with hf | hb
          · obtain ⟨d, hd, hne⟩ := h t ht; exact absurd (hf d hd) hne
          · exact hb
        by_cases hle : t ≤ t0
        · have : 0 ≤ K := by
            have := ht0.1; have := ht0.2
            exact div_nonneg (by linarith) hα0.le
          linarith
        · exact F2 t ht hb t0 ht0 (by linarith)
      · refine ⟨0, fun t ht => absurd ⟨t, ht⟩ hSn⟩
  have hlo : ∃ B, ∀ t ∈ S, B ≤ t := by
    by_cases h : ∃ t1 ∈ S, ∀ d : ℝ, 0 ≤ d → H (g (t1 - d)) = H (g t1) * Real.exp d
    · obtain ⟨t1, ht1, hb⟩ := h
      refine ⟨t1 - K, fun t ht => ?_⟩
      by_cases hle : t ≤ t1
      · have := F2 t1 ht1 hb t ht hle; linarith
      · have : 0 ≤ K := by
          have := ht1.1; have := ht1.2
          exact div_nonneg (by linarith) hα0.le
        linarith
    · push Not at h
      by_cases hSn : S.Nonempty
      · obtain ⟨t0, ht0⟩ := hSn
        refine ⟨t0 - K, fun t ht => ?_⟩
        have hf : ∀ d : ℝ, 0 ≤ d → H (g (t + d)) = H (g t) * Real.exp d := by
          rcases hdir t ht with hf | hb
          · exact hf
          · obtain ⟨d, hd, hne⟩ := h t ht; exact absurd (hb d hd) hne
        by_cases hle : t0 ≤ t
        · have : 0 ≤ K := by
            have := ht0.1; have := ht0.2
            exact div_nonneg (by linarith) hα0.le
          linarith
        · have := F1 t ht hf t0 ht0 (by linarith); linarith
      · refine ⟨0, fun t ht => absurd ⟨t, ht⟩ hSn⟩
  obtain ⟨B1, hB1⟩ := hup
  obtain ⟨B0, hB0⟩ := hlo
  exact (isCompact_Icc (a := B0) (b := B1)).of_isClosed_subset hcl
    (fun t ht => ⟨hB0 t ht, hB1 t ht⟩)

theorem low_everywhere (M X I : Type) [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (F : Flow ℝ X) (p : X → M) (H : M → ℝ) (C : I → ℝ → ℝ → M) (w : I → ℝ)
    (hp : Continuous p) (hHc : Continuous H)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (hC : ∀ i a y, 1 < y → C i (a + w i) y = C i a y ∧ H (C i a y) = y)
    (hinj : ∀ x, Function.Injective (fun t => p (F t x)))
    (hgeo : ∀ x, Geodesic C H (fun t => p (F t x)))
    (hdense : ∀ x y, p y ∈ closure (range (fun t => p (F t x))))
    (hmiss : ∀ x, ∃ y, p x ∉ range (fun t => p (F t y))) (x : X) : H (p x) ≤ 2 := by
  by_contra hx
  push Not at hx
  obtain ⟨y, hy⟩ := hmiss x
  set g : ℝ → M := fun t => p (F t y) with hgdef
  have hgc : Continuous g := hp.comp (F.continuous continuous_id continuous_const)
  set h := H (p x)
  have hα : 2 < (2 + h) / 2 := by linarith
  have hK := high_compact C H w hw hC g hgc hHc (hinj y) (hgeo y) ((2 + h) / 2) (h + 1) hα
  have hKc : IsClosed (g '' {t | H (g t) ∈ Icc ((2 + h) / 2) (h + 1)}) :=
    (hK.image hgc).isClosed
  set U : Set M := H ⁻¹' Ioo ((2 + h) / 2) (h + 1)
  have hU : IsOpen U := isOpen_Ioo.preimage hHc
  have hxU : p x ∈ U := ⟨by linarith, by linarith⟩
  have h1 : p x ∈ closure (U ∩ range g) := hU.inter_closure ⟨hxU, hdense y x⟩
  have h2 : U ∩ range g ⊆ g '' {t | H (g t) ∈ Icc ((2 + h) / 2) (h + 1)} := by
    rintro _ ⟨hu, t, rfl⟩
    exact ⟨t, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have h3 := closure_minimal h2 hKc h1
  obtain ⟨t, _, ht⟩ := h3
  exact hy ⟨t, ht⟩

theorem tails (M X : Type) [TopologicalSpace M] [TopologicalSpace X] [CompactSpace X]
    (F : Flow ℝ X) (p : X → M) (hp : Continuous p)
    (hdense : ∀ x y, p y ∈ closure (range (fun t => p (F t x)))) (x y : X) (b : ℝ) :
    p y ∈ closure ((fun t => p (F t x)) '' Ici b) ∧
    p y ∈ closure ((fun t => p (F t x)) '' Iic b) := by
  have hcs : ∀ s : ℝ, Continuous (fun u => p (F s u)) := fun s =>
    hp.comp (F.continuous continuous_const continuous_id)
  constructor
  · obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun t => F t x) atTop)
    have hsub : range (fun t => p (F t z)) ⊆ closure ((fun t => p (F t x)) '' Ici b) := by
      rintro _ ⟨s, rfl⟩
      have hzs : z ∈ closure ((fun t => F t x) '' Ici (b - s)) :=
        hz.mem_closure_of_mem _ (image_mem_map (Ici_mem_atTop _))
      refine map_mem_closure (f := fun u => p (F s u)) (hcs s) hzs ?_
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨s + t, ?_, ?_⟩
      · simp only [mem_Ici] at ht ⊢; linarith
      · simp only [Flow.map_add]
    exact closure_minimal hsub isClosed_closure (hdense z y)
  · obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun t => F t x) atBot)
    have hsub : range (fun t => p (F t z)) ⊆ closure ((fun t => p (F t x)) '' Iic b) := by
      rintro _ ⟨s, rfl⟩
      have hzs : z ∈ closure ((fun t => F t x) '' Iic (b - s)) :=
        hz.mem_closure_of_mem _ (image_mem_map (Iic_mem_atBot _))
      refine map_mem_closure (f := fun u => p (F s u)) (hcs s) hzs ?_
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨s + t, ?_, ?_⟩
      · simp only [mem_Iic] at ht ⊢; linarith
      · simp only [Flow.map_add]
    exact closure_minimal hsub isClosed_closure (hdense z y)

end OMA.S_mo_172965

open OMA.S_mo_172965 in
theorem OMA.solution : type_of% @OMA.S_mo_172965.main := by
  intro M X I _ _ _ F p H C w hp hHc hK hw hC hinj hgeo hdense hmiss
  have hlow := low_everywhere M X I F p H C w hp hHc hw hC hinj hgeo hdense hmiss
  refine ⟨hlow, ?_⟩
  have huniv : {x | H (p x) ≤ 2} = Set.univ := Set.eq_univ_of_forall hlow
  rw [huniv] at hK
  have : CompactSpace X := isCompact_univ_iff.mp hK
  exact tails M X F p hp hdense
