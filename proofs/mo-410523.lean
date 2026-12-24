import OMAStatements.S_mo_410523
import Mathlib

namespace OMA_H_S
open OMA.S_mo_410523 Filter Topology

lemma mem_bd (x : ℝ) : x ∈ bdSet ↔ x = 0 ∨ ∃ n : ℕ, (1:ℝ)/((n:ℝ)+1) = x := by
  simp [bdSet]

lemma closed_bd : IsClosed bdSet := by
  have h : IsCompact (insert (0:ℝ) (Set.range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
  exact h.isClosed

lemma not_disc : ¬ DiscreteTopology bdSet := by
  intro h
  have h0 : (0:ℝ) ∈ bdSet := (mem_bd _).2 (Or.inl rfl)
  have hm : ∀ n : ℕ, (1:ℝ)/((n:ℝ)+1) ∈ bdSet := fun n => (mem_bd _).2 (Or.inr ⟨n, rfl⟩)
  have ht : Tendsto (fun n : ℕ => (⟨_, hm n⟩ : bdSet)) atTop (𝓝 ⟨0, h0⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  rw [nhds_discrete, tendsto_pure] at ht
  obtain ⟨n, hn⟩ := ht.exists
  have : (1:ℝ)/((n:ℝ)+1) = 0 := congrArg Subtype.val hn
  have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  linarith

lemma iso (x : ℝ) (hx : x ∈ bdSet) (h0 : 0 < x) : ∀ᶠ y in 𝓝 x, y ∈ bdSet → y = x := by
  have hc : IsClosed (bdSet \ {x}) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      rcases (mem_bd _).1 hx with h | ⟨n, hn⟩
      · linarith
      have h1 : ∀ᶠ z in 𝓝 y, (1:ℝ)/((n:ℝ)+2) < z := by
        apply lt_mem_nhds
        rw [← hn]; apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
      have h2 : ∀ᶠ z in 𝓝 y, ∀ m ∈ Finset.range (n+1), (1:ℝ)/((m:ℝ)+1) ≠ y → z ≠ (1:ℝ)/((m:ℝ)+1) := by
        rw [eventually_all_finset]
        intro m _
        by_cases hm : (1:ℝ)/((m:ℝ)+1) = y
        · exact Eventually.of_forall fun z h => absurd hm h
        · exact (eventually_ne_nhds (Ne.symm hm)).mono fun z h _ => h
      filter_upwards [h1, h2] with z z1 z2
      rintro ⟨zb, zne⟩
      rcases (mem_bd _).1 zb with h | ⟨m, hm⟩
      · have : (0:ℝ) < 1/((n:ℝ)+2) := by positivity
        linarith
      · have hmn : m < n+1 := by
          by_contra hc
          have : (1:ℝ)/((m:ℝ)+1) ≤ 1/((n:ℝ)+2) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : ((n+1 : ℕ):ℝ) ≤ m := by exact_mod_cast (not_lt.1 hc)
            push_cast at this; linarith
          linarith
        exact z2 m (Finset.mem_range.2 hmn) (by rw [hm]; exact zne) hm.symm
    · have h1 : ∀ᶠ z in 𝓝 y, z ∈ bdSetᶜ ∨ z = x → z ∈ (bdSet \ {x})ᶜ := 
        Eventually.of_forall fun z h hz => h.elim (fun a => a hz.1) (fun a => hz.2 a)
      have h2 : y ∈ bdSetᶜ := fun h => hy ⟨h, hyx⟩
      filter_upwards [closed_bd.isOpen_compl.mem_nhds h2] with z hz hz'
      exact hz hz'.1
  have : x ∈ (bdSet \ {x})ᶜ := fun h => h.2 rfl
  filter_upwards [hc.isOpen_compl.mem_nhds this] with y hy hyb
  by_contra hne
  exact hy ⟨hyb, hne⟩

lemma strip_eq : stripOpen = Complex.im ⁻¹' Set.Ioo 0 1 := rfl

lemma closure_strip : stripClosed ⊆ closure stripOpen := by
  rw [strip_eq, Complex.closure_preimage_im, closure_Ioo (zero_ne_one)]
  exact fun z hz => hz

end OMA_H_S

open OMA.S_mo_410523 Filter Topology OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_410523.main := by
  refine ⟨⟨?_, closed_bd, not_disc, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    rcases (mem_bd _).1 hx with h | ⟨n, hn⟩
    · rw [h]; simp
    · rw [← hn]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    rw [isOpen_iff_mem_nhds]
    rintro y rfl
    refine (mem_nhds_subtype _ _ _).2 ⟨_, iso x hx.1 hx.2.1, fun z hz => ?_⟩
    exact Subtype.ext (hz z.2.1)
  · intro Z
    refine ⟨?_, ?_, ?_⟩
    · exact (isClosed_eq continuous_fst continuous_const).inter (closed_bd.preimage continuous_snd)
    · intro h
      apply not_disc
      let f : bdSet → Z := fun x => ⟨(0, x.1), rfl, x.2⟩
      have hf : Continuous f := Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
      exact DiscreteTopology.of_continuous_injective hf (fun a b hab => Subtype.ext (congrArg (fun p : Z => p.1.2) hab))
    · rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨⟨a, x⟩, h⟩
      have ha : a = 0 := h.1.1
      have hx : x ∈ bdSet := h.1.2
      have hx0 : 0 < x := h.2.1
      rw [isOpen_iff_mem_nhds]
      rintro y rfl
      refine (mem_nhds_subtype _ _ _).2 ⟨_, (continuous_snd.tendsto (a, x)).eventually (iso x hx hx0), fun z hz => ?_⟩
      apply Subtype.ext
      exact Prod.ext (z.2.1.1.trans ha.symm) (hz z.2.1.2)
  · have J : Jstd = !![0,-1;1,0] := rfl
    rw [J]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have J : Jstd = !![0,-1;1,0] := rfl
    rw [J]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro v w; simp [sympForm, Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · intro a b; simp [normSq2, sympForm, Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have e0 : a 0 = b 1 := by linarith
    have e1 : a 1 = -b 0 := by linarith
    refine ⟨e0, e1, ?_⟩
    simp only [normSq2, sympForm, e0, e1]; ring
  · rintro u v cu cv du dv ⟨z0, hz0, hf⟩ z hz
    have ho : IsOpen stripOpen := by rw [strip_eq]; exact isOpen_Ioo.preimage Complex.continuous_im
    have hp : IsPreconnected stripOpen := by
      have : Convex ℝ stripOpen := by
        rw [strip_eq]; exact (convex_Ioo (0:ℝ) 1).linear_preimage Complex.imLm
      exact this.isPreconnected
    have he : Set.EqOn u v stripOpen :=
      (du.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (dv.analyticOnNhd ho) hp hz0 hf
    have hs : stripOpen ⊆ stripClosed := fun w hw => ⟨hw.1.le, hw.2.le⟩
    exact he.of_subset_closure cu cv hs closure_strip hz
  · rintro Ω u v ho hp hs du dv ⟨z0, hz0, hf⟩ z hz
    exact (du.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (dv.analyticOnNhd ho) hp (hs hz0) hf (hs hz)
  · intro p q z hp hq dps dpt dqs dqt h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Jstd, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have Dp := (hp.differentiableAt one_ne_zero).hasFDerivAt
    have Dq := (hq.differentiableAt one_ne_zero).hasFDerivAt
    set P := fderiv ℝ p (z.re, z.im) with hP
    set Q := fderiv ℝ q (z.re, z.im) with hQ
    have l1 : HasDerivAt (fun s : ℝ => (s, z.im)) ((1:ℝ),(0:ℝ)) z.re :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have l2 : HasDerivAt (fun t : ℝ => (z.re, t)) ((0:ℝ),(1:ℝ)) z.im :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have a : dps = P (1,0) := (Dp.comp_hasDerivAt z.re l1).deriv
    have b : dpt = P (0,1) := (Dp.comp_hasDerivAt z.im l2).deriv
    have c : dqs = Q (1,0) := (Dq.comp_hasDerivAt z.re l1).deriv
    have d : dqt = Q (0,1) := (Dq.comp_hasDerivAt z.im l2).deriv
    let L : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
    have F := ((Complex.ofRealCLM.hasFDerivAt.comp z (Dp.comp z L.hasFDerivAt)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z (Dq.comp z L.hasFDerivAt)).mul_const Complex.I))
    have F' : HasFDerivAt (𝕜 := ℝ) (fun w : ℂ => (p (w.re, w.im) : ℂ) + (q (w.re, w.im) : ℂ) * Complex.I) _ z := F
    rw [differentiableAt_iff_restrictScalars ℝ F'.differentiableAt]
    refine ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((P (1,0) : ℂ) + (Q (1,0) : ℂ) * Complex.I), ?_⟩
    refine Eq.trans ?_ F'.fderiv.symm
    have key : ∀ (R : ℝ × ℝ →L[ℝ] ℝ) (w : ℂ), R (w.re, w.im) = w.re * R (1,0) + w.im * R (0,1) := by
      intro R w
      have : (w.re, w.im) = w.re • ((1:ℝ),(0:ℝ)) + w.im • ((0:ℝ),(1:ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul]; rfl
    apply ContinuousLinearMap.ext
    intro w
    have e1 : P (0,1) = - Q (1,0) := by rw [← b, ← c]; linarith
    have e2 : Q (0,1) = P (1,0) := by rw [← d, ← a]; linarith
    simp [L, key P w, key Q w, e1, e2]
    apply Complex.ext <;> simp <;> ring
