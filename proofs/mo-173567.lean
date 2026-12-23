import OMAStatements.S_mo_173567

open OMA.S_mo_173567
open Set Filter Topology

namespace OMA.P_mo_173567

lemma splice (f u v : ℝ → ℝ) (c t : ℝ) (hm : u c = v c)
    (hu : t ≤ c → HasDerivAt u (f (u t)) t)
    (hv : c ≤ t → HasDerivAt v (f (v t)) t) :
    HasDerivAt (fun s => if s ≤ c then u s else v s)
      (f (if t ≤ c then u t else v t)) t := by
  rcases lt_trichotomy t c with ht | ht | ht
  · simp only [if_pos ht.le]
    apply (hu ht.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact if_pos (le_of_lt (show s < c from hs))
  · subst t
    simp only [le_refl, if_true]
    have h₁ := (hu le_rfl).hasDerivWithinAt (s := Iic c)
    have h₂ := (hv le_rfl).hasDerivWithinAt (s := Ici c)
    rw [← hm] at h₂
    have h₁' : HasDerivWithinAt (fun s => if s ≤ c then u s else v s)
        (f (u c)) (Iic c) c :=
      h₁.congr_of_mem (fun s hs => if_pos (show s ≤ c from hs)) (by simp)
    have h₂' : HasDerivWithinAt (fun s => if s ≤ c then u s else v s)
        (f (u c)) (Ici c) c := by
      apply h₂.congr_of_mem _ (by simp)
      intro s hs
      rcases eq_or_lt_of_le (show c ≤ s from hs) with he | hl
      · subst s
        simpa using hm
      · exact if_neg (not_le_of_gt hl)
    have hh := h₁'.union h₂'
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  · simp only [if_neg (not_le_of_gt ht)]
    apply (hv ht.le).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact if_neg (not_le_of_gt (show c < s from hs))

lemma shift (f v : ℝ → ℝ) (c t : ℝ)
    (h : HasDerivAt v (f (v (t-c))) (t-c)) :
    HasDerivAt (fun s => v (s-c)) (f (v (t-c))) t := by
  simpa [Function.comp_def] using h.comp t ((hasDerivAt_id' t).sub_const c)

end OMA.P_mo_173567

open OMA.P_mo_173567

theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  intro f hf H
  have hn : ¬ InFlowDomain f 0 2 := by
    rw [H]
    norm_num
  have hn' : ¬ InFlowDomain f 0 (-2) := by
    rw [H]
    norm_num
  obtain ⟨a,b,ha,hb,_,_,u,hu,hd⟩ := (H 0 0).mpr (by norm_num)
  have hle : ∀ c ∈ Ioo a b, u c ≤ 0 := by
    intro c hc
    by_contra! hp
    rcases le_or_gt 0 c with hc₀ | hc₀
    · obtain ⟨p,q,hp₀,hq₀,hp₂,hq₂,v,hv,hvd⟩ :=
        (H (u c) 2).mpr (Or.inl hp)
      apply hn
      refine ⟨a,c+q,ha,by linarith,by linarith,by linarith,
        (fun s => if s ≤ c then u s else v (s-c)), ?_, ?_⟩
      · simpa [hc₀] using hu
      · intro t ht
        apply splice f u (fun s => v (s-c)) c t
        · simpa using hv.symm
        · intro ht'
          apply hd
          exact ⟨ht.1, lt_of_le_of_lt ht' hc.2⟩
        · intro ht'
          apply shift
          apply hvd
          exact ⟨by linarith, by have := ht.2; linarith⟩
    · obtain ⟨p,q,hp₀,hq₀,hp₂,hq₂,v,hv,hvd⟩ :=
        (H (u c) (-2)).mpr (Or.inl hp)
      apply hn'
      refine ⟨c+p,b,by linarith,hb,by linarith,by linarith,
        (fun s => if s ≤ c then v (s-c) else u s), ?_, ?_⟩
      · simpa [not_le_of_gt hc₀] using hu
      · intro t ht
        apply splice f (fun s => v (s-c)) u c t
        · simpa using hv
        · intro ht'
          apply shift
          apply hvd
          exact ⟨by have := ht.1; linarith, by linarith⟩
        · intro ht'
          apply hd
          exact ⟨lt_of_lt_of_le hc.1 ht', ht.2⟩
  have hmax : IsLocalMax u 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), u t ≤ u 0
    rw [hu]
    filter_upwards [Ioo_mem_nhds ha hb] with t ht using hle t ht
  have hf₀ : f 0 = 0 := by
    have hh := hmax.hasDerivAt_eq_zero (hd 0 ⟨ha,hb⟩)
    simpa [hu] using hh
  apply hn
  refine ⟨-3,3,by norm_num,by norm_num,by norm_num,by norm_num,fun _ => 0,rfl,?_⟩
  intro s hs
  simpa [hf₀] using (hasDerivAt_const s (0 : ℝ))
