import OMAStatements.S_arxiv_2611_23279
import Mathlib

open Set OMA.S_arxiv_2611_23279

namespace OMA.ar2611

theorem smono {a b u v : ℝ} {f f' : ℝ → ℝ} (hsub : Icc u v ⊆ Icc a b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hpos : ∀ x ∈ Ioo u v, 0 < f' x) : StrictMonoOn f (Icc u v) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc u v)
    (fun x hx => ((hd x (hsub hx)).continuousWithinAt).mono hsub) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (hd x (hsub (Ioo_subset_Icc_self hx))).mono (Ioo_subset_Icc_self.trans hsub)
  · rw [interior_Icc] at hx; exact hpos x hx

theorem santi {a b u v : ℝ} {f f' : ℝ → ℝ} (hsub : Icc u v ⊆ Icc a b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hneg : ∀ x ∈ Ioo u v, f' x < 0) : StrictAntiOn f (Icc u v) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc u v)
    (fun x hx => ((hd x (hsub hx)).continuousWithinAt).mono hsub) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (hd x (hsub (Ioo_subset_Icc_self hx))).mono (Ioo_subset_Icc_self.trans hsub)
  · rw [interior_Icc] at hx; exact hneg x hx

end OMA.ar2611

open OMA.ar2611 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23279.main := by
  intro sm sp cL cR hs hc g gs gss gc hcont hgs hgss hgc T1 T2 T3 T4
  -- critical point for each c
  have crit : ∀ c ∈ Icc cL cR, ∃ s ∈ Ioo sm sp, gs s c = 0 ∧
      IsMaxOn (fun t => g t c) (Icc sm sp) s ∧ ∀ t ∈ Icc sm sp, gs t c = 0 → t = s := by
    intro c hcJ
    have hanti : StrictAntiOn (fun t => gs t c) (Icc sm sp) :=
      santi subset_rfl (fun x hx => hgss x hx c hcJ) (fun x hx => T1 x (Ioo_subset_Icc_self hx) c hcJ)
    have hcon : ContinuousOn (fun t => gs t c) (Icc sm sp) :=
      fun x hx => (hgss x hx c hcJ).continuousWithinAt
    obtain ⟨s, hsI, hs0⟩ := intermediate_value_Ioo' hs.le hcon ⟨(T2 c hcJ).2, (T2 c hcJ).1⟩
    have hsI' := Ioo_subset_Icc_self hsI
    refine ⟨s, hsI, hs0, fun t ht => ?_, fun t ht h0 => ?_⟩
    · show g t c ≤ g s c
      rcases le_total t s with hts | hts
      · have hm : StrictMonoOn (fun t => g t c) (Icc sm s) :=
          smono (Icc_subset_Icc le_rfl hsI'.2) (fun x hx => hgs x hx c hcJ)
            (fun x hx => by
              have := hanti ⟨hx.1.le, hx.2.le.trans hsI'.2⟩ hsI' hx.2
              simp only at this; linarith)
        exact hm.monotoneOn ⟨ht.1, hts⟩ ⟨hsI'.1, le_rfl⟩ hts
      · have hm : StrictAntiOn (fun t => g t c) (Icc s sp) :=
          santi (Icc_subset_Icc hsI'.1 le_rfl) (fun x hx => hgs x hx c hcJ)
            (fun x hx => by
              have := hanti hsI' ⟨hsI'.1.trans hx.1.le, hx.2.le⟩ hx.1
              simp only at this; linarith)
        exact hm.antitoneOn ⟨le_rfl, hsI'.2⟩ ⟨hts, ht.2⟩ hts
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hanti ht hsI' hlt; simp only at this; linarith
      · have := hanti hsI' ht hlt; simp only at this; linarith
  choose! sc hscI hsc0 hscmax hscuniq using crit
  have hG : ∀ c ∈ Icc cL cR, G g sm sp c = g (sc c) c := by
    intro c hcJ
    refine (IsGreatest.csSup_eq ⟨⟨sc c, Ioo_subset_Icc_self (hscI c hcJ), rfl⟩, ?_⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact isMaxOn_iff.mp (hscmax c hcJ) _ ht
  -- strict monotonicity of G
  have gmono : ∀ s ∈ Icc sm sp, StrictMonoOn (fun u => g s u) (Icc cL cR) := fun s hsI =>
    smono subset_rfl (fun x hx => hgc s hsI x hx) (fun x hx => T4 s hsI x (Ioo_subset_Icc_self hx))
  have Gmono : StrictMonoOn (G g sm sp) (Icc cL cR) := by
    intro c hcJ c' hcJ' hlt
    rw [hG c hcJ, hG c' hcJ']
    have h1 := gmono (sc c) (Ioo_subset_Icc_self (hscI c hcJ)) hcJ hcJ' hlt
    have h2 := isMaxOn_iff.mp (hscmax c' hcJ') _ (Ioo_subset_Icc_self (hscI c hcJ))
    simp only at h1 h2
    linarith
  -- continuity of G
  have Gcont : ContinuousOn (G g sm sp) (Icc cL cR) := by
    let gt : ℝ → ℝ → ℝ := fun c s => g (projIcc sm sp hs.le s) (projIcc cL cR hc.le c)
    have hgt : Continuous (Function.uncurry gt) := by
      have : Continuous (fun p : ℝ × ℝ => ((projIcc sm sp hs.le p.2 : ℝ), (projIcc cL cR hc.le p.1 : ℝ))) :=
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
      refine hcont.comp_continuous this (fun p => ⟨Subtype.prop _, Subtype.prop _⟩)
    have hsup := IsCompact.continuous_sSup (f := gt) (isCompact_Icc (a := sm) (b := sp)) hgt
    refine hsup.continuousOn.congr (fun c hcJ => ?_)
    show sSup ((fun s => g s c) '' Icc sm sp) = sSup ((fun s => gt c s) '' Icc sm sp)
    congr 1
    refine image_congr (fun s hsI => ?_)
    simp only [gt, projIcc_of_mem _ hsI, projIcc_of_mem _ hcJ]
  -- zero of G
  have hGL : G g sm sp cL < 0 := by
    rw [hG cL (left_mem_Icc.mpr hc.le)]
    exact T3.1 _ (Ioo_subset_Icc_self (hscI cL (left_mem_Icc.mpr hc.le)))
  have hGR : 0 < G g sm sp cR := by
    obtain ⟨s0, hs0I, hs0⟩ := T3.2
    rw [hG cR (right_mem_Icc.mpr hc.le)]
    exact lt_of_lt_of_le hs0 (isMaxOn_iff.mp (hscmax cR (right_mem_Icc.mpr hc.le)) _ hs0I)
  obtain ⟨c0, hc0I, hc00⟩ := intermediate_value_Ioo hc.le Gcont ⟨hGL, hGR⟩
  have hc0J := Ioo_subset_Icc_self hc0I
  have Guniq : ∀ c' ∈ Icc cL cR, G g sm sp c' = 0 → c' = c0 := by
    intro c' hc' h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Gmono hc' hc0J hlt; linarith
    · have := Gmono hc0J hc' hlt; linarith
  refine ⟨fun c hcJ => ⟨sc c, hscI c hcJ, hsc0 c hcJ, hscmax c hcJ, hscuniq c hcJ⟩, Gcont, Gmono,
    ⟨c0, hc0I, hc00, Guniq⟩, ⟨sc c0, hscI c0 hc0J, c0, hc0I, hc00, ?_, hsc0 c0 hc0J,
      T1 _ (Ioo_subset_Icc_self (hscI c0 hc0J)) _ hc0J, T4 _ (Ioo_subset_Icc_self (hscI c0 hc0J)) _ hc0J,
      fun s' hs' c' hc' h0 hd0 => ?_⟩⟩
  · rw [← hG c0 hc0J, hc00]
  · have hs'eq := hscuniq c' hc' s' hs' hd0
    have hGc' : G g sm sp c' = 0 := by rw [hG c' hc', ← hs'eq, h0]
    have hcc := Guniq c' hc' hGc'
    subst hcc
    exact ⟨hs'eq, rfl⟩
