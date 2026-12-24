import OMAStatements.S_mo_488800

open OMA.S_mo_488800
open Set

namespace OMA.P_mo_488800

inductive Line where
  | base : ℝ → Line
  | tip : {r : ℝ // r ≠ 0} → Line

def proj : Line → ℝ
  | .base r => r
  | .tip r => r.val

instance : TopologicalSpace Line where
  IsOpen U := IsOpen (Line.base ⁻¹' U) ∧
    ∀ r : {r : ℝ // r ≠ 0}, Line.base r.val ∈ U → Line.tip r ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => trivial⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1, fun r h => ⟨hU.2 r h.1, hV.2 r h.2⟩⟩
  isOpen_sUnion S h := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (h U hU).1
    · intro r hr
      obtain ⟨U, hU, hr⟩ := mem_sUnion.mp hr
      exact mem_sUnion.mpr ⟨U, hU, (h U hU).2 r hr⟩

theorem base_cont : Continuous Line.base :=
  continuous_def.mpr fun _ hU => hU.1

theorem proj_cont : Continuous proj :=
  continuous_def.mpr fun _ hU => ⟨hU, fun _ h => h⟩

theorem open_tip (r : {r : ℝ // r ≠ 0}) : IsOpen ({Line.tip r} : Set Line) := by
  refine ⟨?_, ?_⟩
  · convert isOpen_empty (X := ℝ) using 1
    ext t
    simp
  · intro t ht
    simp at ht

theorem tip_eq {Y : Type} [TopologicalSpace Y] [T1Space Y] {U : Set Line}
    {f : Line → Y} (hf : ContinuousOn f U) {r : {r : ℝ // r ≠ 0}}
    (hU : IsOpen U) (hr : Line.base r.val ∈ U) :
    f (Line.tip r) = f (Line.base r.val) := by
  have hs : Specializes (Line.tip r) (Line.base r.val) :=
    specializes_iff_forall_open.mpr fun _ hV h => hV.2 r h
  exact (hs.map_of_continuousOn hf (hU.2 r hr) hr).eq

theorem interval_at {U : Set Line} (hU : IsOpen U) {r : ℝ}
    (hr : Line.base r ∈ U) :
    ∃ a b : ℝ, r ∈ Ioo a b ∧ proj ⁻¹' Ioo a b ⊆ U := by
  obtain ⟨a, b, hr, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.1.mem_nhds hr)
  refine ⟨a, b, hr, ?_⟩
  intro x hx
  cases x with
  | base t => exact h hx
  | tip t => exact hU.2 t (h hx)

theorem bits : WLLPO Line := by
  intro U hU a ha hu _ x hx
  have localBits : ∃ V : Set Line, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∀ n, a n y = a n x := by
    cases x with
    | tip r =>
      exact ⟨{Line.tip r}, open_tip r, mem_singleton _, singleton_subset_iff.mpr hx,
        by simp⟩
    | base r =>
      obtain ⟨l, u, hr, hsub⟩ := interval_at hU hx
      refine ⟨proj ⁻¹' Ioo l u, isOpen_Ioo.preimage proj_cont, hr, hsub, ?_⟩
      have hb (n : ℕ) : ContinuousOn (a n ∘ Line.base) (Ioo l u) :=
        (ha n).comp base_cont.continuousOn fun t ht => hsub (show proj (.base t) ∈ Ioo l u from ht)
      intro y hy n
      cases y with
      | base t => exact isPreconnected_Ioo.constant (hb n) (show t ∈ Ioo l u from hy) hr
      | tip t =>
        have ht : t.val ∈ Ioo l u := hy
        exact (tip_eq (ha n) hU (hsub (show proj (.base t.val) ∈ Ioo l u from ht))).trans
          (isPreconnected_Ioo.constant (hb n) ht hr)
  obtain ⟨V, hV, hxV, hsub, hconst⟩ := localBits
  refine ⟨V, hV, hxV, hsub, ?_⟩
  by_cases he : ∃ k, a (2*k) x = true
  · obtain ⟨k, hk⟩ := he
    right
    intro y hy n
    rw [hconst y hy]
    by_contra h
    have ht : a (2*n+1) x = true := by simpa using h
    have := hu x hx _ _ hk ht
    omega
  · left
    intro y hy n
    rw [hconst y hy]
    by_contra h
    exact he ⟨n, by simpa using h⟩

theorem variation : A Line := by
  intro U hU f hf hq x hx
  have loc : ∃ V : Set Line, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, f y = f x := by
    cases x with
    | tip r =>
      exact ⟨{Line.tip r}, open_tip r, mem_singleton _, singleton_subset_iff.mpr hx,
        by simp⟩
    | base r =>
      obtain ⟨l, u, hr, hsub⟩ := interval_at hU hx
      refine ⟨proj ⁻¹' Ioo l u, isOpen_Ioo.preimage proj_cont, hr, hsub, ?_⟩
      let g := f ∘ Line.base
      have hg : ContinuousOn g (Ioo l u) :=
        hf.comp base_cont.continuousOn fun t ht => hsub (show proj (.base t) ∈ Ioo l u from ht)
      have no_lt (s t : ℝ) (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) : ¬ g s < g t := by
        intro hlt
        obtain ⟨p, hp, hpt⟩ := exists_rat_btwn hlt
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hp
        obtain ⟨v, hv, hvp⟩ := isPreconnected_Ioo.intermediate_value hs ht hg
          (show (p : ℝ) ∈ Icc (g s) (g t) from ⟨hp.le, hpt.le⟩)
        obtain ⟨w, hw, hwq⟩ := isPreconnected_Ioo.intermediate_value hs ht hg
          (show (q : ℝ) ∈ Icc (g s) (g t) from ⟨hq₁.le, (hq₂.trans hpt).le⟩)
        have no_tip (z : ℝ) (hz : z ∈ Ioo l u) (k : ℚ) (hk : g z = k) : z = 0 := by
          by_contra hn
          let d := Line.tip ⟨z, hn⟩
          have hzU : Line.base z ∈ U := hsub (show proj (.base z) ∈ Ioo l u from hz)
          exact hq k {d} (open_tip ⟨z, hn⟩) (singleton_subset_iff.mpr (hU.2 _ hzU))
            ⟨d, mem_singleton _⟩ (by simpa [d] using (tip_eq hf hU (r := ⟨z, hn⟩) hzU).trans (show f (Line.base z) = k from hk))
        have hv0 := no_tip v hv p hvp
        have hw0 := no_tip w hw q hwq
        rw [hv0] at hvp
        rw [hw0] at hwq
        exact hq₂.ne (hwq.symm.trans hvp)
      have hc (t : ℝ) (ht : t ∈ Ioo l u) : g t = g r :=
        le_antisymm (le_of_not_gt (no_lt r t hr ht)) (le_of_not_gt (no_lt t r ht hr))
      intro y hy
      cases y with
      | base t => exact hc t hy
      | tip t =>
        have ht : t.val ∈ Ioo l u := hy
        exact (tip_eq hf hU (hsub (show proj (.base t.val) ∈ Ioo l u from ht))).trans (hc _ ht)
  obtain ⟨V, hV, hxV, hsub, hc⟩ := loc
  refine ⟨V, hV, hxV, hsub, ?_⟩
  rcases le_total (f x) 0 with h | h
  · exact Or.inl fun y hy => (hc y hy).le.trans h
  · exact Or.inr fun y hy => h.trans (hc y hy).ge

theorem fails : ¬ B Line := by
  intro h
  have hn : NowhereOn (univ : Set Line) (fun x => proj x = 0) := by
    intro V hV _ hne hz
    obtain ⟨x, hx⟩ := hne
    have hzero := hz x hx
    cases x with
    | tip t => exact t.property hzero
    | base r =>
      obtain ⟨l, u, hr, hsub⟩ := interval_at hV hx
      obtain ⟨s, hrs, hsu⟩ := exists_between hr.2
      exact hrs.ne (hzero.trans (hz (.base s) (hsub ⟨hr.1.trans hrs, hsu⟩)).symm)
  obtain ⟨V, hV, hx, _, hs⟩ := h univ isOpen_univ proj proj_cont.continuousOn hn (.base 0) trivial
  obtain ⟨l, u, h0, hsub⟩ := interval_at hV hx
  rcases hs with hl | hu
  · obtain ⟨s, hs, hsu⟩ := exists_between h0.2
    exact hs.not_ge (hl (.base s) (hsub ⟨h0.1.trans hs, hsu⟩))
  · obtain ⟨s, hls, hs⟩ := exists_between h0.1
    exact hs.not_ge (hu (.base s) (hsub ⟨hls, hs.trans h0.2⟩))

end OMA.P_mo_488800

open OMA.P_mo_488800

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488800.main) :=
  fun h => fails (h Line bits variation)
