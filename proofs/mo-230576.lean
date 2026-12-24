import OMAStatements.S_mo_230576
import Mathlib
-- Credit: @pankajarm

namespace OMA.X149W3B

open OMA.S_mo_230576

lemma downIdeal {L : Type} (F : Frame L) (b : L) : IsIdeal F (fun z => F.le z b) :=
  ⟨F.bot_le b, fun h1 h2 => F.le_trans h1 h2, fun h1 h2 => F.sup_le h1 h2⟩

lemma downRel {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (b : L) :
    IsRelIdeal f (fun z => FL.le z b) := by
  refine ⟨downIdeal FL b, ?_⟩
  intro x S hS
  show FL.le _ b
  rw [FL.inf_sSup_eq]
  apply FL.sSup_le
  rintro z ⟨s, ⟨u, hu, rfl⟩, rfl⟩
  exact hS u hu

lemma rwb_le {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (a b : L)
    (h : RelWayBelow f a b) : FL.le a b :=
  h _ (downRel f b) (FL.le_sSup (FL.le_refl b))

lemma wb_le {L : Type} (FL : Frame L) (a b : L) (h : WayBelow FL a b) : FL.le a b :=
  h _ (downIdeal FL b) (FL.le_sSup (FL.le_refl b))

lemma inf_mono_right {L : Type} (F : Frame L) (x a b : L) (h : F.le a b) :
    F.le (F.inf x a) (F.inf x b) :=
  F.le_inf (F.inf_le_left _ _) (F.le_trans (F.inf_le_right _ _) h)

lemma lc_of_refl {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL)
    (h : ∀ x, RelWayBelow f x x) : IsRelLocallyCompact f := by
  intro b
  apply FL.le_antisymm
  · exact FL.le_sSup (h b)
  · exact FL.sSup_le (fun a ha => rwb_le f a b ha)

lemma wb_to_rwb {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (a b : L)
    (h : WayBelow FL a b) : RelWayBelow f a b :=
  fun I hI hb => h I hI.1 hb

lemma terminal_rel {L : Type} (FL : Frame L) (I : L → Prop) (hI : IsIdeal FL I) :
    IsRelIdeal (terminalHom FL) I := by
  refine ⟨hI, ?_⟩
  intro x S hS
  by_cases hp : ∃ p, S p ∧ p
  · obtain ⟨p, hSp, hpp⟩ := hp
    have h1 := hS p hSp
    apply hI.2.1 _ h1
    apply inf_mono_right
    apply FL.le_trans (FL.le_top _)
    exact FL.le_sSup ⟨hpp, rfl⟩
  · apply hI.2.1 _ hI.1
    apply FL.le_trans (FL.inf_le_right _ _)
    apply FL.sSup_le
    rintro z ⟨p, hSp, rfl⟩
    apply FL.sSup_le
    rintro w ⟨hpp, rfl⟩
    exact absurd ⟨p, hSp, hpp⟩ hp

lemma comp_rel {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (g : FrameHom FN FM) (I : L → Prop) (hI : IsRelIdeal f I) :
    IsRelIdeal (compHom f g) I := by
  refine ⟨hI.1, ?_⟩
  intro x S hS
  have h1 := hI.2 x (fun v => ∃ u, S u ∧ v = g.toFun u) (by
    rintro v ⟨u, hu, rfl⟩
    exact hS u hu)
  apply hI.1.2.1 _ h1
  apply inf_mono_right
  apply FL.sSup_le
  rintro z ⟨u, hu, rfl⟩
  exact FL.le_sSup ⟨g.toFun u, ⟨u, hu, rfl⟩, rfl⟩

lemma surj_refl {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL)
    (hs : ∀ y : L, ∃ u : M, f.toFun u = y) (x : L) : RelWayBelow f x x := by
  intro I hI hx
  have h1 := hI.2 x (fun u => I (f.toFun u)) (fun u hu => hI.1.2.1 (FL.inf_le_right _ _) hu)
  apply hI.1.2.1 _ h1
  apply FL.le_inf (FL.le_refl x)
  apply FL.le_trans hx
  apply FL.sSup_le
  intro z hz
  obtain ⟨u, rfl⟩ := hs z
  exact FL.le_sSup ⟨u, hz, rfl⟩

lemma list_bound {L : Type} (FL : Frame L) (I : L → Prop) (hI : IsIdeal FL I) (l : List L) :
    ∃ m, I m ∧ ∀ z ∈ l, I z → FL.le z m := by
  induction l with
  | nil => exact ⟨FL.bot, hI.1, fun z hz => absurd hz (List.not_mem_nil)⟩
  | cons z l ih =>
    obtain ⟨m, hm, hl⟩ := ih
    by_cases hz : I z
    · refine ⟨FL.sup z m, hI.2.2 hz hm, ?_⟩
      intro w hw hIw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact FL.le_sup_left _ _
      · exact FL.le_trans (hl w hw hIw) (FL.le_sup_right _ _)
    · refine ⟨m, hm, ?_⟩
      intro w hw hIw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact absurd hIw hz
      · exact hl w hw hIw

lemma finite_wb {L : Type} (FL : Frame L) (hf : IsFiniteType L) (x : L) : WayBelow FL x x := by
  intro I hI hx
  obtain ⟨elems, he⟩ := hf
  obtain ⟨m, hm, hle⟩ := list_bound FL I hI elems
  apply hI.2.1 _ hm
  apply FL.le_trans hx
  exact FL.sSup_le (fun z hz => hle z (he z) hz)

theorem sol : type_of% @OMA.S_mo_230576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M L FM FL f
    refine ⟨fun a b h => rwb_le f a b h, ?_, ?_, ?_, ?_⟩
    · intro a' a b b' ha h hb I hI hb'
      exact hI.1.2.1 ha (h I hI (FL.le_trans hb hb'))
    · intro b I hI _
      exact hI.1.1
    · intro a₁ a₂ b h1 h2 I hI hb
      exact hI.1.2.2 (h1 I hI hb) (h2 I hI hb)
    · intro x b S hS I hI hb
      rw [f.map_sSup]
      exact hI.2 x S (fun u hu => hS u hu I hI hb)
  · intro M L FM FL f a b h
    exact wb_to_rwb f a b h
  · intro L FL
    have key : ∀ a b, RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b := by
      intro a b
      constructor
      · intro h I hI hb
        exact h I (terminal_rel FL I hI) hb
      · exact wb_to_rwb _ a b
    refine ⟨key, ?_⟩
    have e : ∀ b, (fun a => RelWayBelow (terminalHom FL) a b) = (fun a => WayBelow FL a b) := by
      intro b; funext a; exact propext (key a b)
    constructor
    · intro h b; have := h b; rw [e] at this; exact this
    · intro h b; rw [e]; exact h b
  · intro N M L FN FM FL f g a b h I hI hb
    exact h I (comp_rel f g I hI) hb
  · intro M L FM FL f hs
    exact ⟨surj_refl f hs, lc_of_refl f (surj_refl f hs)⟩
  · intro M L FM FL f hf
    refine ⟨finite_wb FL hf, ?_, lc_of_refl f (fun x => wb_to_rwb f x x (finite_wb FL hf x))⟩
    intro b
    apply FL.le_antisymm
    · exact FL.le_sSup (finite_wb FL hf b)
    · exact FL.sSup_le (fun a ha => wb_le FL a b ha)

end OMA.X149W3B

theorem OMA.solution : type_of% @OMA.S_mo_230576.main := OMA.X149W3B.sol
