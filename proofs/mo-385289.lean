import OMAStatements.S_mo_385289
import Mathlib
-- Credit: @pankajarm
-- Banaschewski-Mulvey style Stone-Cech compactification via completely regular ideals (own write-up).
open OMA.S_mo_385289

namespace OMA.X385289

universe u

section FrameLemmas
variable {L : Frame.{u}}

theorem bot_eq (L : Frame.{u}) : L.sSup (fun _ => False) = L.bot :=
  L.le_antisymm (L.sSup_le (fun _ h => h.elim)) (L.bot_le _)

theorem le_sup_left' (a b : L.Carrier) : L.le a (L.sup a b) := L.le_sSup (Or.inl rfl)
theorem le_sup_right' (a b : L.Carrier) : L.le b (L.sup a b) := L.le_sSup (Or.inr rfl)
theorem sup_le' {a b c : L.Carrier} (h1 : L.le a c) (h2 : L.le b c) : L.le (L.sup a b) c :=
  L.sSup_le (by rintro x (rfl | rfl) <;> assumption)

theorem le_bot_iff {a : L.Carrier} : L.le a L.bot ↔ a = L.bot :=
  ⟨fun h => L.le_antisymm h (L.bot_le _), fun h => h ▸ L.le_refl _⟩

theorem top_le_iff {a : L.Carrier} : L.le L.top a ↔ a = L.top :=
  ⟨fun h => L.le_antisymm (L.le_top _) h, fun h => h ▸ L.le_refl _⟩

theorem inf_comm' (a b : L.Carrier) : L.inf a b = L.inf b a :=
  L.le_antisymm (L.le_inf (L.inf_le_right _ _) (L.inf_le_left _ _))
    (L.le_inf (L.inf_le_right _ _) (L.inf_le_left _ _))

theorem inf_mono {a b c d : L.Carrier} (h1 : L.le a b) (h2 : L.le c d) :
    L.le (L.inf a c) (L.inf b d) :=
  L.le_inf (L.le_trans (L.inf_le_left _ _) h1) (L.le_trans (L.inf_le_right _ _) h2)

theorem sup_mono {a b c d : L.Carrier} (h1 : L.le a b) (h2 : L.le c d) :
    L.le (L.sup a c) (L.sup b d) :=
  sup_le' (L.le_trans h1 (le_sup_left' _ _)) (L.le_trans h2 (le_sup_right' _ _))

theorem inf_self' (a : L.Carrier) : L.inf a a = a :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) (L.le_refl _))

theorem sup_self' (a : L.Carrier) : L.sup a a = a :=
  L.le_antisymm (sup_le' (L.le_refl _) (L.le_refl _)) (le_sup_left' _ _)

theorem inf_top' (a : L.Carrier) : L.inf a L.top = a :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) (L.le_top _))

theorem sup_bot' (a : L.Carrier) : L.sup a L.bot = a :=
  L.le_antisymm (sup_le' (L.le_refl _) (L.bot_le _)) (le_sup_left' _ _)

theorem inf_bot' (a : L.Carrier) : L.inf a L.bot = L.bot :=
  le_bot_iff.1 (L.inf_le_right _ _)

theorem le_of_inf_eq {a b : L.Carrier} (h : L.inf a b = a) : L.le a b := h ▸ L.inf_le_right _ _

theorem inf_eq_of_le {a b : L.Carrier} (h : L.le a b) : L.inf a b = a :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) h)

theorem inf_sup_distrib (a b c : L.Carrier) :
    L.inf a (L.sup b c) = L.sup (L.inf a b) (L.inf a c) := by
  unfold Frame.sup
  rw [L.inf_sSup]
  apply L.le_antisymm
  · apply L.sSup_le
    rintro _ ⟨s, (rfl | rfl), rfl⟩
    · exact L.le_sSup (Or.inl rfl)
    · exact L.le_sSup (Or.inr rfl)
  · apply L.sSup_le
    rintro _ (rfl | rfl)
    · exact L.le_sSup ⟨b, Or.inl rfl, rfl⟩
    · exact L.le_sSup ⟨c, Or.inr rfl, rfl⟩

theorem sup_comm' (x y : L.Carrier) : L.sup x y = L.sup y x :=
  L.le_antisymm (sup_le' (le_sup_right' _ _) (le_sup_left' _ _))
    (sup_le' (le_sup_right' _ _) (le_sup_left' _ _))

theorem sup_inf_le (a b c : L.Carrier) :
    L.le (L.inf (L.sup a b) (L.sup a c)) (L.sup a (L.inf b c)) := by
  rw [inf_sup_distrib]
  apply sup_le'
  · exact L.le_trans (L.inf_le_right _ _) (le_sup_left' _ _)
  · rw [inf_comm', inf_sup_distrib]
    apply sup_le'
    · exact L.le_trans (L.inf_le_right _ _) (le_sup_left' _ _)
    · rw [inf_comm']; exact le_sup_right' _ _

theorem inf_sSup_le {a : L.Carrier} {S : L.Carrier → Prop} {b : L.Carrier}
    (h : ∀ s, S s → L.le (L.inf a s) b) : L.le (L.inf a (L.sSup S)) b := by
  rw [L.inf_sSup]; apply L.sSup_le; rintro _ ⟨s, hs, rfl⟩; exact h s hs

theorem sSup_inf_le {a : L.Carrier} {S : L.Carrier → Prop} {b : L.Carrier}
    (h : ∀ s, S s → L.le (L.inf s a) b) : L.le (L.inf (L.sSup S) a) b := by
  rw [inf_comm']; exact inf_sSup_le (fun s hs => by rw [inf_comm']; exact h s hs)

theorem sSup_mono {S T : L.Carrier → Prop} (h : ∀ a, S a → ∃ b, T b ∧ L.le a b) :
    L.le (L.sSup S) (L.sSup T) :=
  L.sSup_le (fun a ha => by
    obtain ⟨b, hb, hab⟩ := h a ha; exact L.le_trans hab (L.le_sSup hb))

/-! listSup -/
theorem listSup_le {l : List L.Carrier} {b : L.Carrier} (h : ∀ x ∈ l, L.le x b) :
    L.le (L.listSup l) b := by
  induction l with
  | nil => exact L.bot_le _
  | cons a l ih =>
    exact sup_le' (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem le_listSup {l : List L.Carrier} {x : L.Carrier} (hx : x ∈ l) : L.le x (L.listSup l) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_sup_left' _ _
    · exact L.le_trans (ih h) (le_sup_right' _ _)

/-! rather below / really below -/
theorem rather_le {a b : L.Carrier} (h : L.RatherBelow a b) : L.le a b := by
  obtain ⟨c, h1, h2⟩ := h
  have : a = L.sup (L.inf a b) (L.inf a c) := by
    rw [← inf_sup_distrib, h2, inf_top']
  rw [this, h1, sup_bot']; exact L.inf_le_right _ _

theorem rather_mono {a a' b b' : L.Carrier} (ha : L.le a a') (h : L.RatherBelow a' b')
    (hb : L.le b' b) : L.RatherBelow a b := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨c, le_bot_iff.1 ?_, top_le_iff.1 ?_⟩
  · rw [← h1]; exact inf_mono ha (L.le_refl _)
  · rw [← h2]; exact sup_mono hb (L.le_refl _)

theorem really_rather {a b : L.Carrier} (h : L.ReallyBelow a b) : L.RatherBelow a b := by
  obtain ⟨R, hR, h1, _⟩ := h; exact h1 _ _ hR

theorem really_le {a b : L.Carrier} (h : L.ReallyBelow a b) : L.le a b :=
  rather_le (really_rather h)

theorem really_mono {a a' b b' : L.Carrier} (ha : L.le a a') (h : L.ReallyBelow a' b')
    (hb : L.le b' b) : L.ReallyBelow a b := by
  obtain ⟨R, hR, h1, h2⟩ := h
  refine ⟨fun x y => ∃ x' y', R x' y' ∧ L.le x x' ∧ L.le y' y, ⟨a', b', hR, ha, hb⟩, ?_, ?_⟩
  · rintro x y ⟨x', y', hr, hx, hy⟩; exact rather_mono hx (h1 _ _ hr) hy
  · rintro x y ⟨x', y', hr, hx, hy⟩
    obtain ⟨z, hz1, hz2⟩ := h2 _ _ hr
    exact ⟨z, ⟨x', z, hz1, hx, L.le_refl _⟩, ⟨z, y', hz2, L.le_refl _, hy⟩⟩

theorem really_interp {a b : L.Carrier} (h : L.ReallyBelow a b) :
    ∃ z, L.ReallyBelow a z ∧ L.ReallyBelow z b := by
  obtain ⟨R, hR, h1, h2⟩ := h
  obtain ⟨z, hz1, hz2⟩ := h2 _ _ hR
  exact ⟨z, ⟨R, hz1, h1, h2⟩, ⟨R, hz2, h1, h2⟩⟩

theorem really_bot (b : L.Carrier) : L.ReallyBelow L.bot b := by
  refine ⟨fun x _ => x = L.bot, rfl, ?_, ?_⟩
  · rintro x y rfl
    exact ⟨L.top, inf_top' _, top_le_iff.1 (le_sup_right' _ _)⟩
  · rintro x y rfl; exact ⟨L.bot, rfl, rfl⟩

theorem really_top (a : L.Carrier) : L.ReallyBelow a L.top := by
  refine ⟨fun _ y => y = L.top, rfl, ?_, ?_⟩
  · rintro x y rfl
    exact ⟨L.bot, inf_bot' _, top_le_iff.1 (le_sup_left' _ _)⟩
  · rintro x y rfl; exact ⟨L.top, rfl, rfl⟩

theorem rather_sup {a b a' b' : L.Carrier} (h : L.RatherBelow a b) (h' : L.RatherBelow a' b') :
    L.RatherBelow (L.sup a a') (L.sup b b') := by
  obtain ⟨c, hc1, hc2⟩ := h
  obtain ⟨c', hc1', hc2'⟩ := h'
  refine ⟨L.inf c c', ?_, ?_⟩
  · rw [inf_comm', inf_sup_distrib]
    apply le_bot_iff.1
    apply sup_le'
    · rw [← hc1, inf_comm' a]; exact inf_mono (L.inf_le_left _ _) (L.le_refl _)
    · rw [← hc1', inf_comm' a']; exact inf_mono (L.inf_le_right _ _) (L.le_refl _)
  · apply top_le_iff.1
    have := sup_inf_le (L.sup b b') c c'
    refine L.le_trans ?_ this
    apply L.le_inf
    · rw [← hc2]; exact sup_mono (le_sup_left' _ _) (L.le_refl _)
    · rw [← hc2']; exact sup_mono (le_sup_right' _ _) (L.le_refl _)

theorem rather_inf {a b a' b' : L.Carrier} (h : L.RatherBelow a b) (h' : L.RatherBelow a' b') :
    L.RatherBelow (L.inf a a') (L.inf b b') := by
  obtain ⟨c, hc1, hc2⟩ := h
  obtain ⟨c', hc1', hc2'⟩ := h'
  refine ⟨L.sup c c', ?_, ?_⟩
  · rw [inf_sup_distrib]
    apply le_bot_iff.1
    apply sup_le'
    · rw [← hc1]; exact inf_mono (L.inf_le_left _ _) (L.le_refl _)
    · rw [← hc1']; exact inf_mono (L.inf_le_right _ _) (L.le_refl _)
  · apply top_le_iff.1
    have h1 : L.le L.top (L.inf (L.sup (L.sup c c') b) (L.sup (L.sup c c') b')) := by
      apply L.le_inf
      · rw [← hc2]; exact sup_le' (le_sup_right' _ _)
          (L.le_trans (le_sup_left' c c') (le_sup_left' _ _))
      · rw [← hc2']; exact sup_le' (le_sup_right' _ _)
          (L.le_trans (le_sup_right' c c') (le_sup_left' _ _))
    refine L.le_trans h1 (L.le_trans (sup_inf_le _ _ _) ?_)
    exact sup_le' (le_sup_right' _ _) (le_sup_left' _ _)

theorem really_sup {a b a' b' : L.Carrier} (h : L.ReallyBelow a b) (h' : L.ReallyBelow a' b') :
    L.ReallyBelow (L.sup a a') (L.sup b b') := by
  obtain ⟨R, hR, h1, h2⟩ := h
  obtain ⟨R', hR', h1', h2'⟩ := h'
  refine ⟨fun x y => ∃ x1 y1 x2 y2, R x1 y1 ∧ R' x2 y2 ∧ x = L.sup x1 x2 ∧ y = L.sup y1 y2,
    ⟨a, b, a', b', hR, hR', rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x1, y1, x2, y2, r1, r2, rfl, rfl⟩; exact rather_sup (h1 _ _ r1) (h1' _ _ r2)
  · rintro _ _ ⟨x1, y1, x2, y2, r1, r2, rfl, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := h2 _ _ r1
    obtain ⟨z', hz1', hz2'⟩ := h2' _ _ r2
    exact ⟨L.sup z z', ⟨_, _, _, _, hz1, hz1', rfl, rfl⟩, ⟨_, _, _, _, hz2, hz2', rfl, rfl⟩⟩

theorem really_inf {a b a' b' : L.Carrier} (h : L.ReallyBelow a b) (h' : L.ReallyBelow a' b') :
    L.ReallyBelow (L.inf a a') (L.inf b b') := by
  obtain ⟨R, hR, h1, h2⟩ := h
  obtain ⟨R', hR', h1', h2'⟩ := h'
  refine ⟨fun x y => ∃ x1 y1 x2 y2, R x1 y1 ∧ R' x2 y2 ∧ x = L.inf x1 x2 ∧ y = L.inf y1 y2,
    ⟨a, b, a', b', hR, hR', rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x1, y1, x2, y2, r1, r2, rfl, rfl⟩; exact rather_inf (h1 _ _ r1) (h1' _ _ r2)
  · rintro _ _ ⟨x1, y1, x2, y2, r1, r2, rfl, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := h2 _ _ r1
    obtain ⟨z', hz1', hz2'⟩ := h2' _ _ r2
    exact ⟨L.inf z z', ⟨_, _, _, _, hz1, hz1', rfl, rfl⟩, ⟨_, _, _, _, hz2, hz2', rfl, rfl⟩⟩

/-- pseudocomplement -/
def neg (L : Frame.{u}) (a : L.Carrier) : L.Carrier := L.sSup (fun u => L.inf u a = L.bot)

theorem neg_inf (a : L.Carrier) : L.inf (neg L a) a = L.bot :=
  le_bot_iff.1 (sSup_inf_le (fun s hs => by rw [hs]; exact L.le_refl _))

theorem le_neg {a c : L.Carrier} (h : L.inf c a = L.bot) : L.le c (neg L a) := L.le_sSup h

theorem rather_neg {a b : L.Carrier} (h : L.RatherBelow a b) : L.sup b (neg L a) = L.top := by
  obtain ⟨c, h1, h2⟩ := h
  apply top_le_iff.1
  rw [← h2]
  exact sup_mono (L.le_refl _) (le_neg (by rw [inf_comm']; exact h1))

theorem really_neg {a b : L.Carrier} (h : L.ReallyBelow a b) :
    L.ReallyBelow (neg L b) (neg L a) := by
  obtain ⟨R, hR, h1, h2⟩ := h
  refine ⟨fun x y => ∃ a b, R a b ∧ x = neg L b ∧ y = neg L a, ⟨a, b, hR, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨a, b, r, rfl, rfl⟩
    exact ⟨b, neg_inf b, by rw [sup_comm']; exact rather_neg (h1 _ _ r)⟩
  · rintro _ _ ⟨a, b, r, rfl, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := h2 _ _ r
    exact ⟨neg L z, ⟨z, b, hz2, rfl, rfl⟩, ⟨a, z, hz1, rfl, rfl⟩⟩

end FrameLemmas

end OMA.X385289

namespace OMA.X385289

section HomLemmas
variable {K L : Frame.{u}}

theorem hom_ext {f g : FrameHom K L} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem hom_mono (f : FrameHom K L) {a b : K.Carrier} (h : K.le a b) :
    L.le (f.toFun a) (f.toFun b) := by
  have : f.toFun a = L.inf (f.toFun a) (f.toFun b) := by rw [← f.map_inf, inf_eq_of_le h]
  rw [this]; exact L.inf_le_right _ _

theorem hom_bot (f : FrameHom K L) : f.toFun K.bot = L.bot := by
  rw [← bot_eq K, f.map_sSup]
  apply le_bot_iff.1; apply L.sSup_le; rintro _ ⟨x, hx, _⟩; exact hx.elim

theorem hom_sup (f : FrameHom K L) (a b : K.Carrier) :
    f.toFun (K.sup a b) = L.sup (f.toFun a) (f.toFun b) := by
  unfold Frame.sup; rw [f.map_sSup]
  apply L.le_antisymm
  · apply L.sSup_le; rintro _ ⟨x, (rfl | rfl), rfl⟩
    · exact L.le_sSup (Or.inl rfl)
    · exact L.le_sSup (Or.inr rfl)
  · apply L.sSup_le; rintro _ (rfl | rfl)
    · exact L.le_sSup ⟨a, Or.inl rfl, rfl⟩
    · exact L.le_sSup ⟨b, Or.inr rfl, rfl⟩

theorem hom_listSup (f : FrameHom K L) (l : List K.Carrier) :
    f.toFun (K.listSup l) = L.listSup (l.map f.toFun) := by
  induction l with
  | nil => exact hom_bot f
  | cons a l ih => simp only [Frame.listSup, List.map_cons]; rw [hom_sup, ih]

theorem hom_rather (f : FrameHom K L) {a b : K.Carrier} (h : K.RatherBelow a b) :
    L.RatherBelow (f.toFun a) (f.toFun b) := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨f.toFun c, by rw [← f.map_inf, h1, hom_bot], by rw [← hom_sup, h2, f.map_top]⟩

theorem hom_really (f : FrameHom K L) {a b : K.Carrier} (h : K.ReallyBelow a b) :
    L.ReallyBelow (f.toFun a) (f.toFun b) := by
  obtain ⟨R, hR, h1, h2⟩ := h
  refine ⟨fun x y => ∃ a b, R a b ∧ x = f.toFun a ∧ y = f.toFun b, ⟨a, b, hR, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨a, b, r, rfl, rfl⟩; exact hom_rather f (h1 _ _ r)
  · rintro _ _ ⟨a, b, r, rfl, rfl⟩
    obtain ⟨z, hz1, hz2⟩ := h2 _ _ r
    exact ⟨f.toFun z, ⟨a, z, hz1, rfl, rfl⟩, ⟨z, b, hz2, rfl, rfl⟩⟩

end HomLemmas

/-! The frame of completely regular ideals. -/
section BetaFrame
variable (L : Frame.{u})

def IsCRI (I : L.Carrier → Prop) : Prop :=
  (∀ a b, I b → L.le a b → I a) ∧ I L.bot ∧ (∀ a b, I a → I b → I (L.sup a b)) ∧
  (∀ a, I a → ∃ b, I b ∧ L.ReallyBelow a b)

variable {L}

theorem cri_listSup {I : L.Carrier → Prop} (hI : IsCRI L I) {l : List L.Carrier}
    (h : ∀ y ∈ l, I y) : I (L.listSup l) := by
  induction l with
  | nil => exact hI.2.1
  | cons a l ih => exact hI.2.2.1 _ _ (h a (by simp)) (ih (fun y hy => h y (by simp [hy])))

def ssupSet (S : {I // IsCRI L I} → Prop) (x : L.Carrier) : Prop :=
  ∃ l : List L.Carrier, (∀ y ∈ l, ∃ I, S I ∧ I.1 y) ∧ L.le x (L.listSup l)

theorem listSup_append (l1 l2 : List L.Carrier) :
    L.le (L.sup (L.listSup l1) (L.listSup l2)) (L.listSup (l1 ++ l2)) :=
  sup_le' (listSup_le (fun x hx => le_listSup (List.mem_append_left _ hx)))
    (listSup_le (fun x hx => le_listSup (List.mem_append_right _ hx)))

theorem ssupSet_cri (S : {I // IsCRI L I} → Prop) : IsCRI L (ssupSet S) := by
  refine ⟨?_, ⟨[], by simp, L.le_refl _⟩, ?_, ?_⟩
  · rintro a b ⟨l, hl, hb⟩ hab; exact ⟨l, hl, L.le_trans hab hb⟩
  · rintro a b ⟨l1, hl1, ha⟩ ⟨l2, hl2, hb⟩
    refine ⟨l1 ++ l2, ?_, L.le_trans (sup_mono ha hb) (listSup_append _ _)⟩
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hl1 y h
    · exact hl2 y h
  · rintro a ⟨l, hl, ha⟩
    have key : ∀ l : List L.Carrier, (∀ y ∈ l, ∃ I, S I ∧ I.1 y) →
        ∃ l' : List L.Carrier, (∀ y ∈ l', ∃ I, S I ∧ I.1 y) ∧
          L.ReallyBelow (L.listSup l) (L.listSup l') := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], by simp, really_bot _⟩
      | cons y l ih =>
        intro h
        obtain ⟨l', hl', hr⟩ := ih (fun z hz => h z (by simp [hz]))
        obtain ⟨I, hIS, hyI⟩ := h y (by simp)
        obtain ⟨z, hz, hyz⟩ := I.2.2.2.2 y hyI
        refine ⟨z :: l', ?_, really_sup hyz hr⟩
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨I, hIS, hz⟩
        · exact hl' w hw
    obtain ⟨l', hl', hr⟩ := key l hl
    exact ⟨L.listSup l', ⟨l', hl', L.le_refl _⟩, really_mono ha hr (L.le_refl _)⟩

def criBot : {I // IsCRI L I} :=
  ⟨fun x => x = L.bot, ⟨fun a b hb hab => by subst hb; exact le_bot_iff.1 hab, rfl,
    fun a b ha hb => by subst ha; subst hb; exact sup_self' _,
    fun a ha => ⟨L.bot, rfl, by subst ha; exact really_bot _⟩⟩⟩

def criTop : {I // IsCRI L I} :=
  ⟨fun _ => True, ⟨fun _ _ _ _ => trivial, trivial, fun _ _ _ _ => trivial,
    fun a _ => ⟨L.top, trivial, really_top _⟩⟩⟩

def criInf (I J : {I // IsCRI L I}) : {I // IsCRI L I} :=
  ⟨fun x => I.1 x ∧ J.1 x, ⟨fun a b hb hab => ⟨I.2.1 a b hb.1 hab, J.2.1 a b hb.2 hab⟩,
    ⟨I.2.2.1, J.2.2.1⟩, fun a b ha hb => ⟨I.2.2.2.1 _ _ ha.1 hb.1, J.2.2.2.1 _ _ ha.2 hb.2⟩,
    fun a ha => by
      obtain ⟨b1, hb1, h1⟩ := I.2.2.2.2 a ha.1
      obtain ⟨b2, hb2, h2⟩ := J.2.2.2.2 a ha.2
      refine ⟨L.inf b1 b2, ⟨I.2.1 _ _ hb1 (L.inf_le_left _ _), J.2.1 _ _ hb2 (L.inf_le_right _ _)⟩, ?_⟩
      have := really_inf h1 h2
      rwa [inf_self'] at this⟩⟩

theorem inf_listSup (x : L.Carrier) (l : List L.Carrier) :
    L.inf x (L.listSup l) = L.listSup (l.map (L.inf x)) := by
  induction l with
  | nil => exact inf_bot' x
  | cons a l ih => simp only [Frame.listSup, List.map_cons]; rw [inf_sup_distrib, ih]

def betaFrame (L : Frame.{u}) : Frame.{u} where
  Carrier := {I // IsCRI L I}
  le I J := ∀ x, I.1 x → J.1 x
  le_refl _ _ h := h
  le_trans h1 h2 x hx := h2 x (h1 x hx)
  le_antisymm h1 h2 := Subtype.ext (funext fun x => propext ⟨h1 x, h2 x⟩)
  top := criTop
  le_top _ _ _ := trivial
  bot := criBot
  bot_le I x hx := by
    show I.1 x
    have hx' : x = L.bot := hx
    subst hx'; exact I.2.2.1
  inf := criInf
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf h1 h2 x hx := ⟨h1 x hx, h2 x hx⟩
  sSup S := ⟨ssupSet S, ssupSet_cri S⟩
  le_sSup {S I} hS x hx := ⟨[x], fun y hy => by
    rw [List.mem_singleton] at hy; subst hy; exact ⟨I, hS, hx⟩, le_sup_left' _ _⟩
  sSup_le {S J} h x hx := by
    obtain ⟨l, hl, hx⟩ := hx
    refine J.2.1 _ _ (cri_listSup J.2 ?_) hx
    intro y hy
    obtain ⟨I, hI, hyI⟩ := hl y hy
    exact h I hI y hyI
  inf_sSup I S := by
    apply Subtype.ext; funext x; apply propext
    constructor
    · rintro ⟨hxI, l, hl, hxl⟩
      refine ⟨l.map (L.inf x), ?_, ?_⟩
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨J, hJ, hzJ⟩ := hl z hz
        exact ⟨criInf I J, ⟨J, hJ, rfl⟩,
          I.2.1 _ _ hxI (L.inf_le_left _ _), J.2.1 _ _ hzJ (L.inf_le_right _ _)⟩
      · rw [← inf_listSup]; exact L.le_inf (L.le_refl _) hxl
    · rintro ⟨l, hl, hxl⟩
      refine ⟨I.2.1 _ _ (cri_listSup I.2 ?_) hxl, l, ?_, hxl⟩
      · intro y hy
        obtain ⟨J, ⟨s, hs, rfl⟩, hyJ⟩ := hl y hy
        exact hyJ.1
      · intro y hy
        obtain ⟨J, ⟨s, hs, rfl⟩, hyJ⟩ := hl y hy
        exact ⟨s, hs, hyJ.2⟩

def betaJ (L : Frame.{u}) : FrameHom (betaFrame L) L where
  toFun I := L.sSup I.1
  map_top := L.le_antisymm (L.le_top _) (L.le_sSup (S := criTop.1) trivial)
  map_inf I J := by
    apply L.le_antisymm
    · exact L.le_inf (sSup_mono (fun a ha => ⟨a, ha.1, L.le_refl _⟩))
        (sSup_mono (fun a ha => ⟨a, ha.2, L.le_refl _⟩))
    · apply inf_sSup_le; intro s hs
      rw [inf_comm']; apply inf_sSup_le; intro t ht
      exact L.le_sSup (S := (criInf I J).1)
        ⟨I.2.1 _ _ ht (L.inf_le_right _ _), J.2.1 _ _ hs (L.inf_le_left _ _)⟩
  map_sSup S := by
    apply L.le_antisymm
    · apply L.sSup_le
      rintro x ⟨l, hl, hx⟩
      refine L.le_trans hx (listSup_le ?_)
      intro y hy
      obtain ⟨I, hI, hyI⟩ := hl y hy
      exact L.le_trans (L.le_sSup hyI) (L.le_sSup ⟨I, hI, rfl⟩)
    · apply L.sSup_le
      rintro _ ⟨I, hI, rfl⟩
      exact sSup_mono (fun a ha => ⟨a, ⟨[a], fun y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact ⟨I, hI, ha⟩, le_sup_left' _ _⟩,
        L.le_refl _⟩)

end BetaFrame

end OMA.X385289

namespace OMA.X385289

section BetaProps
variable {L : Frame.{u}}

theorem mem_of_le {I J : (betaFrame L).Carrier} (h : (betaFrame L).le I J) {y : L.Carrier}
    (hy : I.1 y) : J.1 y := h y hy

theorem beta_compact : (betaFrame L).IsCompact := by
  intro S hS
  have htop : (ssupSet S) L.top := by
    have : ((betaFrame L).sSup S).1 L.top := by rw [hS]; trivial
    exact this
  obtain ⟨l, hl, htl⟩ := htop
  have key : ∀ l : List L.Carrier, (∀ y ∈ l, ∃ I, S I ∧ I.1 y) →
      ∃ F : List (betaFrame L).Carrier, (∀ I ∈ F, S I) ∧
        ∀ y ∈ l, ((betaFrame L).listSup F).1 y := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons y l ih =>
      intro h
      obtain ⟨F, hF, hFl⟩ := ih (fun z hz => h z (by simp [hz]))
      obtain ⟨I, hIS, hyI⟩ := h y (by simp)
      refine ⟨I :: F, ?_, ?_⟩
      · intro J hJ
        rcases List.mem_cons.1 hJ with rfl | hJ
        · exact hIS
        · exact hF J hJ
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact mem_of_le (le_listSup (L := betaFrame L) (List.mem_cons_self)) hyI
        · exact mem_of_le (le_sup_right' (L := betaFrame L) I _) (hFl z hz)
  obtain ⟨F, hF, hFl⟩ := key l hl
  refine ⟨F, hF, ?_⟩
  apply Subtype.ext; funext x; apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have h1 := cri_listSup ((betaFrame L).listSup F).2 hFl
  exact ((betaFrame L).listSup F).2.1 _ _ h1 (L.le_trans (L.le_top x) htl)

def kset (x : L.Carrier) : (betaFrame L).Carrier :=
  ⟨fun y => L.ReallyBelow y x, ⟨fun a b hb hab => really_mono hab hb (L.le_refl _),
    really_bot _, fun a b ha hb => by have := really_sup ha hb; rwa [sup_self'] at this,
    fun a ha => by obtain ⟨z, h1, h2⟩ := really_interp ha; exact ⟨z, h2, h1⟩⟩⟩

def RelB (J J' : (betaFrame L).Carrier) : Prop :=
  ∃ x y, L.ReallyBelow x y ∧ (∀ z, J.1 z → L.ReallyBelow z x) ∧
    (∀ z, L.ReallyBelow z y → J'.1 z)

theorem relB_rather {J J' : (betaFrame L).Carrier} (h : RelB J J') :
    (betaFrame L).RatherBelow J J' := by
  obtain ⟨x, y, hxy, hJ, hJ'⟩ := h
  obtain ⟨m1, hxm1, hm1y⟩ := really_interp hxy
  obtain ⟨m2, hm1m2, hm2y⟩ := really_interp hm1y
  refine ⟨kset (neg L x), ?_, ?_⟩
  · apply Subtype.ext; funext z; apply propext
    constructor
    · rintro ⟨hz1, hz2⟩
      apply le_bot_iff.1
      rw [← neg_inf x]
      exact L.le_inf (really_le hz2) (really_le (hJ z hz1))
    · intro hz
      have hz' : z = L.bot := hz
      subst hz'
      exact ⟨J.2.2.1, really_bot _⟩
  · apply Subtype.ext; funext z; apply propext
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    refine ⟨[m2, neg L m1], ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨J', Or.inl rfl, hJ' _ hm2y⟩
      · exact ⟨kset (neg L x), Or.inr rfl, really_neg hxm1⟩
    · refine L.le_trans (L.le_top z) ?_
      rw [← rather_neg (really_rather hm1m2)]
      exact sup_le' (le_listSup (by simp)) (le_listSup (by simp))

theorem relB_really {J J' : (betaFrame L).Carrier} (h : RelB J J') :
    (betaFrame L).ReallyBelow J J' := by
  refine ⟨RelB, h, fun _ _ h => relB_rather h, ?_⟩
  rintro J J' ⟨x, y, hxy, hJ, hJ'⟩
  obtain ⟨m, hxm, hmy⟩ := really_interp hxy
  exact ⟨kset m, ⟨x, m, hxm, hJ, fun z hz => hz⟩, ⟨m, y, hmy, fun z hz => hz, hJ'⟩⟩

theorem beta_cr : (betaFrame L).IsCompletelyRegular := by
  intro I
  apply (betaFrame L).le_antisymm
  · intro a ha
    obtain ⟨b, hb, hab⟩ := I.2.2.2.2 a ha
    obtain ⟨a1, haa1, ha1b⟩ := really_interp hab
    refine ⟨[a], ?_, le_sup_left' _ _⟩
    intro y hy
    rw [List.mem_singleton] at hy; subst hy
    exact ⟨kset a1, relB_really ⟨a1, b, ha1b, fun z hz => hz,
      fun z hz => I.2.1 _ _ hb (really_le hz)⟩, haa1⟩
  · exact (betaFrame L).sSup_le (fun J hJ => really_le hJ)

theorem beta_ccr : (betaFrame L).IsCompactCompletelyRegular := ⟨beta_compact, beta_cr⟩

theorem key_mem {I J : (betaFrame L).Carrier} (h : (betaFrame L).RatherBelow I J)
    {x : L.Carrier} (hx : L.le x (L.sSup I.1)) : J.1 x := by
  obtain ⟨c, h1, h2⟩ := h
  have htop : ((betaFrame L).sup J c).1 L.top := by rw [h2]; trivial
  obtain ⟨l, hl, htl⟩ := htop
  have split : ∀ l : List L.Carrier,
      (∀ y ∈ l, ∃ I', (I' = J ∨ I' = c) ∧ I'.1 y) →
      ∃ j1 c1, J.1 j1 ∧ c.1 c1 ∧ L.le (L.listSup l) (L.sup j1 c1) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨L.bot, L.bot, J.2.2.1, c.2.2.1, L.bot_le _⟩
    | cons y l ih =>
      intro h
      obtain ⟨j1, c1, hj1, hc1, hle⟩ := ih (fun z hz => h z (by simp [hz]))
      obtain ⟨I', hI', hy⟩ := h y (by simp)
      rcases hI' with rfl | rfl
      · refine ⟨L.sup y j1, c1, I'.2.2.2.1 _ _ hy hj1, hc1, sup_le' ?_ ?_⟩
        · exact L.le_trans (le_sup_left' y j1) (le_sup_left' _ _)
        · exact L.le_trans hle (sup_mono (le_sup_right' _ _) (L.le_refl _))
      · refine ⟨j1, L.sup y c1, hj1, I'.2.2.2.1 _ _ hy hc1, sup_le' ?_ ?_⟩
        · exact L.le_trans (le_sup_left' y c1) (le_sup_right' _ _)
        · exact L.le_trans hle (sup_mono (L.le_refl _) (le_sup_right' _ _))
  obtain ⟨j1, c1, hj1, hc1, hle⟩ := split l hl
  have hxc : L.inf x c1 = L.bot := by
    apply le_bot_iff.1
    refine L.le_trans (inf_mono hx (L.le_refl _)) (sSup_inf_le ?_)
    intro s hs
    have hmem : ((betaFrame L).inf I c).1 (L.inf s c1) :=
      ⟨I.2.1 _ _ hs (L.inf_le_left _ _), c.2.1 _ _ hc1 (L.inf_le_right _ _)⟩
    rw [h1] at hmem
    have : L.inf s c1 = L.bot := hmem
    rw [this]; exact L.le_refl _
  have : L.le x j1 := by
    have e : x = L.inf x (L.sup j1 c1) :=
      L.le_antisymm (L.le_inf (L.le_refl _) (L.le_trans (L.le_top _) (L.le_trans htl hle)))
        (L.inf_le_left _ _)
    rw [e, inf_sup_distrib, hxc, sup_bot']; exact L.inf_le_right _ _
  exact J.2.1 _ _ hj1 this

end BetaProps

end OMA.X385289

namespace OMA.X385289

def idHom (K : Frame.{u}) : FrameHom K K where
  toFun x := x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := by
    apply K.le_antisymm
    · exact sSup_mono (fun a ha => ⟨a, ⟨a, ha, rfl⟩, K.le_refl _⟩)
    · apply K.sSup_le; rintro _ ⟨x, hx, rfl⟩; exact K.le_sSup hx

section Universal
variable {K L : Frame.{u}} (hK : K.IsCompactCompletelyRegular) (h : FrameHom K L)

def extSet (k : K.Carrier) (x : L.Carrier) : Prop :=
  ∃ k', K.ReallyBelow k' k ∧ L.le x (h.toFun k')

theorem extSet_cri (k : K.Carrier) : IsCRI L (extSet h k) := by
  refine ⟨?_, ⟨K.bot, really_bot _, L.bot_le _⟩, ?_, ?_⟩
  · rintro a b ⟨k', hk', hb⟩ hab; exact ⟨k', hk', L.le_trans hab hb⟩
  · rintro a b ⟨k1, hk1, ha⟩ ⟨k2, hk2, hb⟩
    refine ⟨K.sup k1 k2, by have := really_sup hk1 hk2; rwa [sup_self'] at this, ?_⟩
    rw [hom_sup]; exact sup_mono ha hb
  · rintro a ⟨k', hk', ha⟩
    obtain ⟨k'', h1, h2⟩ := really_interp hk'
    exact ⟨h.toFun k'', ⟨k'', h2, L.le_refl _⟩, really_mono ha (hom_really h h1) (L.le_refl _)⟩

def extObj (k : K.Carrier) : (betaFrame L).Carrier := ⟨extSet h k, extSet_cri h k⟩

theorem extObj_mono {k1 k2 : K.Carrier} (hk : K.le k1 k2) :
    (betaFrame L).le (extObj h k1) (extObj h k2) := by
  rintro x ⟨k', hk', hx⟩; exact ⟨k', really_mono (K.le_refl _) hk' hk, hx⟩

def extHom : FrameHom K (betaFrame L) where
  toFun := extObj h
  map_top := by
    apply Subtype.ext; funext x; apply propext
    refine ⟨fun _ => trivial, fun _ => ⟨K.top, really_top _, ?_⟩⟩
    rw [h.map_top]; exact L.le_top _
  map_inf k1 k2 := by
    apply Subtype.ext; funext x; apply propext
    constructor
    · rintro ⟨k', hk', hx⟩
      exact ⟨⟨k', really_mono (K.le_refl _) hk' (K.inf_le_left _ _), hx⟩,
        ⟨k', really_mono (K.le_refl _) hk' (K.inf_le_right _ _), hx⟩⟩
    · rintro ⟨⟨k1', hk1, hx1⟩, ⟨k2', hk2, hx2⟩⟩
      refine ⟨K.inf k1' k2', really_inf hk1 hk2, ?_⟩
      rw [h.map_inf]; exact L.le_inf hx1 hx2
  map_sSup S := by
    apply (betaFrame L).le_antisymm
    · rintro x ⟨k', hk', hx⟩
      obtain ⟨c, hc1, hc2⟩ := really_rather hk'
      let T : K.Carrier → Prop := fun y => y = c ∨ ∃ s, S s ∧ K.ReallyBelow y s
      have hT : K.sSup T = K.top := by
        apply top_le_iff.1
        rw [← hc2]
        apply sup_le'
        · apply K.sSup_le
          intro s hs
          rw [hK.2 s]
          exact sSup_mono (fun a ha => ⟨a, Or.inr ⟨s, hs, ha⟩, K.le_refl _⟩)
        · exact K.le_sSup (Or.inl rfl)
      obtain ⟨F, hF, hFtop⟩ := hK.1 T hT
      have key : ∀ F : List K.Carrier, (∀ y ∈ F, T y) →
          ∃ l : List L.Carrier,
            (∀ z ∈ l, ∃ I, (∃ s, S s ∧ I = extObj h s) ∧ I.1 z) ∧
            L.le (h.toFun (K.inf k' (K.listSup F))) (L.listSup l) := by
        intro F
        induction F with
        | nil => intro _; exact ⟨[], by simp, by
            show L.le (h.toFun (K.inf k' K.bot)) L.bot
            rw [inf_bot', hom_bot]; exact L.le_refl _⟩
        | cons y F ih =>
          intro hyF
          obtain ⟨l, hl, hle⟩ := ih (fun z hz => hyF z (by simp [hz]))
          have e : h.toFun (K.inf k' (K.listSup (y :: F))) =
              L.sup (h.toFun (K.inf k' y)) (h.toFun (K.inf k' (K.listSup F))) := by
            show h.toFun (K.inf k' (K.sup y (K.listSup F))) = _
            rw [inf_sup_distrib, hom_sup]
          rcases hyF y (by simp) with rfl | ⟨s, hs, hys⟩
          · refine ⟨l, hl, ?_⟩
            rw [e, hc1, hom_bot]
            exact sup_le' (L.bot_le _) hle
          · refine ⟨h.toFun (K.inf k' y) :: l, ?_, ?_⟩
            · intro z hz
              rcases List.mem_cons.1 hz with rfl | hz
              · exact ⟨extObj h s, ⟨s, hs, rfl⟩, K.inf k' y,
                  really_mono (K.inf_le_right _ _) hys (K.le_refl _), L.le_refl _⟩
              · exact hl z hz
            · rw [e]; exact sup_mono (L.le_refl _) hle
      obtain ⟨l, hl, hle⟩ := key F hF
      refine ⟨l, hl, L.le_trans hx ?_⟩
      rw [hFtop, inf_top'] at hle; exact hle
    · apply (betaFrame L).sSup_le
      rintro _ ⟨s, hs, rfl⟩
      exact extObj_mono h (K.le_sSup hs)

theorem comp_extHom : S_mo_385289.FrameHom.comp (betaJ L) (extHom hK h) = h := by
  apply hom_ext; intro k
  show L.sSup (extSet h k) = h.toFun k
  apply L.le_antisymm
  · apply L.sSup_le; rintro x ⟨k', hk', hx⟩; exact L.le_trans hx (hom_mono h (really_le hk'))
  · have e : h.toFun k = h.toFun (K.sSup (fun x => K.ReallyBelow x k)) := congrArg _ (hK.2 k)
    rw [e, h.map_sSup]
    exact sSup_mono (fun a ⟨x, hx, hax⟩ => ⟨a, ⟨x, hx, by rw [hax]; exact L.le_refl _⟩,
      L.le_refl _⟩)

include hK in
theorem hom_eq_ext (g : FrameHom K (betaFrame L)) (k : K.Carrier) (x : L.Carrier) :
    (g.toFun k).1 x ↔ extSet (S_mo_385289.FrameHom.comp (betaJ L) g) k x := by
  constructor
  · intro hx
    have e : g.toFun k = g.toFun (K.sSup (fun x => K.ReallyBelow x k)) := congrArg _ (hK.2 k)
    rw [e, g.map_sSup] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    have key : ∀ l : List L.Carrier,
        (∀ y ∈ l, ∃ I, (∃ k', K.ReallyBelow k' k ∧ I = g.toFun k') ∧ I.1 y) →
        ∃ k'', K.ReallyBelow k'' k ∧ L.le (L.listSup l) (L.sSup (g.toFun k'').1) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨K.bot, really_bot _, L.bot_le _⟩
      | cons y l ih =>
        intro hyl
        obtain ⟨k2, hk2, hle⟩ := ih (fun z hz => hyl z (by simp [hz]))
        obtain ⟨I, ⟨k1, hk1, rfl⟩, hy⟩ := hyl y (by simp)
        refine ⟨K.sup k1 k2, by have := really_sup hk1 hk2; rwa [sup_self'] at this, ?_⟩
        apply sup_le'
        · exact L.le_trans (L.le_sSup hy)
            (hom_mono (S_mo_385289.FrameHom.comp (betaJ L) g) (le_sup_left' k1 k2))
        · exact L.le_trans hle (hom_mono (S_mo_385289.FrameHom.comp (betaJ L) g) (le_sup_right' k1 k2))
    obtain ⟨k'', hk'', hle⟩ := key l hl
    exact ⟨k'', hk'', L.le_trans hxl hle⟩
  · rintro ⟨k', hk', hx⟩
    exact key_mem (hom_rather g (really_rather hk')) hx

end Universal

theorem part1 (L : Frame.{u}) : IsStoneCechCompactification L (betaFrame L) (betaJ L) := by
  refine ⟨beta_ccr, fun K hK => ⟨?_, ?_⟩⟩
  · intro f1 f2 hf
    apply hom_ext; intro k
    apply Subtype.ext; funext x; apply propext
    rw [hom_eq_ext hK f1, hom_eq_ext hK f2]
    simp only at hf
    rw [hf]
  · intro h; exact ⟨extHom hK h, comp_extHom hK h⟩

theorem part2 (K : Frame.{u}) : IsBetaLocalFrame K ↔ K.IsCompactCompletelyRegular := by
  constructor
  · intro hβ
    obtain ⟨f, hf⟩ := (hβ K (betaFrame K) (betaJ K) (part1 K)).2 (idHom K)
    have hjf : ∀ a, (betaJ K).toFun (f.toFun a) = a := fun a => congrArg (fun φ => φ.toFun a) hf
    have hfj : S_mo_385289.FrameHom.comp f (betaJ K) = idHom (betaFrame K) := by
      apply ((part1 K).2 (betaFrame K) beta_ccr).1
      apply hom_ext; intro x
      show (betaJ K).toFun (f.toFun ((betaJ K).toFun x)) = (betaJ K).toFun x
      rw [hjf]
    refine ⟨?_, ?_⟩
    · intro S hS
      have h1 : (betaFrame K).sSup (fun y => ∃ x, S x ∧ y = f.toFun x) = (betaFrame K).top := by
        rw [← f.map_sSup, hS, f.map_top]
      obtain ⟨F, hF, hFtop⟩ := beta_compact _ h1
      refine ⟨F.map (betaJ K).toFun, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨s, hs, rfl⟩ := hF y hy
        rw [hjf]; exact hs
      · rw [← hom_listSup, hFtop, (betaJ K).map_top]
    · intro a
      apply K.le_antisymm
      · have e : a = (betaJ K).toFun (f.toFun a) := (hjf a).symm
        conv_lhs => rw [e, beta_cr (f.toFun a), (betaJ K).map_sSup]
        apply sSup_mono
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨(betaJ K).toFun y, ?_, K.le_refl _⟩
        have := hom_really (betaJ K) hy
        rwa [hjf] at this
      · exact K.sSup_le (fun x hx => really_le hx)
  · intro hK S B j hSC
    exact hSC.2 K hK

end OMA.X385289

namespace OMA.X385289

theorem point_rb (a : Prop) : pointFrame.ReallyBelow a a := by
  refine ⟨fun x y => x → y, id, ?_, ?_⟩
  · intro x y hxy
    refine ⟨¬ x, propext ⟨fun h => h.2 h.1, False.elim⟩, propext ⟨fun _ => trivial, fun _ => ?_⟩⟩
    rcases Classical.em x with hx | hx
    · exact ⟨y, Or.inl rfl, hxy hx⟩
    · exact ⟨¬ x, Or.inr rfl, hx⟩
  · intro x y h; exact ⟨x, id, h⟩

theorem point_ccr : pointFrame.IsCompactCompletelyRegular := by
  refine ⟨?_, ?_⟩
  · intro S hS
    have : pointFrame.sSup S := by rw [hS]; trivial
    obtain ⟨p, hpS, hp⟩ := this
    refine ⟨[p], fun x hx => by
      have hx' : x = p := List.mem_singleton.1 hx
      subst hx'; exact hpS, ?_⟩
    exact propext ⟨fun _ => trivial, fun _ => ⟨p, Or.inl rfl, hp⟩⟩
  · intro a
    exact propext ⟨fun ha => ⟨a, point_rb a, ha⟩, fun ⟨x, hx, hxa⟩ => really_le hx hxa⟩

/-- completely prime predicates -/
def IsCP (M : Frame.{0}) (e : M.Carrier → Prop) : Prop :=
  e M.top ∧ (∀ S, e (M.sSup S) → ∃ s, S s ∧ e s) ∧ (∀ a b, e a → e b → e (M.inf a b)) ∧
  ¬ e M.bot ∧ (∀ a b, M.le a b → e a → e b)

theorem cp_comp {K M : Frame.{0}} {e : M.Carrier → Prop} (he : IsCP M e) (h : FrameHom K M) :
    IsCP K (fun k => e (h.toFun k)) := by
  refine ⟨by simp only [h.map_top]; exact he.1, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [h.map_sSup] at hS
    obtain ⟨_, ⟨x, hx, rfl⟩, hex⟩ := he.2.1 _ hS
    exact ⟨x, hx, hex⟩
  · intro a b ha hb; simp only [h.map_inf]; exact he.2.2.1 _ _ ha hb
  · simp only [hom_bot]; exact he.2.2.2.1
  · intro a b hab ha; exact he.2.2.2.2 _ _ (hom_mono h hab) ha

theorem cp_sup {M : Frame.{0}} {e : M.Carrier → Prop} (he : IsCP M e) {a b : M.Carrier}
    (h : e (M.sup a b)) : e a ∨ e b := by
  obtain ⟨s, (rfl | rfl), hs⟩ := he.2.1 _ h
  · exact Or.inl hs
  · exact Or.inr hs

theorem cp_lemma {K : Frame.{0}} (hK : K.IsCompletelyRegular) {φ ψ : K.Carrier → Prop}
    (hφ : IsCP K φ) (hψ : IsCP K ψ) (h : ∀ k, φ k → ψ k) : ∀ k, ψ k → φ k := by
  intro k hk
  rw [hK k] at hk
  obtain ⟨x, hx, hψx⟩ := hψ.2.1 _ hk
  obtain ⟨c, hc1, hc2⟩ := really_rather hx
  have : φ (K.sup k c) := by rw [hc2]; exact hφ.1
  rcases cp_sup hφ this with h1 | h1
  · exact h1
  · exfalso; apply hψ.2.2.2.1; rw [← hc1]; exact hψ.2.2.1 _ _ hψx (h _ h1)

end OMA.X385289

namespace OMA.X385289

def cpHom {K : Frame.{0}} (e : K.Carrier → Prop) (he : IsCP K e) : FrameHom K pointFrame where
  toFun := e
  map_top := propext ⟨fun _ => trivial, fun _ => he.1⟩
  map_inf a b := propext ⟨fun h => ⟨he.2.2.2.2 _ _ (K.inf_le_left _ _) h,
    he.2.2.2.2 _ _ (K.inf_le_right _ _) h⟩, fun h => he.2.2.1 _ _ h.1 h.2⟩
  map_sSup S := propext ⟨fun h => by
      obtain ⟨s, hs, hes⟩ := he.2.1 _ h
      exact ⟨e s, ⟨s, hs, rfl⟩, hes⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hex⟩ => he.2.2.2.2 _ _ (K.le_sSup hx) hex⟩

def jS : FrameHom pointFrame sierpinskiFrame where
  toFun p := ⟨(p, p), id⟩
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := by
    apply Subtype.ext; apply Prod.ext
    · exact propext ⟨fun ⟨p, hp, hpp⟩ => ⟨_, ⟨p, hp, rfl⟩, hpp⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, hpp⟩ => ⟨p, hp, hpp⟩⟩
    · exact propext ⟨fun ⟨p, hp, hpp⟩ => ⟨_, ⟨p, hp, rfl⟩, hpp⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, hpp⟩ => ⟨p, hp, hpp⟩⟩

theorem cpS1 : IsCP sierpinskiFrame (fun u => u.1.1) :=
  ⟨trivial, fun _ h => h, fun _ _ ha hb => ⟨ha, hb⟩, id, fun _ _ hab h => hab.1 h⟩

theorem cpS2 : IsCP sierpinskiFrame (fun u => u.1.2) :=
  ⟨trivial, fun _ h => h, fun _ _ ha hb => ⟨ha, hb⟩, id, fun _ _ hab h => hab.2 h⟩

theorem stcS : IsStoneCechCompactification sierpinskiFrame pointFrame jS := by
  refine ⟨point_ccr, fun K hK => ⟨?_, ?_⟩⟩
  · intro f1 f2 hf
    apply hom_ext; intro k
    exact congrArg (fun φ : S_mo_385289.FrameHom K sierpinskiFrame => (φ.toFun k).1.1) hf
  · intro h
    have hcp := cp_lemma hK.2 (cp_comp cpS1 h) (cp_comp cpS2 h) (fun k hk => (h.toFun k).2 hk)
    refine ⟨cpHom _ (cp_comp cpS2 h), ?_⟩
    apply hom_ext; intro k
    apply Subtype.ext; apply Prod.ext
    · exact propext ⟨hcp k, (h.toFun k).2⟩
    · rfl

def jP : FrameHom pointFrame pseudoCircleFrame where
  toFun p := ⟨fun _ => p, ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := by
    apply Subtype.ext; funext x
    exact propext ⟨fun ⟨p, hp, hpp⟩ => ⟨_, ⟨p, hp, rfl⟩, hpp⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, hpp⟩ => ⟨p, hp, hpp⟩⟩

theorem cpP (x : Pt4) : IsCP pseudoCircleFrame (fun U => U.1 x) :=
  ⟨trivial, fun _ h => h, fun _ _ ha hb => ⟨ha, hb⟩, id, fun _ _ hab h => hab x h⟩

theorem stcP : IsStoneCechCompactification pseudoCircleFrame pointFrame jP := by
  refine ⟨point_ccr, fun K hK => ⟨?_, ?_⟩⟩
  · intro f1 f2 hf
    apply hom_ext; intro k
    exact congrArg (fun φ : S_mo_385289.FrameHom K pseudoCircleFrame => (φ.toFun k).1 Pt4.a1) hf
  · intro h
    have spec : ∀ x y : Pt4, (∀ k, (h.toFun k).1 x → (h.toFun k).1 y) →
        ∀ k, (h.toFun k).1 y → (h.toFun k).1 x :=
      fun x y hxy => cp_lemma hK.2 (cp_comp (cpP x) h) (cp_comp (cpP y) h) hxy
    have b1a1 := spec _ _ (fun k hk => ((h.toFun k).2.1 hk).1)
    have b1a2 := spec _ _ (fun k hk => ((h.toFun k).2.1 hk).2)
    have b2a1 := spec _ _ (fun k hk => ((h.toFun k).2.2 hk).1)
    refine ⟨cpHom _ (cp_comp (cpP Pt4.a1) h), ?_⟩
    apply hom_ext; intro k
    apply Subtype.ext; funext x
    apply propext
    show (h.toFun k).1 Pt4.a1 ↔ (h.toFun k).1 x
    cases x
    · exact Iff.rfl
    · exact ⟨fun hh => ((h.toFun k).2.1 (b1a1 k hh)).2, fun hh => ((h.toFun k).2.1 (b1a2 k hh)).1⟩
    · exact ⟨b1a1 k, fun hh => ((h.toFun k).2.1 hh).1⟩
    · exact ⟨b2a1 k, fun hh => ((h.toFun k).2.2 hh).1⟩

end OMA.X385289

namespace OMA.X385289

section SheafGen
variable {L : Frame.{0}}

theorem shom_ext {F G : Sheaf L} {α β : SheafHom F G}
    (h : ∀ U s, α.app U s = β.app U s) : α = β := by
  cases α; cases β; congr; funext U s; exact h U s

theorem res_self (G : Sheaf L) {U : L.Carrier} (h : L.le U U) (x : G.Sec U) : G.res h x = x :=
  G.res_id x

theorem res_res (G : Sheaf L) {U V W : L.Carrier} (h1 : L.le W V) (h2 : L.le V U)
    (h3 : L.le W U) (x : G.Sec U) : G.res h1 (G.res h2 x) = G.res h3 x :=
  G.res_comp h1 h2 x

theorem emptyCover {U : L.Carrier} (hU : U = L.bot) :
    L.sSup (fun V => ∃ i : Empty, (Empty.elim i : L.Carrier) = V) = U := by
  subst hU; exact le_bot_iff.1 (L.sSup_le (fun _ ⟨i, _⟩ => i.elim))

theorem sec_bot_eq (G : Sheaf L) {U : L.Carrier} (hU : U = L.bot) (x y : G.Sec U) : x = y :=
  G.glue_unique U Empty Empty.elim (emptyCover hU) x y (fun i => i.elim)

def sec_bot_elt (G : Sheaf L) {U : L.Carrier} (hU : U = L.bot) : G.Sec U :=
  G.glue U Empty Empty.elim (emptyCover hU) (fun i => i.elim) (fun i => i.elim)

theorem terminal_of (T : Sheaf L) (hs : ∀ U (x y : T.Sec U), x = y)
    (hn : ∀ U, Nonempty (T.Sec U)) : IsTerminalSheaf T := fun _ =>
  ⟨⟨fun U _ => Classical.choice (hn U), fun _ _ => hs _ _ _⟩,
    fun _ => shom_ext (fun _ _ => hs _ _ _)⟩

end SheafGen

theorem ptCover_ex {U : Prop} {I : Type} {cov : I → Prop}
    (hcov : pointFrame.sSup (fun V => ∃ i, cov i = V) = U) (hU : U) : ∃ i, cov i := by
  have h' : pointFrame.sSup (fun V => ∃ i, cov i = V) := by rw [hcov]; exact hU
  obtain ⟨p, ⟨i, rfl⟩, hp⟩ := h'
  exact ⟨i, hp⟩

noncomputable def ptSheaf (X : Type) : Sheaf pointFrame where
  Sec p := p → X
  res h s := fun hq => s (h hq)
  res_id _ := rfl
  res_comp _ _ _ := rfl
  glue U I cov hcov s _ := fun hU =>
    s (Classical.choose (ptCover_ex hcov hU)) (Classical.choose_spec (ptCover_ex hcov hU))
  glue_res U I cov hcov s hcompat i := by
    funext hq
    have hU : U := by rw [← hcov]; exact ⟨cov i, ⟨i, rfl⟩, hq⟩
    have := congrFun (hcompat (Classical.choose (ptCover_ex hcov hU)) i)
      ⟨Classical.choose_spec (ptCover_ex hcov hU), hq⟩
    exact this
  glue_unique U I cov hcov t1 t2 h := by
    funext hU
    obtain ⟨i, hi⟩ := ptCover_ex hcov hU
    exact congrFun (h i) hi

noncomputable def pdite {α : Sort _} (p : Prop) (a : p → α) (b : ¬ p → α) : α :=
  @dite α p (Classical.propDecidable p) a b

theorem pdite_pos {α : Sort _} {p : Prop} {a : p → α} {b : ¬ p → α} (hp : p) :
    pdite p a b = a hp := @dif_pos p (Classical.propDecidable p) hp α a b

theorem pdite_neg {α : Sort _} {p : Prop} {a : p → α} {b : ¬ p → α} (hp : ¬ p) :
    pdite p a b = b hp := @dif_neg p (Classical.propDecidable p) hp α a b

noncomputable def equivPt (F T : Sheaf pointFrame) : SheafHom F T ≃ (F.Sec pointFrame.top → T.Sec pointFrame.top) where
  toFun β := β.app pointFrame.top
  invFun φ :=
    { app := fun p s => pdite p (fun hp =>
          T.res (fun _ => trivial : pointFrame.le p pointFrame.top)
            (φ (F.res (fun _ => hp : pointFrame.le pointFrame.top p) s)))
        (fun hp => sec_bot_elt T (show p = False from propext ⟨fun h => hp h, False.elim⟩))
      natural := by
        intro U V h s
        rcases Classical.em V with hV | hV
        · have hU : U := h hV
          rw [pdite_pos hU, pdite_pos hV]
          erw [res_res, F.res_comp]
          exact fun _ => trivial
        · exact sec_bot_eq T (show V = False from propext ⟨fun h => hV h, False.elim⟩) _ _ }
  left_inv β := by
    apply shom_ext; intro p s
    rcases Classical.em p with hp | hp
    · simp only [pdite_pos hp]
      erw [← β.natural, res_res, res_self]
      exact id
    · simp only [pdite_neg hp]
      exact sec_bot_eq T (show p = False from propext ⟨fun h => hp h, False.elim⟩) _ _
  right_inv φ := by
    funext x
    show pdite True _ _ = _
    erw [pdite_pos (show (True : Prop) from trivial)]
    erw [res_self, res_self]

theorem terminal_pt {T : Sheaf pointFrame} (hT : IsTerminalSheaf T) :
    (∀ x y : T.Sec pointFrame.top, x = y) ∧ Nonempty (T.Sec pointFrame.top) := by
  obtain ⟨f, hf⟩ := hT (ptSheaf Unit)
  refine ⟨fun x y => ?_, ⟨f.app pointFrame.top (fun _ => ())⟩⟩
  have h1 := hf ((equivPt (ptSheaf Unit) T).symm (fun _ => x))
  have h2 := hf ((equivPt (ptSheaf Unit) T).symm (fun _ => y))
  have h3 := congrArg (equivPt (ptSheaf Unit) T) (h1.trans h2.symm)
  simp only [Equiv.apply_symm_apply] at h3
  exact congrFun h3 (fun _ => ())

end OMA.X385289

namespace OMA.X385289

theorem pt_sec_all (T : Sheaf pointFrame) (hs : ∀ x y : T.Sec pointFrame.top, x = y)
    (hn : Nonempty (T.Sec pointFrame.top)) (p : Prop) :
    (∀ x y : T.Sec p, x = y) ∧ Nonempty (T.Sec p) := by
  rcases Classical.em p with hp | hp
  · refine ⟨fun x y => ?_, ⟨T.res (fun _ => trivial : pointFrame.le p pointFrame.top)
      (Classical.choice hn)⟩⟩
    have h1 := hs (T.res (fun _ => hp : pointFrame.le pointFrame.top p) x)
      (T.res (fun _ => hp : pointFrame.le pointFrame.top p) y)
    have h2 := congrArg (T.res (fun _ => trivial : pointFrame.le p pointFrame.top)) h1
    erw [res_res, res_res, res_self, res_self] at h2
    · exact h2
    · exact id
    · exact id
  · have e : p = pointFrame.bot := propext ⟨fun h => hp h, False.elim⟩
    exact ⟨sec_bot_eq T e, ⟨sec_bot_elt T e⟩⟩

def rS : FrameHom sierpinskiFrame pointFrame := cpHom (fun u => u.1.2) cpS2

theorem sierp_bot {U : sierpinskiFrame.Carrier} (hq : ¬ U.1.2) : U = sierpinskiFrame.bot :=
  Subtype.ext (Prod.ext (propext ⟨fun h => hq (U.2 h), False.elim⟩) (propext ⟨hq, False.elim⟩))

noncomputable def equivS (F : Sheaf pointFrame) (G : Sheaf sierpinskiFrame) :
    SheafHom (directImage rS F) G ≃ (F.Sec pointFrame.top → G.Sec sierpinskiFrame.top) where
  toFun α := α.app sierpinskiFrame.top
  invFun φ :=
    { app := fun U s => pdite U.1.2 (fun hq =>
          G.res (sierpinskiFrame.le_top U)
            (φ (F.res (fun _ => hq : pointFrame.le pointFrame.top U.1.2) s)))
        (fun hq => sec_bot_elt G (sierp_bot hq))
      natural := by
        intro U V h s
        rcases Classical.em V.1.2 with hV | hV
        · have hU : U.1.2 := h.2 hV
          rw [pdite_pos hU, pdite_pos hV]
          erw [res_res _ _ _ (sierpinskiFrame.le_top V), F.res_comp]
          rfl
        · exact sec_bot_eq G (sierp_bot hV) _ _ }
  left_inv α := by
    apply shom_ext; intro U s
    rcases Classical.em U.1.2 with hq | hq
    · simp only [pdite_pos hq]
      erw [α.natural, F.res_comp, res_self]
    · simp only [pdite_neg hq]
      exact sec_bot_eq G (sierp_bot hq) _ _
  right_inv φ := by
    funext x
    show pdite True _ _ = _
    erw [pdite_pos (show (True : Prop) from trivial)]
    erw [res_self, res_self]

noncomputable def adjS (F : Sheaf pointFrame) (G : Sheaf sierpinskiFrame) :
    SheafHom (directImage rS F) G ≃ SheafHom F (directImage jS G) :=
  (equivS F G).trans (equivPt F (directImage jS G)).symm

noncomputable def pullS : GeometricPullback jS where
  obj F := directImage rS F
  map α := ⟨fun U s => α.app (rS.toFun U) s, fun _ s => α.natural _ s⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  adjTo {F G} α := adjS F G α
  adjFrom {F G} β := (adjS F G).symm β
  adj_left_inv {F G} α := (adjS F G).symm_apply_apply α
  adj_right_inv {F G} β := (adjS F G).apply_symm_apply β
  preservesTerminal T hT := by
    obtain ⟨hs, hn⟩ := terminal_pt hT
    exact terminal_of _ (fun U => (pt_sec_all T hs hn _).1) (fun U => (pt_sec_all T hs hn _).2)

theorem sierpCover {U : sierpinskiFrame.Carrier} {I : Type} {cov : I → sierpinskiFrame.Carrier}
    (hcov : sierpinskiFrame.sSup (fun V => ∃ i, cov i = V) = U) :
    (U.1.1 → ∃ i, (cov i).1.1) ∧ (U.1.2 → ∃ i, (cov i).1.2) := by
  subst hcov
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩⟩

noncomputable def sheafG0 : Sheaf sierpinskiFrame where
  Sec U := {s : U.1.2 → Bool // ¬ U.1.1}
  res h s := ⟨fun hq => s.1 (h.2 hq), fun hp => s.2 (h.1 hp)⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl
  glue U I cov hcov s _ := ⟨fun hq => (s (Classical.choose ((sierpCover hcov).2 hq))).1
      (Classical.choose_spec ((sierpCover hcov).2 hq)),
    fun hp => by
      obtain ⟨i, hi⟩ := (sierpCover hcov).1 hp
      exact (s i).2 hi⟩
  glue_res U I cov hcov s hcompat i := by
    apply Subtype.ext; funext hq
    have hU : U.1.2 := by rw [← hcov]; exact ⟨cov i, ⟨i, rfl⟩, hq⟩
    have := congrArg (fun x => x.1 ⟨Classical.choose_spec ((sierpCover hcov).2 hU), hq⟩)
      (hcompat (Classical.choose ((sierpCover hcov).2 hU)) i)
    exact this
  glue_unique U I cov hcov t1 t2 h := by
    apply Subtype.ext; funext hq
    obtain ⟨i, hi⟩ := (sierpCover hcov).2 hq
    exact congrArg (fun x => x.1 hi) (h i)

def swapG0 : SheafHom sheafG0 sheafG0 where
  app _ s := ⟨fun hq => !(s.1 hq), s.2⟩
  natural _ _ := rfl

theorem adj_inj {B S : Frame.{0}} {j : FrameHom B S} (P : GeometricPullback j) {F : Sheaf B}
    {G : Sheaf S} {α β : SheafHom (P.obj F) G} (h : P.adjTo α = P.adjTo β) : α = β := by
  rw [← P.adj_left_inv α, ← P.adj_left_inv β, h]

theorem notEssS (P : GeometricPullback jS) : ¬ SheafPullbackEssSurj P := by
  intro hP
  obtain ⟨Q, ⟨iso⟩⟩ := hP sheafG0
  have E : ∀ (H : Sheaf sierpinskiFrame) (α β : SheafHom (P.obj Q) H),
      equivPt Q (directImage jS H) (P.adjTo α) = equivPt Q (directImage jS H) (P.adjTo β) →
      α = β := fun H α β h => adj_inj P ((equivPt Q (directImage jS H)).injective h)
  rcases isEmpty_or_nonempty (Q.Sec pointFrame.top) with hQ | hQ
  · have h1 : SheafHom.comp swapG0 iso.hom = iso.hom := E _ _ _ (funext fun x => hQ.elim x)
    let m : sierpinskiFrame.Carrier := ⟨(False, True), False.elim⟩
    let s0 : sheafG0.Sec m := ⟨fun _ => true, id⟩
    have h2 := congrArg (fun φ : SheafHom (P.obj Q) sheafG0 => φ.app m (iso.inv.app m s0)) h1
    have h3 : iso.hom.app m (iso.inv.app m s0) = s0 :=
      congrArg (fun φ : SheafHom sheafG0 sheafG0 => φ.app m s0) iso.inv_hom
    simp only [SheafHom.comp] at h2
    rw [h3] at h2
    have h4 := congrArg (fun x : sheafG0.Sec m => x.1 trivial) h2
    simp [swapG0, s0] at h4
  · obtain ⟨q⟩ := hQ
    have := (equivPt Q (directImage jS sheafG0) (P.adjTo iso.hom)) q
    exact this.2 trivial

end OMA.X385289

namespace OMA.X385289

theorem glue_res' {L : Frame.{0}} (G : Sheaf L) (U : L.Carrier) (I : Type) (cov : I → L.Carrier)
    (hcov : L.sSup (fun V => ∃ i, cov i = V) = U) (s : ∀ i, G.Sec (cov i))
    (hc : ∀ i j, G.res (L.inf_le_left (cov i) (cov j)) (s i) =
      G.res (L.inf_le_right (cov i) (cov j)) (s j)) (i : I) (p : L.le (cov i) U) :
    G.res p (G.glue U I cov hcov s hc) = s i :=
  G.glue_res U I cov hcov s hc i

theorem glue_unique' {L : Frame.{0}} (G : Sheaf L) (U : L.Carrier) (I : Type)
    (cov : I → L.Carrier) (hcov : L.sSup (fun V => ∃ i, cov i = V) = U) (t1 t2 : G.Sec U)
    (h : ∀ i (p : L.le (cov i) U), G.res p t1 = G.res p t2) : t1 = t2 :=
  G.glue_unique U I cov hcov t1 t2 (fun i => h i _)

def TwCompat {X : Type} (τ : X → X) (U : pseudoCircleFrame.Carrier) (s : ∀ x, U.1 x → X) :
    Prop :=
  (∀ h : U.1 Pt4.b1, s Pt4.a1 (U.2.1 h).1 = s Pt4.b1 h ∧ s Pt4.a2 (U.2.1 h).2 = s Pt4.b1 h) ∧
  (∀ h : U.1 Pt4.b2, s Pt4.a1 (U.2.2 h).1 = s Pt4.b2 h ∧ s Pt4.a2 (U.2.2 h).2 = τ (s Pt4.b2 h))

theorem pcCover {U : pseudoCircleFrame.Carrier} {I : Type} {cov : I → pseudoCircleFrame.Carrier}
    (hcov : pseudoCircleFrame.sSup (fun V => ∃ i, cov i = V) = U) (x : Pt4) (hx : U.1 x) :
    ∃ i, (cov i).1 x := by
  subst hcov
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := hx
  exact ⟨i, h⟩

noncomputable def twSheaf (X : Type) (τ : X → X) : Sheaf pseudoCircleFrame where
  Sec U := {s : ∀ x, U.1 x → X // TwCompat τ U s}
  res {U V} h s := ⟨fun x hx => s.1 x (h x hx),
    ⟨fun hb => s.2.1 (h _ hb), fun hb => s.2.2 (h _ hb)⟩⟩
  res_id _ := rfl
  res_comp _ _ _ := rfl
  glue U I cov hcov s hcompat :=
    ⟨fun x hx => (s (Classical.choose (pcCover hcov x hx))).1 x
        (Classical.choose_spec (pcCover hcov x hx)), by
      have agree : ∀ i k x (hi : (cov i).1 x) (hk : (cov k).1 x), (s i).1 x hi = (s k).1 x hk :=
        fun i k x hi hk => congrArg (fun z => z.1 x ⟨hi, hk⟩) (hcompat i k)
      refine ⟨fun hb => ⟨?_, ?_⟩, fun hb => ⟨?_, ?_⟩⟩
      · exact (agree _ _ _ _ ((cov _).2.1 (Classical.choose_spec (pcCover hcov _ hb))).1).trans
          ((s _).2.1 (Classical.choose_spec (pcCover hcov _ hb))).1
      · exact (agree _ _ _ _ ((cov _).2.1 (Classical.choose_spec (pcCover hcov _ hb))).2).trans
          ((s _).2.1 (Classical.choose_spec (pcCover hcov _ hb))).2
      · exact (agree _ _ _ _ ((cov _).2.2 (Classical.choose_spec (pcCover hcov _ hb))).1).trans
          ((s _).2.2 (Classical.choose_spec (pcCover hcov _ hb))).1
      · exact (agree _ _ _ _ ((cov _).2.2 (Classical.choose_spec (pcCover hcov _ hb))).2).trans
          ((s _).2.2 (Classical.choose_spec (pcCover hcov _ hb))).2⟩
  glue_res U I cov hcov s hcompat i := by
    apply Subtype.ext; funext x hx
    have hU : U.1 x := by rw [← hcov]; exact ⟨cov i, ⟨i, rfl⟩, hx⟩
    exact congrArg (fun z => z.1 x ⟨Classical.choose_spec (pcCover hcov x hU), hx⟩)
      (hcompat (Classical.choose (pcCover hcov x hU)) i)
  glue_unique U I cov hcov t1 t2 h := by
    apply Subtype.ext; funext x hx
    obtain ⟨i, hi⟩ := pcCover hcov x hx
    exact congrArg (fun z => z.1 x hi) (h i)

/-- specialization: `spec y x` iff `y` lies in the minimal open neighbourhood of `x`. -/
def spec : Pt4 → Pt4 → Bool
  | Pt4.a1, Pt4.a1 => true
  | Pt4.a2, Pt4.a2 => true
  | Pt4.b1, Pt4.b1 => true
  | Pt4.b2, Pt4.b2 => true
  | Pt4.a1, Pt4.b1 => true
  | Pt4.a2, Pt4.b1 => true
  | Pt4.a1, Pt4.b2 => true
  | Pt4.a2, Pt4.b2 => true
  | _, _ => false

def Onb (x : Pt4) : pseudoCircleFrame.Carrier :=
  ⟨fun y => spec y x = true, by cases x <;> exact ⟨by decide, by decide⟩⟩

theorem spec_self (x : Pt4) : spec x x = true := by cases x <;> rfl

theorem Onb_le {U : pseudoCircleFrame.Carrier} {x : Pt4} (hx : U.1 x) :
    pseudoCircleFrame.le (Onb x) U := by
  intro y hy
  have hy' : spec y x = true := hy
  cases x <;> cases y <;> simp [spec] at hy'
  all_goals first | exact hx | exact (U.2.1 hx).1 | exact (U.2.1 hx).2 | exact (U.2.2 hx).1 | exact (U.2.2 hx).2

theorem loc_const {X : Type} {U : pseudoCircleFrame.Carrier} (t : ∀ x, U.1 x → X)
    (ht : TwCompat id U t) (x y : Pt4) (hx : U.1 x) (hy : U.1 y) (hyx : spec y x = true) :
    t y hy = t x hx := by
  cases x <;> cases y <;> simp [spec] at hyx
  all_goals first | rfl | exact (ht.1 hx).1 | exact (ht.1 hx).2 | exact (ht.2 hx).1 | exact (ht.2 hx).2

theorem Onb_cover (U : pseudoCircleFrame.Carrier) :
    pseudoCircleFrame.sSup (fun V => ∃ i : {x // U.1 x}, Onb i.1 = V) = U := by
  apply Subtype.ext; funext y; apply propext
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact Onb_le i.2 y h
  · intro hy; exact ⟨Onb y, ⟨⟨y, hy⟩, rfl⟩, spec_self y⟩

def cst {X : Type} (x : X) : (twSheaf X id).Sec pseudoCircleFrame.top :=
  ⟨fun _ _ => x, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

noncomputable def constApp {X : Type} (G : Sheaf pseudoCircleFrame)
    (φ : X → G.Sec pseudoCircleFrame.top) (U : pseudoCircleFrame.Carrier)
    (t : (twSheaf X id).Sec U) : G.Sec U :=
  G.glue U {x // U.1 x} (fun i => Onb i.1) (Onb_cover U)
    (fun i => G.res (pseudoCircleFrame.le_top _) (φ (t.1 i.1 i.2))) (by
      intro i k
      erw [res_res _ _ _ (pseudoCircleFrame.le_top _), res_res _ _ _ (pseudoCircleFrame.le_top _)]
      rcases Classical.em (∃ z, spec z i.1 = true ∧ spec z k.1 = true) with ⟨z, hz1, hz2⟩ | hno
      · have hzU : U.1 z := Onb_le i.2 z hz1
        rw [← loc_const t.1 t.2 i.1 z i.2 hzU hz1, ← loc_const t.1 t.2 k.1 z k.2 hzU hz2]
      · apply sec_bot_eq
        apply Subtype.ext; funext z; apply propext
        exact ⟨fun h => hno ⟨z, h⟩, False.elim⟩)

noncomputable def equivC (X : Type) (G : Sheaf pseudoCircleFrame) :
    SheafHom (twSheaf X id) G ≃ (X → G.Sec pseudoCircleFrame.top) where
  toFun α x := α.app pseudoCircleFrame.top (cst x)
  invFun φ :=
    { app := constApp G φ
      natural := by
        intro U V h t
        unfold constApp
        apply glue_unique' G V _ _ (Onb_cover V)
        intro i p
        erw [res_res, glue_res' G U _ _ (Onb_cover U) _ _ ⟨i.1, h _ i.2⟩]
        · exact (glue_res' G V _ _ (Onb_cover V) (fun i => G.res (pseudoCircleFrame.le_top _)
            (φ (((twSheaf X id).res h t).1 i.1 i.2))) _ i p).symm
        · exact pseudoCircleFrame.le_trans p h }
  left_inv α := by
    apply shom_ext; intro U t
    show constApp G (fun x => α.app pseudoCircleFrame.top (cst x)) U t = α.app U t
    unfold constApp
    apply glue_unique' G U _ _ (Onb_cover U)
    intro i p
    refine (glue_res' G U _ _ (Onb_cover U) _ _ i p).trans ?_
    erw [α.natural, α.natural]
    congr 1
    apply Subtype.ext; funext y hy
    exact (loc_const t.1 t.2 i.1 y i.2 (p y hy) hy).symm
  right_inv φ := by
    funext x
    show constApp G φ pseudoCircleFrame.top (cst x) = φ x
    unfold constApp
    apply glue_unique' G _ _ _ (Onb_cover _)
    intro i p
    exact glue_res' G _ _ _ (Onb_cover _) _ _ i p

noncomputable def adjP (F : Sheaf pointFrame) (G : Sheaf pseudoCircleFrame) :
    SheafHom (twSheaf (F.Sec pointFrame.top) id) G ≃ SheafHom F (directImage jP G) :=
  (equivC _ G).trans (equivPt F (directImage jP G)).symm

noncomputable def pullP : GeometricPullback jP where
  obj F := twSheaf (F.Sec pointFrame.top) id
  map α := ⟨fun U t => ⟨fun x hx => α.app pointFrame.top (t.1 x hx),
      ⟨fun hb => ⟨congrArg _ (t.2.1 hb).1, congrArg _ (t.2.1 hb).2⟩,
       fun hb => ⟨congrArg _ (t.2.2 hb).1, congrArg _ (t.2.2 hb).2⟩⟩⟩, fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  adjTo {F G} α := adjP F G α
  adjFrom {F G} β := (adjP F G).symm β
  adj_left_inv {F G} α := (adjP F G).symm_apply_apply α
  adj_right_inv {F G} β := (adjP F G).apply_symm_apply β
  preservesTerminal T hT := by
    obtain ⟨hs, ⟨x0⟩⟩ := terminal_pt hT
    refine terminal_of _ (fun U a b => ?_) (fun U => ⟨⟨fun _ _ => x0,
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩⟩)
    apply Subtype.ext; funext x hx; exact hs _ _

end OMA.X385289

namespace OMA.X385289

section Torsor
variable (G : Grp.{0})

theorem grp_cancel {a g1 g2 : G.Carrier} (h : G.mul a g1 = G.mul a g2) : g1 = g2 := by
  have := congrArg (G.mul (G.inv a)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at this

theorem grp_fix {g y : G.Carrier} (h : y = G.mul g y) : g = G.one := by
  calc g = G.mul g G.one := (G.mul_one g).symm
    _ = G.mul g (G.mul y (G.inv y)) := by rw [G.mul_inv]
    _ = G.mul (G.mul g y) (G.inv y) := (G.mul_assoc _ _ _).symm
    _ = G.mul y (G.inv y) := by rw [← h]
    _ = G.one := G.mul_inv y

noncomputable def torsorP (g0 : G.Carrier) : GTorsor G pseudoCircleFrame where
  sheaf := twSheaf G.Carrier (G.mul g0)
  act U s h := ⟨fun x hx => G.mul (s.1 x hx) h,
    ⟨fun hb => ⟨congrArg (fun z => G.mul z h) (s.2.1 hb).1,
        congrArg (fun z => G.mul z h) (s.2.1 hb).2⟩,
     fun hb => ⟨congrArg (fun z => G.mul z h) (s.2.2 hb).1,
        (congrArg (fun z => G.mul z h) (s.2.2 hb).2).trans (G.mul_assoc _ _ _)⟩⟩⟩
  act_one U x := by apply Subtype.ext; funext y hy; exact G.mul_one _
  act_mul U x g h := by apply Subtype.ext; funext y hy; exact G.mul_assoc _ _ _
  act_res _ _ _ := rfl
  locally_inhabited := by
    refine ⟨Bool, fun b => match b with | true => Onb Pt4.b1 | false => Onb Pt4.b2, ?_, ?_⟩
    · apply Subtype.ext; funext y; apply propext
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      cases y
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
      · exact ⟨_, ⟨false, rfl⟩, rfl⟩
    · intro b
      cases b
      · refine ⟨⟨fun y _ => match y with
          | Pt4.a2 => g0
          | _ => G.one, ⟨fun hb => absurd (show spec Pt4.b1 Pt4.b2 = true from hb) (by decide),
            fun _ => ⟨rfl, (G.mul_one g0).symm⟩⟩⟩⟩
      · refine ⟨⟨fun _ _ => G.one, ⟨fun _ => ⟨rfl, rfl⟩, fun hb => absurd (show spec Pt4.b2 Pt4.b1 = true from hb) (by decide)⟩⟩⟩
  locally_transitive U x y := by
    refine ⟨fun g => ⟨fun p => ∃ hp : U.1 p, G.mul (x.1 p hp) g = y.1 p hp, ?_⟩, ?_, ?_⟩
    · refine ⟨fun ⟨hp, e⟩ => ⟨⟨(U.2.1 hp).1, ?_⟩, ⟨(U.2.1 hp).2, ?_⟩⟩,
        fun ⟨hp, e⟩ => ⟨⟨(U.2.2 hp).1, ?_⟩, ⟨(U.2.2 hp).2, ?_⟩⟩⟩
      · rw [(x.2.1 hp).1, (y.2.1 hp).1]; exact e
      · rw [(x.2.1 hp).2, (y.2.1 hp).2]; exact e
      · rw [(x.2.2 hp).1, (y.2.2 hp).1]; exact e
      · rw [(x.2.2 hp).2, (y.2.2 hp).2, G.mul_assoc, e]
    · apply Subtype.ext; funext p; apply propext
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, hp, _⟩; exact hp
      · intro hp
        refine ⟨_, ⟨G.mul (G.inv (x.1 p hp)) (y.1 p hp), rfl⟩, hp, ?_⟩
        rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · intro g
      apply Subtype.ext; funext p hp
      obtain ⟨hp', e⟩ := hp
      exact e
  locally_free U V hVU x g1 g2 h hne := by
    apply Subtype.ext; funext p; apply propext
    refine ⟨fun hp => hne (grp_cancel G (congrArg (fun z => z.1 p hp) h)), False.elim⟩

theorem torsorP_noglobal (g0 : G.Carrier) (hg0 : g0 ≠ G.one) (U : pseudoCircleFrame.Carrier)
    (hU : ∀ x, U.1 x) (s : (twSheaf G.Carrier (G.mul g0)).Sec U) : False := by
  apply hg0
  apply grp_fix G (y := s.1 Pt4.b2 (hU _))
  have h1 := (s.2.1 (hU Pt4.b1)).1
  have h2 := (s.2.1 (hU Pt4.b1)).2
  have h3 := (s.2.2 (hU Pt4.b2)).1
  have h4 := (s.2.2 (hU Pt4.b2)).2
  rw [← h4, h2, ← h1, h3]

end Torsor

def z2 : Grp.{0} where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

theorem part4 (G : Grp.{0}) (hG : G.IsNontrivial) (P : GeometricPullback jP) :
    ¬ TorsorPullbackEssSurj G P := by
  obtain ⟨g0, hg0⟩ := hG
  intro hP
  obtain ⟨Q, ⟨iso⟩⟩ := hP (torsorP G g0)
  obtain ⟨I, cov, hcov, hne⟩ := Q.locally_inhabited
  have : pointFrame.sSup (fun V => ∃ i, cov i = V) := by rw [hcov]; trivial
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := this
  obtain ⟨s⟩ := hne i
  have q : Q.sheaf.Sec pointFrame.top :=
    Q.sheaf.res (fun _ => hi : pointFrame.le pointFrame.top (cov i)) s
  have := (equivPt Q.sheaf (directImage jP (torsorP G g0).sheaf) (P.adjTo iso.hom)) q
  exact torsorP_noglobal G g0 hg0 _ (fun _ => trivial) this

end OMA.X385289

theorem OMA.solution : type_of% @OMA.S_mo_385289.main :=
  ⟨fun L => ⟨OMA.X385289.betaFrame L, OMA.X385289.betaJ L, OMA.X385289.part1 L⟩,
   OMA.X385289.part2,
   ⟨OMA.X385289.jS, OMA.X385289.stcS, ⟨OMA.X385289.pullS⟩, OMA.X385289.notEssS⟩,
   ⟨OMA.X385289.jP, OMA.X385289.stcP, ⟨OMA.X385289.pullP⟩,
    ⟨OMA.X385289.z2, ⟨true, by intro h; cases h⟩⟩, OMA.X385289.part4⟩⟩
