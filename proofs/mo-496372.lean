import OMAStatements.S_mo_496372
import Mathlib

-- Credit: @pankajarm
-- Compactness direction: prime-ideal (Zorn) argument with the points of V(L) given by
-- closed sublocales; V(L) built as saturated sets of words (coverage construction).

namespace OMA.X155w1A
open OMA.S_mo_496372

variable {L : Frame}

lemma fle_sSup_of {S : L.Carrier → Prop} {x z : L.Carrier} (hs : S x) (h : L.le z x) :
    L.le z (L.sSup S) := L.le_trans h (L.le_sSup hs)

lemma fle_sup_left (x y : L.Carrier) : L.le x (L.sup x y) := L.le_sSup (Or.inl rfl)

lemma fle_sup_right (x y : L.Carrier) : L.le y (L.sup x y) := L.le_sSup (Or.inr rfl)

lemma fsup_le {x y z : L.Carrier} (hx : L.le x z) (hy : L.le y z) : L.le (L.sup x y) z :=
  L.sSup_le (fun w hw => by rcases hw with rfl | rfl <;> assumption)

lemma fbot_le (z : L.Carrier) : L.le L.bot z := L.sSup_le (fun _ h => h.elim)

lemma flistSup_le {F : List L.Carrier} {z : L.Carrier} (h : ∀ x ∈ F, L.le x z) :
    L.le (L.listSup F) z := by
  induction F with
  | nil => exact fbot_le z
  | cons a F ih =>
    exact fsup_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma fle_listSup {F : List L.Carrier} {x : L.Carrier} (h : x ∈ F) : L.le x (L.listSup F) := by
  induction F with
  | nil => cases h
  | cons a F ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact fle_sup_left _ _
    · exact L.le_trans (ih h') (fle_sup_right _ _)

lemma flistSup_mono {F G : List L.Carrier} (h : ∀ x ∈ F, x ∈ G) :
    L.le (L.listSup F) (L.listSup G) :=
  flistSup_le fun x hx => fle_listSup (h x hx)

lemma finf_eq_of_le {x y : L.Carrier} (h : L.le x y) : L.inf x y = x :=
  L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) h)

lemma hom_mono {M : Frame} (f : FrameHom L M) {x y : L.Carrier} (h : L.le x y) :
    M.le (f.toFun x) (f.toFun y) := by
  have := f.map_inf x y
  rw [finf_eq_of_le h] at this
  rw [this]; exact M.inf_le_right _ _

lemma sSup_congr {S T : L.Carrier → Prop} (h : ∀ x, S x ↔ T x) : L.sSup S = L.sSup T := by
  have : S = T := funext fun x => propext (h x)
  rw [this]

lemma rel_self : VietorisRelations L L id id where
  box_top := rfl
  box_inf _ _ := rfl
  box_dirSup D _ := sSup_congr fun y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨d, hd, e⟩ => e ▸ hd⟩
  diam_sSup S := sSup_congr fun y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨d, hd, e⟩ => e ▸ hd⟩
  box_sup_le _ _ := L.le_refl _
  box_inf_diam_le _ _ := L.le_refl _

lemma box_mono {M : Frame} {b d : L.Carrier → M.Carrier} (R : VietorisRelations L M b d)
    {x y : L.Carrier} (h : L.le x y) : M.le (b x) (b y) := by
  have := R.box_inf x y
  rw [finf_eq_of_le h] at this
  rw [this]; exact M.inf_le_right _ _

theorem compact_of_V (V : VietorisFrame L) (hV : IsCompact V.frame) : IsCompact L := by
  obtain ⟨h, ⟨hb, _⟩, _⟩ := V.univ L id id rel_self
  intro S hS
  let Dl : L.Carrier → Prop := fun y => ∃ F : List L.Carrier, (∀ x ∈ F, S x) ∧ y = L.listSup F
  let Dv : V.frame.Carrier → Prop :=
    fun y => ∃ F : List L.Carrier, (∀ x ∈ F, S x) ∧ y = V.box (L.listSup F)
  have hdir : L.IsDirected Dl := by
    refine ⟨⟨L.listSup [], [], fun x hx => absurd hx List.not_mem_nil, rfl⟩, ?_⟩
    rintro x y ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    refine ⟨L.listSup (F ++ G), ⟨F ++ G, fun x hx => ?_, rfl⟩, ?_, ?_⟩
    · rcases List.mem_append.mp hx with h1 | h1
      · exact hF x h1
      · exact hG x h1
    · exact flistSup_mono fun x hx => List.mem_append_left _ hx
    · exact flistSup_mono fun x hx => List.mem_append_right _ hx
  have hSD : L.le (L.sSup S) (L.sSup Dl) :=
    L.sSup_le fun s hs => fle_sSup_of ⟨[s], fun x hx => by
      rcases List.mem_singleton.mp hx with rfl; exact hs, rfl⟩ (fle_listSup (List.mem_singleton_self s))
  have htopV : V.frame.le V.frame.top (V.frame.sSup Dv) := by
    rw [← V.rel.box_top]
    refine V.frame.le_trans (box_mono V.rel (L.le_trans hS hSD)) ?_
    rw [V.rel.box_dirSup Dl hdir]
    refine V.frame.sSup_le fun y hy => ?_
    obtain ⟨d, ⟨F, hF, rfl⟩, rfl⟩ := hy
    exact V.frame.le_sSup ⟨F, hF, rfl⟩
  obtain ⟨Fv, hFv, hcov⟩ := hV Dv htopV
  have key : ∀ Fv : List V.frame.Carrier, (∀ x ∈ Fv, Dv x) →
      ∃ G : List L.Carrier, (∀ x ∈ G, S x) ∧ L.le (h.toFun (V.frame.listSup Fv)) (L.listSup G) := by
    intro Fv
    induction Fv with
    | nil =>
      intro _
      refine ⟨[], fun x hx => absurd hx List.not_mem_nil, ?_⟩
      change L.le (h.toFun (V.frame.sSup _)) _
      rw [h.map_sSup]
      exact L.sSup_le fun w ⟨z, hz, _⟩ => hz.elim
    | cons a Fv ih =>
      intro hall
      obtain ⟨G, hG, hle⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
      obtain ⟨F, hF, rfl⟩ := hall a (List.mem_cons_self ..)
      refine ⟨F ++ G, fun x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hx with h1 | h1
        · exact hF x h1
        · exact hG x h1
      change L.le (h.toFun (V.frame.sSup _)) _
      rw [h.map_sSup]
      refine L.sSup_le fun w ⟨z, hz, hw⟩ => ?_
      subst hw
      rcases hz with rfl | rfl
      · rw [hb]
        exact flistSup_mono fun x hx => List.mem_append_left _ hx
      · exact L.le_trans hle (flistSup_mono fun x hx => List.mem_append_right _ hx)
  obtain ⟨G, hG, hle⟩ := key Fv hFv
  refine ⟨G, hG, L.le_trans ?_ hle⟩
  have := hom_mono h hcov
  rw [← V.rel.box_top, hb] at this
  exact this

theorem prop_compact : IsCompact PropFrame := by
  intro S hS
  obtain ⟨p, hp, hpp⟩ := hS trivial
  exact ⟨[p], fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp,
    fun _ => ⟨p, Or.inl rfl, hpp⟩⟩

theorem nat_not_compact : ¬ IsCompact NatDownFrame := by
  intro hc
  let seg : Nat → NatDownFrame.Carrier := fun k =>
    ⟨fun n => n < k, fun m n hmn h => Nat.lt_of_le_of_lt hmn h⟩
  let S : NatDownFrame.Carrier → Prop := fun U => ∃ k, U = seg k
  have hS : NatDownFrame.le NatDownFrame.top (NatDownFrame.sSup S) :=
    fun n _ => ⟨seg (n + 1), ⟨n + 1, rfl⟩, Nat.lt_succ_self n⟩
  obtain ⟨F, hF, hcov⟩ := hc S hS
  have bound : ∀ F : List NatDownFrame.Carrier, (∀ x ∈ F, S x) →
      ∃ k, ∀ n, (NatDownFrame.listSup F).1 n → n < k := by
    intro F
    induction F with
    | nil => intro _; exact ⟨0, fun n ⟨_, h, _⟩ => h.elim⟩
    | cons a F ih =>
      intro hall
      obtain ⟨k, hk⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
      obtain ⟨j, rfl⟩ := hall a (List.mem_cons_self ..)
      refine ⟨j + k, fun n ⟨U, hU, hUn⟩ => ?_⟩
      rcases hU with rfl | rfl
      · exact Nat.lt_of_lt_of_le hUn (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (hk n hUn) (Nat.le_add_left _ _)
  obtain ⟨k, hk⟩ := bound F hF
  exact Nat.lt_irrefl k (hk k (hcov k trivial))

end OMA.X155w1A
namespace OMA.X155w1A
open OMA.S_mo_496372

variable {L : Frame}

lemma fsup_mono {a a' b b' : L.Carrier} (ha : L.le a a') (hb : L.le b b') :
    L.le (L.sup a b) (L.sup a' b') :=
  fsup_le (L.le_trans ha (fle_sup_left _ _)) (L.le_trans hb (fle_sup_right _ _))

lemma finf_comm (x y : L.Carrier) : L.le (L.inf x y) (L.inf y x) :=
  L.le_inf (L.inf_le_right _ _) (L.inf_le_left _ _)

lemma fdist (x y z : L.Carrier) :
    L.le (L.inf x (L.sup y z)) (L.sup (L.inf x y) (L.inf x z)) :=
  L.le_trans (L.inf_sSup_le x _) (L.sSup_le fun w ⟨s, hs, hw⟩ => by
    subst hw
    rcases hs with rfl | rfl
    · exact fle_sup_left _ _
    · exact fle_sup_right _ _)

lemma fabsorb (m x y : L.Carrier) :
    L.le (L.inf (L.sup m x) (L.sup m y)) (L.sup m (L.inf x y)) := by
  refine L.le_trans (finf_comm _ _) (L.le_trans (fdist _ _ _) ?_)
  refine fsup_le (L.le_trans (L.inf_le_right _ _) (fle_sup_left _ _)) ?_
  refine L.le_trans (finf_comm _ _) (L.le_trans (fdist _ _ _) ?_)
  exact fsup_le (L.le_trans (L.inf_le_right _ _) (fle_sup_left _ _)) (fle_sup_right _ _)

lemma fsSup_mono {S T : L.Carrier → Prop} (h : ∀ x, S x → T x) : L.le (L.sSup S) (L.sSup T) :=
  L.sSup_le fun x hx => L.le_sSup (h x hx)

/-- prime ideal containing a family with no finite subcover. -/
theorem exists_prime (S : L.Carrier → Prop)
    (hS : ¬ ∃ G : List L.Carrier, (∀ x ∈ G, S x) ∧ L.le L.top (L.listSup G)) :
    ∃ M : Set L.Carrier, (∀ x, S x → x ∈ M) ∧ (∀ x y, L.le x y → y ∈ M → x ∈ M) ∧
      (∀ x y, x ∈ M → y ∈ M → L.sup x y ∈ M) ∧ L.top ∉ M ∧ L.bot ∈ M ∧
      (∀ x y, L.inf x y ∈ M → x ∈ M ∨ y ∈ M) := by
  let Fam : Set (Set L.Carrier) := {I | (∀ x y, L.le x y → y ∈ I → x ∈ I) ∧
    (∀ x y, x ∈ I → y ∈ I → L.sup x y ∈ I) ∧ L.top ∉ I ∧ (∀ x, S x → x ∈ I)}
  let I0 : Set L.Carrier := {x | ∃ G : List L.Carrier, (∀ g ∈ G, S g) ∧ L.le x (L.listSup G)}
  have hI0 : I0 ∈ Fam := by
    refine ⟨fun x y hxy ⟨G, hG, hy⟩ => ⟨G, hG, L.le_trans hxy hy⟩, ?_, ?_, ?_⟩
    · rintro x y ⟨G, hG, hx⟩ ⟨H, hH, hy⟩
      refine ⟨G ++ H, fun g hg => ?_, fsup_le (L.le_trans hx ?_) (L.le_trans hy ?_)⟩
      · rcases List.mem_append.mp hg with h1 | h1
        · exact hG g h1
        · exact hH g h1
      · exact flistSup_mono fun x hx => List.mem_append_left _ hx
      · exact flistSup_mono fun x hx => List.mem_append_right _ hx
    · rintro ⟨G, hG, ht⟩
      exact hS ⟨G, hG, ht⟩
    · intro x hx
      exact ⟨[x], fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hx,
        fle_listSup (List.mem_singleton_self x)⟩
  obtain ⟨M, hI0M, hmax⟩ := zorn_subset_nonempty Fam (by
    intro c hcF hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro x y hxy ⟨I, hI, hy⟩
      exact ⟨I, hI, (hcF hI).1 x y hxy hy⟩
    · rintro x y ⟨I, hI, hx⟩ ⟨J, hJ, hy⟩
      rcases hc.total hI hJ with h | h
      · exact ⟨J, hJ, (hcF hJ).2.1 x y (h hx) hy⟩
      · exact ⟨I, hI, (hcF hI).2.1 x y hx (h hy)⟩
    · rintro ⟨I, hI, ht⟩
      exact (hcF hI).2.2.1 ht
    · intro x hx
      obtain ⟨I, hI⟩ := hne
      exact ⟨I, hI, (hcF hI).2.2.2 x hx⟩) I0 hI0
  obtain ⟨hdown, hsup, htop, hSM⟩ := hmax.1
  have hbot : L.bot ∈ M := hI0M ⟨[], fun g hg => absurd hg List.not_mem_nil, L.le_refl _⟩
  have ext : ∀ x, x ∉ M → ∃ m ∈ M, L.le L.top (L.sup m x) := by
    intro x hx
    by_contra hne
    push Not at hne
    let Mx : Set L.Carrier := {z | ∃ m ∈ M, L.le z (L.sup m x)}
    have hMx : Mx ∈ Fam := by
      refine ⟨fun a b hab ⟨m, hm, hb⟩ => ⟨m, hm, L.le_trans hab hb⟩, ?_, ?_, ?_⟩
      · rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
        refine ⟨L.sup m n, hsup m n hm hn, fsup_le (L.le_trans ha ?_) (L.le_trans hb ?_)⟩
        · exact fsup_mono (fle_sup_left _ _) (L.le_refl _)
        · exact fsup_mono (fle_sup_right _ _) (L.le_refl _)
      · rintro ⟨m, hm, ht⟩
        exact hne m hm ht
      · intro a ha
        exact ⟨a, hSM a ha, fle_sup_left _ _⟩
    have hsub : M ⊆ Mx := fun a ha => ⟨a, ha, fle_sup_left _ _⟩
    exact hx (hmax.2 hMx hsub ⟨L.bot, hbot, fle_sup_right _ _⟩)
  refine ⟨M, hSM, hdown, hsup, htop, hbot, ?_⟩
  intro x y hxy
  by_contra hne
  push Not at hne
  obtain ⟨m1, hm1, h1⟩ := ext x hne.1
  obtain ⟨m2, hm2, h2⟩ := ext y hne.2
  apply htop
  refine hdown _ (L.sup (L.sup m1 m2) (L.inf x y)) ?_ (hsup _ _ (hsup _ _ hm1 hm2) hxy)
  refine L.le_trans (L.le_inf h1 h2) (L.le_trans ?_ (fabsorb _ _ _))
  exact L.le_inf (L.le_trans (L.inf_le_left _ _) (fsup_mono (fle_sup_left _ _) (L.le_refl _)))
    (L.le_trans (L.inf_le_right _ _) (fsup_mono (fle_sup_right _ _) (L.le_refl _)))

/-- the point of `V(L)` given by the closed sublocale complementary to `k`. -/
def ptB (k a : L.Carrier) : Prop := L.le L.top (L.sup a k)

def ptD (k b : L.Carrier) : Prop := ¬ L.le b k

lemma pt_rel (hL : IsCompact L) (k : L.Carrier) :
    VietorisRelations L PropFrame (ptB k) (ptD k) where
  box_top := propext ⟨fun _ => trivial, fun _ => fle_sup_left _ _⟩
  box_inf a b := by
    show ptB k (L.inf a b) = (ptB k a ∧ ptB k b)
    refine propext ⟨fun h => ⟨L.le_trans h (fsup_mono (L.inf_le_left _ _) (L.le_refl _)),
      L.le_trans h (fsup_mono (L.inf_le_right _ _) (L.le_refl _))⟩, fun ⟨ha, hb⟩ => ?_⟩
    refine L.le_trans (L.le_inf ha hb) (L.le_trans (finf_comm _ _) (L.le_trans (fdist _ _ _) ?_))
    refine fsup_le ?_ (L.le_trans (L.inf_le_right _ _) (fle_sup_right _ _))
    refine L.le_trans (finf_comm _ _) (L.le_trans (fdist _ _ _) ?_)
    exact fsup_le (fle_sup_left _ _) (L.le_trans (L.inf_le_right _ _) (fle_sup_right _ _))
  box_dirSup D hD := by
    show ptB k (L.sSup D) = ∃ p, (∃ d, D d ∧ p = ptB k d) ∧ p
    refine propext ⟨fun h => ?_, fun ⟨p, ⟨d, hd, hp⟩, hpp⟩ => ?_⟩
    · obtain ⟨⟨d0, hd0⟩, hdir⟩ := hD
      let T : L.Carrier → Prop := fun y => ∃ d, D d ∧ y = L.sup d k
      have hT : L.le L.top (L.sSup T) := by
        refine L.le_trans h (fsup_le (L.sSup_le fun d hd => ?_) ?_)
        · exact fle_sSup_of ⟨d, hd, rfl⟩ (fle_sup_left _ _)
        · exact fle_sSup_of ⟨d0, hd0, rfl⟩ (fle_sup_right _ _)
      obtain ⟨F, hF, hcov⟩ := hL T hT
      have key : ∀ F : List L.Carrier, (∀ x ∈ F, T x) →
          ∃ d, D d ∧ L.le (L.listSup F) (L.sup d k) := by
        intro F
        induction F with
        | nil => intro _; exact ⟨d0, hd0, fbot_le _⟩
        | cons a F ih =>
          intro hall
          obtain ⟨d2, hd2, hle⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
          obtain ⟨d1, hd1, rfl⟩ := hall a (List.mem_cons_self ..)
          obtain ⟨z, hz, h1, h2⟩ := hdir d1 d2 hd1 hd2
          exact ⟨z, hz, fsup_le (fsup_mono h1 (L.le_refl _))
            (L.le_trans hle (fsup_mono h2 (L.le_refl _)))⟩
      obtain ⟨d, hd, hle⟩ := key F hF
      exact ⟨ptB k d, ⟨d, hd, rfl⟩, L.le_trans hcov hle⟩
    · subst hp
      exact L.le_trans hpp (fsup_mono (L.le_sSup hd) (L.le_refl _))
  diam_sSup S := by
    show ptD k (L.sSup S) = ∃ p, (∃ a, S a ∧ p = ptD k a) ∧ p
    refine propext ⟨fun h => ?_, fun ⟨p, ⟨a, ha, hp⟩, hpp⟩ => ?_⟩
    · by_contra hne
      exact h (L.sSup_le fun a ha => by
        by_contra hak
        exact hne ⟨ptD k a, ⟨a, ha, rfl⟩, hak⟩)
    · subst hp
      exact fun hle => hpp (L.le_trans (L.le_sSup ha) hle)
  box_sup_le a b := by
    show ptB k (L.sup a b) → ∃ p, (p = ptB k a ∨ p = ptD k b) ∧ p
    intro h
    by_cases hb : L.le b k
    · refine ⟨ptB k a, Or.inl rfl, L.le_trans h ?_⟩
      exact fsup_le (fsup_le (fle_sup_left _ _) (L.le_trans hb (fle_sup_right _ _)))
        (fle_sup_right _ _)
    · exact ⟨ptD k b, Or.inr rfl, hb⟩
  box_inf_diam_le a b := by
    show (ptB k a ∧ ptD k b) → ptD k (L.inf a b)
    rintro ⟨ha, hb⟩ hab
    apply hb
    refine L.le_trans (L.le_inf (L.le_refl b) (L.le_trans (L.le_top b) ha)) ?_
    refine L.le_trans (fdist _ _ _) (fsup_le (L.le_trans (finf_comm _ _) hab) (L.inf_le_right _ _))

/-- composition of frame homomorphisms. -/
def homComp {A B C : Frame} (g : FrameHom B C) (f : FrameHom A B) : FrameHom A C where
  toFun x := g.toFun (f.toFun x)
  map_top := by rw [f.map_top, g.map_top]
  map_inf x y := by rw [f.map_inf, g.map_inf]
  map_sSup S := by
    rw [f.map_sSup, g.map_sSup]
    exact sSup_congr fun y => ⟨fun ⟨z, ⟨x, hx, hz⟩, hy⟩ => ⟨x, hx, hz ▸ hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨f.toFun x, ⟨x, hx, rfl⟩, hy⟩⟩

def homId (A : Frame) : FrameHom A A where
  toFun x := x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := sSup_congr fun y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ hx⟩

/-- subframe cut out by a predicate closed under the frame operations. -/
def subFrame (F : Frame) (Q : F.Carrier → Prop) (htop : Q F.top)
    (hinf : ∀ x y, Q x → Q y → Q (F.inf x y))
    (hsSup : ∀ S : F.Carrier → Prop, (∀ x, S x → Q x) → Q (F.sSup S)) : Frame where
  Carrier := {x // Q x}
  le x y := F.le x.1 y.1
  le_refl x := F.le_refl x.1
  le_trans h1 h2 := F.le_trans h1 h2
  le_antisymm h1 h2 := Subtype.ext (F.le_antisymm h1 h2)
  top := ⟨F.top, htop⟩
  le_top x := F.le_top x.1
  inf x y := ⟨F.inf x.1 y.1, hinf _ _ x.2 y.2⟩
  inf_le_left x y := F.inf_le_left x.1 y.1
  inf_le_right x y := F.inf_le_right x.1 y.1
  le_inf h1 h2 := F.le_inf h1 h2
  sSup S := ⟨F.sSup (fun y => ∃ h : Q y, S ⟨y, h⟩), hsSup _ fun _ ⟨h, _⟩ => h⟩
  le_sSup {S x} hx := F.le_sSup ⟨x.2, hx⟩
  sSup_le {S z} h := F.sSup_le fun y ⟨hy, hs⟩ => h ⟨y, hy⟩ hs
  inf_sSup_le x S := by
    refine F.le_trans (F.inf_sSup_le x.1 _) (F.sSup_le fun y ⟨s, ⟨hs, hS⟩, hy⟩ => ?_)
    subst hy
    exact F.le_sSup ⟨hinf _ _ x.2 hs, ⟨s, hs⟩, hS, rfl⟩

theorem gen_all (V : VietorisFrame L) (Q : V.frame.Carrier → Prop) (htop : Q V.frame.top)
    (hinf : ∀ x y, Q x → Q y → Q (V.frame.inf x y))
    (hsSup : ∀ S : V.frame.Carrier → Prop, (∀ x, S x → Q x) → Q (V.frame.sSup S))
    (hbox : ∀ a, Q (V.box a)) (hdiam : ∀ a, Q (V.diam a)) : ∀ x, Q x := by
  let W := subFrame V.frame Q htop hinf hsSup
  let bx : L.Carrier → W.Carrier := fun a => ⟨V.box a, hbox a⟩
  let dm : L.Carrier → W.Carrier := fun a => ⟨V.diam a, hdiam a⟩
  have hR : VietorisRelations L W bx dm := by
    refine ⟨Subtype.ext V.rel.box_top, fun a b => Subtype.ext (V.rel.box_inf a b),
      fun D hD => Subtype.ext ?_, fun S => Subtype.ext ?_, fun a b => ?_, fun a b => ?_⟩
    · show V.box (L.sSup D) = V.frame.sSup _
      rw [V.rel.box_dirSup D hD]
      exact sSup_congr fun y => ⟨fun ⟨d, hd, hy⟩ => ⟨hy ▸ hbox d, d, hd, Subtype.ext hy⟩,
        fun ⟨_, d, hd, hy⟩ => ⟨d, hd, congrArg Subtype.val hy⟩⟩
    · show V.diam (L.sSup S) = V.frame.sSup _
      rw [V.rel.diam_sSup S]
      exact sSup_congr fun y => ⟨fun ⟨d, hd, hy⟩ => ⟨hy ▸ hdiam d, d, hd, Subtype.ext hy⟩,
        fun ⟨_, d, hd, hy⟩ => ⟨d, hd, congrArg Subtype.val hy⟩⟩
    · show V.frame.le (V.box (L.sup a b)) (V.frame.sSup _)
      refine V.frame.le_trans (V.rel.box_sup_le a b) (fsSup_mono fun y hy => ?_)
      rcases hy with rfl | rfl
      · exact ⟨hbox a, Or.inl rfl⟩
      · exact ⟨hdiam b, Or.inr rfl⟩
    · exact V.rel.box_inf_diam_le a b
  obtain ⟨hW, ⟨hWb, hWd⟩, _⟩ := V.univ W bx dm hR
  let incl : FrameHom W V.frame :=
    { toFun := fun x => x.1
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sSup := fun S => sSup_congr fun y =>
        ⟨fun ⟨h, hs⟩ => ⟨⟨y, h⟩, hs, rfl⟩, fun ⟨x, hx, e⟩ => ⟨e ▸ x.2, by subst e; exact hx⟩⟩ }
  obtain ⟨h0, _, huniq⟩ := V.univ V.frame V.box V.diam V.rel
  have e1 := huniq (homId _) (fun _ => rfl) (fun _ => rfl)
  have e2 := huniq (homComp incl hW) (fun a => by
      show (hW.toFun (V.box a)).1 = V.box a
      rw [hWb]) (fun a => by
      show (hW.toFun (V.diam a)).1 = V.diam a
      rw [hWd])
  intro x
  have : (hW.toFun x).1 = x := (e2 x).trans (e1 x).symm
  rw [← this]
  exact (hW.toFun x).2

theorem V_compact (V : VietorisFrame L) (hL : IsCompact L) : IsCompact V.frame := by
  intro S hS
  by_contra hno
  obtain ⟨M, hSM, hdown, hsup, htop, hbot, hprime⟩ := exists_prime S hno
  let k : L.Carrier := L.sSup (fun b => V.diam b ∈ M)
  obtain ⟨p, ⟨hpb, hpd⟩, _⟩ := V.univ PropFrame (ptB k) (ptD k) (pt_rel hL k)
  have hQ : ∀ x, p.toFun x → x ∉ M := by
    refine gen_all V (fun x => p.toFun x → x ∉ M) (fun _ => htop) ?_ ?_ ?_ ?_
    · intro x y hx hy hxy hm
      have h2 : p.toFun x ∧ p.toFun y := by
        have := p.map_inf x y
        rw [this] at hxy
        exact hxy
      rcases hprime x y hm with h | h
      · exact hx h2.1 h
      · exact hy h2.2 h
    · intro T hT hp hm
      rw [p.map_sSup] at hp
      obtain ⟨y, ⟨x, hx, rfl⟩, hpx⟩ := hp
      exact hT x hx hpx (hdown _ _ (V.frame.le_sSup hx) hm)
    · intro a hp hm
      rw [hpb] at hp
      let T : L.Carrier → Prop := fun y => y = a ∨ V.diam y ∈ M
      have hT : L.le L.top (L.sSup T) :=
        L.le_trans hp (fsup_le (L.le_sSup (Or.inl rfl)) (L.sSup_le fun b hb => L.le_sSup (Or.inr hb)))
      obtain ⟨F, hF, hcov⟩ := hL T hT
      have key : ∀ F : List L.Carrier, (∀ x ∈ F, T x) →
          ∃ b, V.diam b ∈ M ∧ L.le (L.listSup F) (L.sup a b) := by
        intro F
        induction F with
        | nil =>
          intro _
          refine ⟨L.bot, hdown _ _ ?_ hbot, fbot_le _⟩
          rw [Frame.bot, V.rel.diam_sSup]
          exact V.frame.sSup_le fun _ ⟨_, h, _⟩ => h.elim
        | cons x F ih =>
          intro hall
          obtain ⟨b, hb, hle⟩ := ih fun y hy => hall y (List.mem_cons_of_mem _ hy)
          rcases hall x (List.mem_cons_self ..) with rfl | hx
          · exact ⟨b, hb, fsup_le (fle_sup_left _ _) hle⟩
          · refine ⟨L.sup x b, hdown _ _ ?_ (hsup _ _ hx hb), ?_⟩
            · rw [Frame.sup, V.rel.diam_sSup]
              refine V.frame.sSup_le fun y ⟨z, hz, hy⟩ => ?_
              subst hy
              rcases hz with rfl | rfl
              · exact fle_sup_left _ _
              · exact fle_sup_right _ _
            · refine fsup_le (L.le_trans (fle_sup_left _ _) (fle_sup_right _ _)) ?_
              exact L.le_trans hle (fsup_mono (L.le_refl _) (fle_sup_right _ _))
      obtain ⟨b, hb, hle⟩ := key F hF
      apply htop
      refine hdown _ _ ?_ (hsup _ _ hm hb)
      rw [← V.rel.box_top]
      exact V.frame.le_trans (box_mono V.rel (L.le_trans hcov hle)) (V.rel.box_sup_le a b)
    · intro a hp hm
      rw [hpd] at hp
      exact hp (L.le_sSup hm)
  have h1 : p.toFun V.frame.top := by rw [p.map_top]; trivial
  have h2 : p.toFun (V.frame.sSup S) := hom_mono p hS h1
  rw [p.map_sSup] at h2
  obtain ⟨y, ⟨x, hx, rfl⟩, hpx⟩ := h2
  exact hQ x hpx (hSM x hx)

end OMA.X155w1A
namespace OMA.X155w1A
open OMA.S_mo_496372

section Construction

variable (L : Frame)

/-- generating covers of the Vietoris coverage (words are finite meets of generators;
`(true, a)` stands for `box a`, `(false, a)` for `diam a`). -/
inductive Ax : List (Bool × L.Carrier) → (List (Bool × L.Carrier) → Prop) → Prop
  | top : Ax [] (fun r => r = [(true, L.top)])
  | infl (a b : L.Carrier) : Ax [(true, L.inf a b)] (fun r => r = [(true, a), (true, b)])
  | infr (a b : L.Carrier) : Ax [(true, a), (true, b)] (fun r => r = [(true, L.inf a b)])
  | dir (D : L.Carrier → Prop) (hD : L.IsDirected D) :
      Ax [(true, L.sSup D)] (fun r => ∃ d, D d ∧ r = [(true, d)])
  | dsup (S : L.Carrier → Prop) : Ax [(false, L.sSup S)] (fun r => ∃ s, S s ∧ r = [(false, s)])
  | dmono (S : L.Carrier → Prop) (s : L.Carrier) (hs : S s) :
      Ax [(false, s)] (fun r => r = [(false, L.sSup S)])
  | bsup (a b : L.Carrier) :
      Ax [(true, L.sup a b)] (fun r => r = [(true, a)] ∨ r = [(false, b)])
  | bd (a b : L.Carrier) : Ax [(true, a), (false, b)] (fun r => r = [(false, L.inf a b)])

/-- word order: `w ≤ w'` when `w` has all the conjuncts of `w'`. -/
def wle (w w' : List (Bool × L.Carrier)) : Prop := ∀ g ∈ w', g ∈ w

def Sat (U : List (Bool × L.Carrier) → Prop) : Prop :=
  (∀ w w', wle L w w' → U w' → U w) ∧
  (∀ c lhs R, Ax L lhs R → (∀ r, R r → U (c ++ r)) → U (c ++ lhs))

def cl (A : List (Bool × L.Carrier) → Prop) (w : List (Bool × L.Carrier)) : Prop :=
  ∀ U, Sat L U → (∀ x, A x → U x) → U w

end Construction

section Construction2

variable {L : Frame}

lemma cl_sat (A : List (Bool × L.Carrier) → Prop) : Sat L (cl L A) :=
  ⟨fun w w' h hw' U hU hA => hU.1 w w' h (hw' U hU hA),
    fun c lhs R ax hR U hU hA => hU.2 c lhs R ax fun r hr => hR r hr U hU hA⟩

lemma sub_cl {A : List (Bool × L.Carrier) → Prop} {w} (h : A w) : cl L A w :=
  fun _ _ hA => hA w h

lemma cl_min {A U : List (Bool × L.Carrier) → Prop} (hU : Sat L U) (h : ∀ x, A x → U x) :
    ∀ w, cl L A w → U w := fun _ hw => hw U hU h

lemma wle_app_left (c w : List (Bool × L.Carrier)) : wle L (c ++ w) c :=
  fun _ hg => List.mem_append_left _ hg

lemma wle_app_right (c w : List (Bool × L.Carrier)) : wle L (c ++ w) w :=
  fun _ hg => List.mem_append_right _ hg

lemma wle_app_mono (c : List (Bool × L.Carrier)) {w w'} (h : wle L w w') :
    wle L (c ++ w) (c ++ w') := by
  intro g hg
  rcases List.mem_append.mp hg with h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (h g h1)

lemma wle_self_app (w : List (Bool × L.Carrier)) : wle L w (w ++ w) := by
  intro g hg
  rcases List.mem_append.mp hg with h1 | h1 <;> exact h1

lemma ax_apply {U : List (Bool × L.Carrier) → Prop} (hU : Sat L U) {lhs R} (ax : Ax L lhs R)
    (h : ∀ r, R r → U r) : U lhs :=
  hU.2 [] lhs R ax h

lemma ctx_sat {U : List (Bool × L.Carrier) → Prop} (hU : Sat L U) (c : List (Bool × L.Carrier)) :
    Sat L (fun w => U (c ++ w)) := by
  refine ⟨fun w w' h hw => hU.1 _ _ (wle_app_mono c h) hw, fun c' lhs R ax hR => ?_⟩
  have := hU.2 (c ++ c') lhs R ax fun r hr => by rw [List.append_assoc]; exact hR r hr
  rwa [List.append_assoc] at this

/-- the Vietoris frame, as the saturated sets of words. -/
def VF (L : Frame) : Frame where
  Carrier := {U : List (Bool × L.Carrier) → Prop // Sat L U}
  le U V := ∀ w, U.1 w → V.1 w
  le_refl _ _ h := h
  le_trans h1 h2 w hw := h2 w (h1 w hw)
  le_antisymm {U V} h1 h2 := Subtype.ext (funext fun w => propext ⟨h1 w, h2 w⟩)
  top := ⟨fun _ => True, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  le_top _ _ _ := trivial
  inf U V := ⟨fun w => U.1 w ∧ V.1 w,
    fun w w' h hw => ⟨U.2.1 w w' h hw.1, V.2.1 w w' h hw.2⟩,
    fun c lhs R ax hR => ⟨U.2.2 c lhs R ax fun r hr => (hR r hr).1,
      V.2.2 c lhs R ax fun r hr => (hR r hr).2⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf h1 h2 w hw := ⟨h1 w hw, h2 w hw⟩
  sSup S := ⟨cl L (fun w => ∃ U, S U ∧ U.1 w), cl_sat _⟩
  le_sSup {S x} hs w hw := sub_cl ⟨x, hs, hw⟩
  sSup_le {S z} h := cl_min z.2 fun w ⟨U, hU, hw⟩ => h U hU w hw
  inf_sSup_le x S := by
    intro w ⟨hxw, hw⟩
    let J := cl L (fun v => ∃ U : {U : List (Bool × L.Carrier) → Prop // Sat L U},
      (∃ s : {U : List (Bool × L.Carrier) → Prop // Sat L U}, S s ∧
        U = ⟨fun w => x.1 w ∧ s.1 w, fun w w' h hw => ⟨x.2.1 w w' h hw.1, s.2.1 w w' h hw.2⟩,
          fun c lhs R ax hR => ⟨x.2.2 c lhs R ax fun r hr => (hR r hr).1,
            s.2.2 c lhs R ax fun r hr => (hR r hr).2⟩⟩) ∧ U.1 v)
    have hJ : Sat L J := cl_sat _
    let U' : List (Bool × L.Carrier) → Prop := fun v => ∀ k, x.1 k → J (k ++ v)
    have hU' : Sat L U' := by
      refine ⟨fun v v' h hv k hk => hJ.1 _ _ (wle_app_mono k h) (hv k hk),
        fun c lhs R ax hR k hk => ?_⟩
      have := hJ.2 (k ++ c) lhs R ax fun r hr => by
        rw [List.append_assoc]; exact hR r hr k hk
      rwa [List.append_assoc] at this
    have := cl_min hU' (fun v ⟨U, hU, hv⟩ k hk => sub_cl ⟨_, ⟨U, hU, rfl⟩,
      x.2.1 _ _ (wle_app_left k v) hk, U.2.1 _ _ (wle_app_right k v) hv⟩) w hw w hxw
    exact hJ.1 _ _ (wle_self_app w) this

/-- closure of a single word. -/
def wcE (w : List (Bool × L.Carrier)) : (VF L).Carrier := ⟨cl L (fun v => v = w), cl_sat _⟩

lemma mem_wcE (w : List (Bool × L.Carrier)) : (wcE w).1 w := sub_cl rfl

lemma wcE_le {U : (VF L).Carrier} {w} (h : U.1 w) : (VF L).le (wcE w) U :=
  cl_min U.2 fun _ hv => hv ▸ h

lemma wcE_mul (w1 w2 v : List (Bool × L.Carrier)) (h1 : (wcE w1).1 v) (h2 : (wcE w2).1 v) :
    (wcE (w1 ++ w2)).1 v := by
  have hT := (wcE (L := L) (w1 ++ w2)).2
  have s1 := cl_min (A := fun u => u = w2) (ctx_sat hT w1)
    (fun u (hu : u = w2) => by rw [hu]; exact mem_wcE (w1 ++ w2)) v h2
  have s2 := cl_min (A := fun u => u = w1) (ctx_sat hT v) (fun u (hu : u = w1) => by
    rw [hu]
    refine hT.1 _ _ ?_ s1
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h) v h1
  exact hT.1 _ _ (wle_self_app v) s2

def vbox (a : L.Carrier) : (VF L).Carrier := wcE [(true, a)]

def vdiam (a : L.Carrier) : (VF L).Carrier := wcE [(false, a)]

lemma vf_rel : VietorisRelations L (VF L) vbox vdiam where
  box_top := by
    refine (VF L).le_antisymm (fun _ _ => trivial) (fun w _ => ?_)
    have h0 : (vbox (L := L) L.top).1 [] :=
      ax_apply (vbox L.top).2 Ax.top fun r hr => hr ▸ mem_wcE _
    exact (vbox L.top).2.1 w [] (fun _ h => absurd h List.not_mem_nil) h0
  box_inf a b := by
    refine (VF L).le_antisymm (fun w hw => ⟨?_, ?_⟩) (fun w hw => ?_)
    · refine wcE_le ?_ w hw
      exact ax_apply (vbox a).2 (Ax.infl a b) fun r hr => by
        subst hr
        exact (vbox a).2.1 _ [(true, a)] (fun g hg => by simp_all) (mem_wcE _)
    · refine wcE_le ?_ w hw
      exact ax_apply (vbox b).2 (Ax.infl a b) fun r hr => by
        subst hr
        exact (vbox b).2.1 _ [(true, b)] (fun g hg => by simp_all) (mem_wcE _)
    · have := wcE_mul _ _ w hw.1 hw.2
      refine wcE_le ?_ w this
      exact ax_apply (vbox _).2 (Ax.infr a b) fun r hr => hr ▸ mem_wcE _
  box_dirSup D hD := by
    refine (VF L).le_antisymm (wcE_le ?_) ((VF L).sSup_le fun y ⟨d, hd, hy⟩ => ?_)
    · exact ax_apply ((VF L).sSup _).2 (Ax.dir D hD) fun r ⟨d, hd, hr⟩ =>
        sub_cl ⟨vbox d, ⟨d, hd, rfl⟩, hr ▸ mem_wcE _⟩
    · subst hy
      refine wcE_le ?_
      have ax := Ax.infl (L := L) d (L.sSup D)
      rw [finf_eq_of_le (L.le_sSup hd)] at ax
      exact ax_apply (vbox _).2 ax fun r hr => by
        subst hr
        exact (vbox _).2.1 _ [(true, L.sSup D)] (fun g hg => by simp_all) (mem_wcE _)
  diam_sSup S := by
    refine (VF L).le_antisymm (wcE_le ?_) ((VF L).sSup_le fun y ⟨d, hd, hy⟩ => ?_)
    · exact ax_apply ((VF L).sSup _).2 (Ax.dsup S) fun r ⟨d, hd, hr⟩ =>
        sub_cl ⟨vdiam d, ⟨d, hd, rfl⟩, hr ▸ mem_wcE _⟩
    · subst hy
      exact wcE_le (ax_apply (vdiam _).2 (Ax.dmono S d hd) fun r hr => hr ▸ mem_wcE _)
  box_sup_le a b := by
    refine wcE_le ?_
    exact ax_apply ((VF L).sSup _).2 (Ax.bsup a b) fun r hr => by
      rcases hr with rfl | rfl
      · exact sub_cl ⟨vbox a, Or.inl rfl, mem_wcE _⟩
      · exact sub_cl ⟨vdiam b, Or.inr rfl, mem_wcE _⟩
  box_inf_diam_le a b := by
    intro w hw
    have := wcE_mul _ _ w hw.1 hw.2
    refine wcE_le ?_ w this
    exact ax_apply (vdiam _).2 (Ax.bd a b) fun r hr => hr ▸ mem_wcE _

end Construction2

end OMA.X155w1A
namespace OMA.X155w1A
open OMA.S_mo_496372

section Univ

variable {L M : Frame} (b d : L.Carrier → M.Carrier)

def genM : Bool × L.Carrier → M.Carrier
  | (true, a) => b a
  | (false, a) => d a

def ev : List (Bool × L.Carrier) → M.Carrier
  | [] => M.top
  | g :: w => M.inf (genM b d g) (ev w)

lemma ev_le_gen {w : List (Bool × L.Carrier)} {g} (h : g ∈ w) : M.le (ev b d w) (genM b d g) := by
  induction w with
  | nil => cases h
  | cons x w ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact M.inf_le_left _ _
    · exact M.le_trans (M.inf_le_right _ _) (ih h')

lemma le_ev {m : M.Carrier} {w : List (Bool × L.Carrier)} (h : ∀ g ∈ w, M.le m (genM b d g)) :
    M.le m (ev b d w) := by
  induction w with
  | nil => exact M.le_top m
  | cons x w ih =>
    exact M.le_inf (h x (List.mem_cons_self ..)) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

lemma ev_mono {w w' : List (Bool × L.Carrier)} (h : wle L w w') : M.le (ev b d w) (ev b d w') :=
  le_ev b d fun _ hg => ev_le_gen b d (h _ hg)

lemma inf_le_ev_app (w1 w2 : List (Bool × L.Carrier)) :
    M.le (M.inf (ev b d w1) (ev b d w2)) (ev b d (w1 ++ w2)) :=
  le_ev b d fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact M.le_trans (M.inf_le_left _ _) (ev_le_gen b d h)
    · exact M.le_trans (M.inf_le_right _ _) (ev_le_gen b d h)

lemma ev_single_ge (g : Bool × L.Carrier) : M.le (genM b d g) (ev b d [g]) :=
  le_ev b d fun g' hg' => by rcases List.mem_singleton.mp hg' with rfl; exact M.le_refl _

variable {b d}

lemma ax_sound (R : VietorisRelations L M b d) {lhs : List (Bool × L.Carrier)} {R'}
    (ax : Ax L lhs R') : M.le (ev b d lhs) (M.sSup fun m => ∃ r, R' r ∧ m = ev b d r) := by
  cases ax with
  | top =>
    refine fle_sSup_of ⟨_, rfl, rfl⟩ (le_ev b d fun g hg => ?_)
    rcases List.mem_singleton.mp hg with rfl
    show M.le M.top (b L.top)
    rw [R.box_top]; exact M.le_refl _
  | infl x y =>
    refine fle_sSup_of ⟨_, rfl, rfl⟩ (le_ev b d fun g hg => ?_)
    have h0 : M.le (ev b d [(true, L.inf x y)]) (M.inf (b x) (b y)) := by
      rw [← R.box_inf]; exact ev_le_gen b d (List.mem_singleton_self _)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact M.le_trans h0 (M.inf_le_left _ _)
    · rcases List.mem_singleton.mp hg with rfl
      exact M.le_trans h0 (M.inf_le_right _ _)
  | infr x y =>
    refine fle_sSup_of ⟨_, rfl, rfl⟩ (le_ev b d fun g hg => ?_)
    rcases List.mem_singleton.mp hg with rfl
    show M.le _ (b (L.inf x y))
    rw [R.box_inf]
    exact M.le_inf (ev_le_gen b d (g := (true, x)) (by simp)) (ev_le_gen b d (g := (true, y)) (by simp))
  | dir D hD =>
    refine M.le_trans (ev_le_gen b d (List.mem_singleton_self _)) ?_
    show M.le (b (L.sSup D)) _
    rw [R.box_dirSup D hD]
    exact M.sSup_le fun y ⟨e, he, hy⟩ => hy ▸ fle_sSup_of ⟨[(true, e)], ⟨e, he, rfl⟩, rfl⟩
      (ev_single_ge b d (true, e))
  | dsup S =>
    refine M.le_trans (ev_le_gen b d (List.mem_singleton_self _)) ?_
    show M.le (d (L.sSup S)) _
    rw [R.diam_sSup S]
    exact M.sSup_le fun y ⟨e, he, hy⟩ => hy ▸ fle_sSup_of ⟨[(false, e)], ⟨e, he, rfl⟩, rfl⟩
      (ev_single_ge b d (false, e))
  | dmono S s hs =>
    refine fle_sSup_of ⟨_, rfl, rfl⟩ (M.le_trans (ev_le_gen b d (List.mem_singleton_self _)) ?_)
    refine M.le_trans ?_ (ev_single_ge b d (false, L.sSup S))
    show M.le (d s) (d (L.sSup S))
    rw [R.diam_sSup S]
    exact M.le_sSup ⟨s, hs, rfl⟩
  | bsup x y =>
    refine M.le_trans (ev_le_gen b d (List.mem_singleton_self _)) ?_
    refine M.le_trans (R.box_sup_le x y) (fsup_le ?_ ?_)
    · exact fle_sSup_of ⟨[(true, x)], Or.inl rfl, rfl⟩ (ev_single_ge b d (true, x))
    · exact fle_sSup_of ⟨[(false, y)], Or.inr rfl, rfl⟩ (ev_single_ge b d (false, y))
  | bd x y =>
    refine fle_sSup_of ⟨_, rfl, rfl⟩ (le_ev b d fun g hg => ?_)
    rcases List.mem_singleton.mp hg with rfl
    refine M.le_trans (M.le_inf (ev_le_gen b d (g := (true, x)) (by simp))
      (ev_le_gen b d (g := (false, y)) (by simp))) (R.box_inf_diam_le x y)

lemma sat_le (R : VietorisRelations L M b d) (m : M.Carrier) :
    Sat L (fun w => M.le (ev b d w) m) := by
  refine ⟨fun w w' h hw' => M.le_trans (ev_mono b d h) hw', fun c lhs R' ax hR => ?_⟩
  refine M.le_trans (M.le_inf (ev_mono b d (wle_app_left c lhs)) (ev_mono b d (wle_app_right c lhs))) ?_
  refine M.le_trans (M.le_inf (M.inf_le_left _ _) (M.le_trans (M.inf_le_right _ _) (ax_sound R ax))) ?_
  refine M.le_trans (M.inf_sSup_le _ _) (M.sSup_le fun y ⟨s, ⟨r, hr, hs⟩, hy⟩ => ?_)
  subst hy; subst hs
  exact M.le_trans (inf_le_ev_app b d c r) (hR r hr)

variable (b d)

def hfun (U : (VF L).Carrier) : M.Carrier := M.sSup fun m => ∃ w, U.1 w ∧ m = ev b d w

def univHom (R : VietorisRelations L M b d) : FrameHom (VF L) M where
  toFun := hfun b d
  map_top := M.le_antisymm (M.le_top _) (M.le_sSup ⟨[], trivial, rfl⟩)
  map_inf U V := by
    refine M.le_antisymm (M.le_inf (fsSup_mono fun m ⟨w, hw, e⟩ => ⟨w, hw.1, e⟩)
      (fsSup_mono fun m ⟨w, hw, e⟩ => ⟨w, hw.2, e⟩)) ?_
    refine M.le_trans (M.inf_sSup_le _ _) (M.sSup_le fun y ⟨s, ⟨v, hv, hs⟩, hy⟩ => ?_)
    subst hy; subst hs
    refine M.le_trans (finf_comm _ _) (M.le_trans (M.inf_sSup_le _ _) ?_)
    refine M.sSup_le fun z ⟨t, ⟨u, hu, ht⟩, hz⟩ => ?_
    subst hz; subst ht
    refine M.le_trans (finf_comm _ _) (M.le_trans (inf_le_ev_app b d u v) ?_)
    exact M.le_sSup ⟨u ++ v, ⟨U.2.1 _ _ (wle_app_left u v) hu, V.2.1 _ _ (wle_app_right u v) hv⟩, rfl⟩
  map_sSup S := by
    refine M.le_antisymm (M.sSup_le fun m ⟨w, hw, e⟩ => ?_) (M.sSup_le fun y ⟨U, hU, hy⟩ => ?_)
    · subst e
      exact cl_min (sat_le R _) (fun x ⟨U, hU, hx⟩ =>
        M.le_trans (M.le_sSup ⟨x, hx, rfl⟩) (M.le_sSup ⟨U, hU, rfl⟩)) w hw
    · subst hy
      exact fsSup_mono fun m ⟨w, hw, e⟩ => ⟨w, sub_cl ⟨U, hU, hw⟩, e⟩

lemma hfun_gen (R : VietorisRelations L M b d) (g : Bool × L.Carrier) :
    hfun b d (wcE [g]) = genM b d g := by
  refine M.le_antisymm (M.sSup_le fun m ⟨w, hw, e⟩ => ?_)
    (M.le_trans (ev_single_ge b d g) (M.le_sSup ⟨[g], mem_wcE _, rfl⟩))
  subst e
  exact cl_min (A := fun v => v = [g]) (sat_le R _)
    (fun x hx => by rw [hx]; exact ev_le_gen b d (List.mem_singleton_self g)) w hw

lemma U_eq_sup (U : (VF L).Carrier) :
    U = (VF L).sSup (fun y => ∃ w, U.1 w ∧ y = wcE w) :=
  (VF L).le_antisymm (fun w hw => sub_cl ⟨wcE w, ⟨w, hw, rfl⟩, mem_wcE w⟩)
    ((VF L).sSup_le fun y ⟨w, hw, hy⟩ => hy ▸ wcE_le hw)

lemma wcE_cons (g : Bool × L.Carrier) (w : List (Bool × L.Carrier)) :
    wcE (g :: w) = (VF L).inf (wcE [g]) (wcE w) :=
  (VF L).le_antisymm
    (wcE_le ⟨(wcE [g]).2.1 _ [g] (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self ..) (mem_wcE _),
      (wcE w).2.1 _ w (fun x hx => List.mem_cons_of_mem _ hx) (mem_wcE _)⟩)
    (fun v hv => wcE_mul [g] w v hv.1 hv.2)

lemma wcE_nil : wcE (L := L) [] = (VF L).top :=
  (VF L).le_antisymm (fun _ _ => trivial)
    (fun w _ => (wcE []).2.1 w [] (fun _ h => absurd h List.not_mem_nil) (mem_wcE []))

lemma hom_wcE (h' : FrameHom (VF L) M) (hb' : ∀ a, h'.toFun (vbox a) = b a)
    (hd' : ∀ a, h'.toFun (vdiam a) = d a) : ∀ w, h'.toFun (wcE w) = ev b d w := by
  intro w
  induction w with
  | nil => rw [wcE_nil, h'.map_top]; rfl
  | cons g w ih =>
    rw [wcE_cons, h'.map_inf, ih]
    rcases g with ⟨_ | _, a⟩
    · show M.inf (h'.toFun (vdiam a)) _ = _
      rw [hd']; rfl
    · show M.inf (h'.toFun (vbox a)) _ = _
      rw [hb']; rfl

end Univ

def vfV (L : Frame) : VietorisFrame L where
  frame := VF L
  box := vbox
  diam := vdiam
  rel := vf_rel
  univ M b d R := by
    refine ⟨univHom b d R, ⟨fun a => hfun_gen b d R (true, a), fun a => hfun_gen b d R (false, a)⟩,
      fun h' hb' hd' x => ?_⟩
    calc h'.toFun x = h'.toFun ((VF L).sSup (fun y => ∃ w, x.1 w ∧ y = wcE w)) :=
          congrArg _ (U_eq_sup x)
      _ = M.sSup _ := h'.map_sSup _
      _ = hfun b d x := sSup_congr fun y =>
          ⟨fun ⟨z, ⟨w, hw, hz⟩, hy⟩ => ⟨w, hw, by rw [hy, hz, hom_wcE b d h' hb' hd']⟩,
           fun ⟨w, hw, hy⟩ => ⟨wcE w, ⟨w, hw, rfl⟩, by rw [hy, hom_wcE b d h' hb' hd']⟩⟩

end OMA.X155w1A

theorem OMA.solution : type_of% @OMA.S_mo_496372.main :=
  ⟨fun L => ⟨OMA.X155w1A.vfV L⟩,
    fun _ V => ⟨fun h => OMA.X155w1A.V_compact V h, OMA.X155w1A.compact_of_V V⟩,
    OMA.X155w1A.prop_compact, OMA.X155w1A.nat_not_compact⟩
