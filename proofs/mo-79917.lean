import OMAStatements.S_mo_79917
import Mathlib

/-!
# Collapse at the first uncountable full limit of Cohen forcing
Source: https://mathoverflow.net/questions/79917/full-support-iteration-of-semiproper-forcings
Credit: @Cameron-Lyons

The Boolean values below allow arbitrary earlier names, including
the length of the finite string at each coordinate. Each natural
number n has an antichain predicting bit n at every coordinate,
with earlier names for the predictions. If every request sees more
than ℵ₁ compatible cells in some row, color cells by recursion.

Otherwise list the compatible cells in each row by ω₁. At stage a
use the first free bit n of the current condition to contradict
the first prediction not yet addressed in row n. This computation
is entirely in the earlier algebra. The actual cell selected in
row n can never have been addressed. Hence each slot used in that
row lies in a countable initial segment. The last section turns
this counting argument into Boolean values for a covering function.
-/

namespace OMA.S_mo_79917

open Set Function
open scoped Classical

noncomputable section

/-! ## Boolean regions -/

section

variable {B I : Type} [CompleteBooleanAlgebra B] {p q b c : B}

theorem cut (h : ¬p ≤ q) : ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ qᶜ := by
  refine ⟨p ⊓ qᶜ,?_,inf_le_left,inf_le_right⟩
  intro e
  apply h
  have hn := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e)
  simpa using hn

theorem meet {f : I → B} (hp : p ≠ ⊥) (h : p ≤ ⨆ i, f i) :
    ∃ i, ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ f i := by
  have he : ∃ i, p ⊓ f i ≠ ⊥ := by
    by_contra! h0
    apply hp
    rw [← inf_eq_left.mpr h,inf_iSup_eq]
    exact le_bot_iff.mp (iSup_le fun i => (h0 i).le)
  obtain ⟨i,hi⟩ := he
  exact ⟨i,p ⊓ f i,hi,inf_le_left,inf_le_right⟩

theorem zeroPart (hp : p ≠ ⊥) (h : p ≤ b) (h' : p ≤ bᶜ) : False :=
  hp (le_bot_iff.mp (disjoint_compl_right h h'))

theorem noOverlap (hp : p ≠ ⊥) (h : p ≤ b) (h' : p ≤ c) (hd : Disjoint b c) : False :=
  hp (le_bot_iff.mp (hd h h'))

theorem same.shrink (h : same p b c) (e : q ≤ p) : same q b c := by
  unfold same at *
  rw [← inf_eq_left.mpr e,inf_assoc,h,← inf_assoc,inf_eq_left.mpr e]

theorem same.flip (h : same p b c) (h' : same p b cᶜ) : p = ⊥ := by
  have he : p ⊓ c = p ⊓ cᶜ := Eq.trans (Eq.symm h) h'
  have ho : p ⊓ c = ⊥ :=
    le_bot_iff.mp (disjoint_compl_right inf_le_right (he.le.trans inf_le_right))
  calc
    p = p ⊓ (c ⊔ cᶜ) := by simp
    _ = ⊥ := by rw [inf_sup_left,← he,ho,sup_idem]

end

/-! ## Mixing bits from earlier stages -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

theorem earlier.down (h : earlier C) {a b : K} {z : B} (he : a ≤ b)
    (hz : z ∈ C a) : z ∈ C b := h.1 he hz

theorem earlier.neg (h : earlier C) {a : K} {z : B} (hz : z ∈ C a) :
    zᶜ ∈ C a := (h.2 a).2.2.1 _ hz

theorem earlier.both (h : earlier C) {a : K} {z w : B} (hz : z ∈ C a)
    (hw : w ∈ C a) : z ⊓ w ∈ C a := ((h.2 a).2.2.2.1 _ hz _ hw).1

theorem earlier.any (h : earlier C) {a : K} {I : Type} {f : I → B}
    (hs : ∀ i, f i ∈ C a) : (⨆ i, f i) ∈ C a := (h.2 a).2.2.2.2 _ _ hs

def blend (u b c : B) := (u ⊓ b) ⊔ (uᶜ ⊓ c)

theorem earlier.mix (h : earlier C) {a : K} {u b c : B} (hu : u ∈ C a)
    (hb : b ∈ C a) (hc : c ∈ C a) : blend u b c ∈ C a :=
  ((h.2 a).2.2.2.1 _ (h.both hu hb) _ (h.both (h.neg hu) hc)).2

theorem swapBit {u b c z : B} (h : z ≤ u) : same z (blend u b c) b := by
  have hn : z ⊓ uᶜ = ⊥ := disjoint_iff.mp (disjoint_compl_right.mono_left h)
  unfold same blend
  rw [inf_sup_left,← inf_assoc,← inf_assoc,inf_eq_left.mpr h,hn,bot_inf_eq,sup_bot_eq]

theorem keepBit {u b c z : B} (h : Disjoint z u) : same z (blend u b c) c := by
  unfold same blend
  rw [inf_sup_left,← inf_assoc,← inf_assoc,disjoint_iff.mp h,
    inf_eq_left.mpr (le_compl_iff_disjoint_right.mpr h),bot_inf_eq,bot_sup_eq]

theorem same.follow {u a b c : B} (h : same u a b) (h' : same u b c) :
    same u a c := Eq.trans h h'

end

/-! ## Length names, padding and simultaneous one-bit extension -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

def move (m : ℕ) (l : K → ℕ → B) : K → ℕ → B :=
  fun a n => if m ≤ n then l a (n-m) else ⊥

omit [LinearOrder K] in
theorem moved (l : K → ℕ → B) (a : K) (n m : ℕ) :
    move m l a (m+n) = l a n := by simp [move]

omit [LinearOrder K] in
theorem shiftPartition {a : K} (hl : partitionB (l a)) (m : ℕ) :
    partitionB (move m l a) := by
  constructor
  · refine top_unique (hl.1.ge.trans (iSup_le fun n => ?_))
    exact (moved l a n m).ge.trans (le_iSup (move m l a) (m+n))
  intro i j hij
  unfold move
  split_ifs with hi hj hj
  · exact hl.2 (show i-m ≠ j-m by omega)
  · exact disjoint_bot_right
  · exact disjoint_bot_left
  · exact disjoint_bot_left

theorem shiftLegal (hc : earlier C) (h : legal C l t) (m : ℕ) : legal C (move m l) t := by
  refine ⟨fun a => shiftPartition (h.1 a) _,?_,h.2.2⟩
  intro a n
  unfold move
  split
  · exact h.2.1 a _
  · exact (hc.2 a).2.1

omit [LinearOrder K] in
theorem unpad {p : B} {m : ℕ} (h : fits x (move m l) t p) : fits x l t p := by
  intro a n i hi
  have ht := h a (m+n) i (by omega)
  rw [moved] at ht
  exact ht

theorem predictRow (hc : earlier C) (hf : fullLimit C x)
    (u : B) (hu : u ≠ ⊥) (n : ℕ) :
    ∃ f : K → B, (∀ a, f a ∈ C a) ∧ ∃ p : B, p ≠ ⊥ ∧ p ≤ u ∧
      ∀ a, same p (x a n) (f a) := by
  obtain ⟨l,t,hl,ht⟩ := hf.2 u hu
  obtain ⟨p,hp,e⟩ := hf.1 _ _ (shiftLegal hc hl (n+1))
  refine ⟨fun a => t a n,fun a => hl.2.2 a n,p,hp,ht _ (unpad e),?_⟩
  intro a
  have hs (m : ℕ) : same (p ⊓ l a m) (x a n) (t a n) := by
    have hv := e a (n+1+m) n (by omega)
    rw [moved] at hv
    exact hv
  unfold same at *
  have hpart := (hl.1 a).1
  calc
    p ⊓ x a n = (p ⊓ ⨆ m, l a m) ⊓ x a n := by rw [hpart,inf_top_eq]
    _ = (p ⊓ ⨆ m, l a m) ⊓ t a n := by
      rw [inf_iSup_eq,iSup_inf_eq,iSup_inf_eq]
      exact iSup_congr hs
    _ = p ⊓ t a n := by rw [hpart,inf_top_eq]

theorem appendBits (hc : earlier C) (hf : fullLimit C x)
    (hl : legal C l t) (f : K → ℕ → B) (he : ∀ a i, f a i ∈ C a) :
    ∃ p, p ≠ ⊥ ∧ fits x l t p ∧ ∀ a n, same (p ⊓ l a n) (x a n) (f a n) := by
  let g := fun a i => blend (l a i) (f a i) (t a i)
  have hg : legal C (move 1 l) g :=
    shiftLegal hc ⟨hl.1,hl.2.1,fun a i => hc.mix (hl.2.1 a i) (he a i) (hl.2.2 a i)⟩ 1
  obtain ⟨p,hp,hq⟩ := hf.1 _ _ hg
  refine ⟨p,hp,?_,?_⟩
  · intro a n i hi
    apply (unpad hq a n i hi).follow
    exact keepBit (((hl.1 a).2 hi.ne').mono_left inf_le_right)
  intro a n
  have hh := hq a (1+n) n (by omega)
  rw [moved] at hh
  exact hh.follow (swapBit inf_le_right)

end

/-! ## Selecting the first available cell -/

section

variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

def firstCell (f : I → B) (i : I) := f i ⊓ (⨆ j : Iio i, f j)ᶜ

theorem cellDisjoint (f : I → B) : Pairwise (fun i j => Disjoint (firstCell f i) (firstCell f j)) := by
  have aux (i j : I) (h : i < j) : Disjoint (firstCell f i) (firstCell f j) := by
    have hi : firstCell f i ≤ ⨆ k : Iio j, f k :=
      inf_le_left.trans (le_iSup (fun k : Iio j => f k) ⟨i,h⟩)
    exact (disjoint_compl_right.mono_left hi).mono_right inf_le_right
  intro i j h
  rcases lt_or_gt_of_ne h with h' | h'
  · exact aux i j h'
  exact (aux j i h').symm

theorem locate (hw : WellFounded ((· < ·) : I → I → Prop))
    {f : I → B} {p : B} (hp : p ≠ ⊥) (i : I) (hi : p ≤ f i) :
    ∃ j, j ≤ i ∧ ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ firstCell f j := by
  let S := {j | p ⊓ f j ≠ ⊥}
  have h : i ∈ S := by simpa only [S,mem_ofPred_eq,inf_eq_left.mpr hi] using hp
  obtain ⟨j,hj,hmin⟩ := hw.has_min S ⟨i,h⟩
  refine ⟨j,le_of_not_gt (hmin i h),p ⊓ f j,hj,inf_le_left,le_inf inf_le_right ?_⟩
  refine inf_le_left.trans (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_))
  rw [inf_iSup_eq]
  refine le_bot_iff.mp (iSup_le fun k => ?_)
  exact (not_ne_iff.mp fun he => hmin k.val he k.property).le

theorem pickFirst (hw : WellFounded ((· < ·) : I → I → Prop)) (f : I → B)
    (e : (⨆ i, f i) = ⊤) : partitionB (firstCell f) := by
  refine ⟨?_,cellDisjoint _⟩
  by_contra h
  obtain ⟨p,hp,_,hu⟩ := cut (mt top_unique h)
  obtain ⟨i,z,hz,hzp,hzi⟩ := meet hp (f := f) (by rw [e]; exact le_top)
  obtain ⟨j,_,y,hy,hyz,hyj⟩ := locate hw hz i hzi
  exact zeroPart hy (hyj.trans (le_iSup _ j)) (hyz.trans (hzp.trans hu))

end

/-! ## A maximal antichain of predictions for each row -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

def forecasting (C : K → Set B) (x : K → ℕ → B)
    (A : ℕ → J → B) (g : ℕ → J → K → B) :=
  (∀ n, partitionB (A n)) ∧ (∀ n j a, g n j a ∈ C a) ∧
  ∀ n j a, same (A n j) (x a n) (g n j a)

theorem forecasts (hn : Nonempty K) (hc : earlier C) (hf : fullLimit C x)
    (h : requests d k) :
    ∃ A : ℕ → J → B, ∃ g, forecasting C x A g := by
  have rows (n : ℕ) (j : J) := predictRow hc hf (d j) (h.2.2.1 j) n
  choose g hg w hw hw' he using rows
  have cov (n : ℕ) : (⨆ j, w n j) = ⊤ := by
    by_contra hne
    obtain ⟨p,hp,_,hl⟩ := cut (mt top_unique hne)
    obtain ⟨j,hj,_⟩ := h.2.2.2 p hp hn.some
    exact zeroPart (hw n j) (le_iSup (w n) j) ((hw' n j).trans (hj.trans hl))
  exact ⟨fun n => firstCell (w n),g,fun n => pickFirst h.1 _ (cov n),hg,
    fun n j a => (he n j a).shrink inf_le_left⟩

end

/-! ## The case with many compatible cells -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

def listed (A : ℕ → J → B) (p : B) :=
  ∀ n, ∃ f : K → J, ∀ j, p ⊓ A n j ≠ ⊥ → j ∈ range f

def widely (A : ℕ → J → B) (K : Type) (p : B) :=
  ∃ n, ∀ f : K → J, ∃ j, p ⊓ A n j ≠ ⊥ ∧ j ∉ range f

omit [LinearOrder K] [LinearOrder J] in
theorem alternatives (A : ℕ → J → B) (K : Type) (p : B) :
    listed (K := K) A p ∨ widely A K p := by
  unfold listed widely
  by_cases h : ∀ n, ∃ f : K → J, ∀ j, p ⊓ A n j ≠ ⊥ → j ∈ range f
  · exact Or.inl h
  push Not at h
  exact Or.inr h

omit [LinearOrder K] in
theorem allocate {A : ℕ → J → B} (h : requests d k) {u : B}
    (hw : ∀ j, d j ≤ u → widely A K (d j)) :
    ∃ a : J → ℕ × J, ∀ j, d j ≤ u →
      d j ⊓ A (a j).1 (a j).2 ≠ ⊥ ∧ ∀ i < j, (a j).2 ≠ (a i).2 := by
  have aux (j : J) (v : ∀ i, i < j → ℕ × J) :
      ∃ w : ℕ × J, d j ≤ u →
        d j ⊓ A w.1 w.2 ≠ ⊥ ∧ ∀ i (hi : i < j), w.2 ≠ (v i hi).2 := by
    by_cases he : d j ≤ u
    · obtain ⟨f,hf⟩ := h.2.1 j
      let b : J → J := fun i => if h : i < j then (v i h).2 else j
      obtain ⟨n,hn⟩ := hw j he
      obtain ⟨t,ht,ht'⟩ := hn (b ∘ f)
      refine ⟨(n,t),fun _ => ⟨ht,?_⟩⟩
      intro i hi eq
      obtain ⟨z,hz⟩ := hf hi
      apply ht'
      refine ⟨z,?_⟩
      rw [comp_apply,hz]
      exact (dif_pos hi).trans eq.symm
    exact ⟨(0,j),fun he' => (he he').elim⟩
  choose F hF using aux
  let a := h.1.fix (C := fun _ => ℕ × J) F
  refine ⟨a,?_⟩
  intro j hj
  have eq : a j = F j (fun i _ => a i) := h.1.fix_eq _ _
  rw [eq]
  exact hF j _ hj

end

/-! ## Coloring the cells by the target ordinals -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

omit [LinearOrder K] in
theorem many {A : ℕ → J → B} (ha : ∀ n, partitionB (A n)) (h : requests d k)
    {u : B} (hw : ∀ j, d j ≤ u → widely A K (d j)) : collapse K u := by
  obtain ⟨a,he⟩ := allocate h hw
  let T := fun (n : ℕ) (b : K) => {j | d j ≤ u ∧ (a j).1 = n ∧ k j = b}
  let w := fun n b => ⨆ j : T n b, A n (a j).2
  have inj (i j : J) (hi : d i ≤ u) (hj : d j ≤ u) (eq : (a i).2 = (a j).2) : i = j := by
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((he j hj).2 i h' eq.symm).elim
    · exact h'
    exact ((he i hi).2 j h' eq).elim
  refine ⟨w,?_,?_⟩
  · intro n b c hbc
    apply disjoint_iff.mpr
    by_contra hn
    obtain ⟨i,p,hp,hp',hpi⟩ := meet (f := fun j : T n b => A n (a j).2) hn inf_le_left
    obtain ⟨j,q,hq,hqp,hqj⟩ := meet (f := fun j : T n c => A n (a j).2) hp
      (hp'.trans inf_le_right)
    apply noOverlap hq (hqp.trans hpi) hqj
    apply (ha n).2
    intro eq
    have hij := inj i j i.property.1 j.property.1 eq
    exact hbc (i.property.2.2.symm.trans ((congrArg k hij).trans j.property.2.2))
  intro b
  by_contra hn
  obtain ⟨p,hp,hpu,hp'⟩ := cut hn
  obtain ⟨j,hj,hk⟩ := h.2.2.2 p hp b
  have hv : A (a j).1 (a j).2 ≤ w (a j).1 b :=
    le_iSup (fun i : T (a j).1 b => A (a j).1 (a i).2) ⟨j,hj.trans hpu,rfl,hk⟩
  exact zeroPart (he j (hj.trans hpu)).1
    (inf_le_right.trans (hv.trans (le_iSup (fun n => w n b) _)))
    (inf_le_left.trans (hj.trans hp'))

end

/-! ## First unused slots along the iteration -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

def unused (S : K → ℕ → K → B) (a : K) (n : ℕ) (b : K) :=
  (⨆ i : Iio a, S i n b)ᶜ

def orderedSlots (l : K → ℕ → B) (S : K → ℕ → K → B) :=
  ∀ a n b, S a n b = l a n ⊓ firstCell (unused S a n) b

theorem schedule (hk : firstUncountable K) (hc : earlier C) (hl : legal C l t) :
    ∃ S, orderedSlots l S ∧ ∀ a n b, S a n b ∈ C a := by
  let step := fun (a : K) (rec : ∀ i, i < a → ℕ → K → B) (n : ℕ) (b : K) =>
    l a n ⊓ firstCell (fun j => (⨆ i : Iio a, rec i i.property n j)ᶜ) b
  let S := hk.1.fix (C := fun _ => ℕ → K → B) step
  have eq : orderedSlots l S := by
    intro a n b
    have ha : S a = step a (fun i _ => S i) := hk.1.fix_eq _ _
    rw [ha]
    rfl
  refine ⟨S,eq,?_⟩
  intro a
  induction a using hk.1.induction with
  | h a ih =>
    intro n b
    have u (j : K) : unused S a n j ∈ C a :=
      hc.neg (hc.any fun i : Iio a => hc.down i.property.le (ih i i.property n j))
    rw [eq a n b]
    exact hc.both (hl.2.1 a n) (hc.both (u b) (hc.neg (hc.any fun i : Iio b => u i)))

variable {S : K → ℕ → K → B}

theorem orderedSlots.once (h : orderedSlots l S) (n : ℕ) (b : K) :
    Pairwise (fun a a' => Disjoint (S a n b) (S a' n b)) := by
  have aux (a a' : K) (he : a < a') : Disjoint (S a n b) (S a' n b) := by
    have hu : S a' n b ≤ unused S a' n b := by
      rw [h a' n b]
      exact inf_le_right.trans inf_le_left
    have hv : S a n b ≤ ⨆ i : Iio a', S i n b :=
      le_iSup (fun i : Iio a' => S i n b) ⟨a,he⟩
    exact (disjoint_compl_right.mono_left hv).mono_right hu
  intro a a' hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact aux _ _ hl
  exact (aux _ _ hl).symm

theorem orderedSlots.unique (h : orderedSlots l S) (a : K) (n : ℕ) :
    Pairwise (fun i j => Disjoint (S a n i) (S a n j)) := by
  intro i j hne
  rw [h a n i,h a n j]
  exact ((cellDisjoint _ hne).mono_left inf_le_right).mono_right inf_le_right

theorem orderedSlots.cover (h : orderedSlots l S) (hk : firstUncountable K)
    {p : B} {a : K} {n : ℕ} (hp : p ≠ ⊥) (hl : p ≤ l a n) (b : K)
    (hfree : ∀ i, Disjoint p (S i n b)) :
    ∃ j, j ≤ b ∧ ∃ z : B, z ≠ ⊥ ∧ z ≤ p ∧ z ≤ S a n j := by
  have hu : p ≤ unused S a n b := by
    apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff,inf_iSup_eq]
    exact le_bot_iff.mp (iSup_le fun i => (disjoint_iff.mp (hfree i)).le)
  obtain ⟨j,hj,z,hz,hzp,hzj⟩ := locate hk.1 hp b hu
  refine ⟨j,hj,z,hz,hzp,?_⟩
  rw [h a n j]
  exact le_inf (hzp.trans hl) hzj

end

/-! ## Refuting the allotted prediction by the first free bit -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

omit [LinearOrder K] in
theorem readPiece (s h : K → B) (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    {z : B} {b : K} (hz : z ≤ s b) :
    same z (⨆ j, s j ⊓ h j) (h b) := by
  unfold same
  refine le_antisymm ?_ ?_
  · rw [inf_iSup_eq]
    apply iSup_le
    intro i
    by_cases e : b = i
    · rw [← e]
      exact inf_le_inf le_rfl inf_le_right
    rw [← inf_assoc,disjoint_iff.mp ((hs e).mono_left hz),bot_inf_eq]
    exact bot_le
  exact le_inf inf_le_left ((inf_le_inf hz le_rfl).trans
    (le_iSup (fun i => s i ⊓ h i) b))

omit [LinearOrder J] in
theorem defeat {A : ℕ → J → B} {g : ℕ → J → K → B}
    (hc : earlier C) (hf : fullLimit C x) (hg : forecasting C x A g)
    (hl : legal C l t) {S : K → ℕ → K → B} (hs : orderedSlots l S)
    (ht : ∀ a n b, S a n b ∈ C a) (f : ℕ → K → J) :
    ∃ p, p ≠ ⊥ ∧ fits x l t p ∧
      ∀ n b a, Disjoint (p ⊓ A n (f n b)) (S a n b) := by
  let bit := fun a n => ⨆ b, S a n b ⊓ (g n (f n b) a)ᶜ
  have hb (a : K) (n : ℕ) : bit a n ∈ C a := hc.any fun b =>
    hc.both (ht a n b) (hc.neg (hg.2.1 n (f n b) a))
  obtain ⟨p,hp,hfit,he⟩ := appendBits hc hf hl bit hb
  refine ⟨p,hp,hfit,?_⟩
  intro n b a
  apply disjoint_iff.mpr
  let z := p ⊓ A n (f n b) ⊓ S a n b
  have hz : z ≤ S a n b := inf_le_right
  have hl' : z ≤ l a n := by
    apply hz.trans
    rw [hs a n b]
    exact inf_le_left
  have hbit : same z (bit a n) (g n (f n b) a)ᶜ :=
    readPiece (S a n) (fun b => (g n (f n b) a)ᶜ) (hs.unique a n) hz
  have hreal : same z (x a n) (g n (f n b) a) :=
    (hg.2.2 n (f n b) a).shrink (inf_le_left.trans inf_le_right)
  exact hreal.flip (((he a n).shrink (le_inf (inf_le_left.trans inf_le_left) hl')).follow hbit)

end

/-! ## The case of short lists and the explicit countable cover -/

section

variable {K J B : Type} [LinearOrder K] [LinearOrder J] [CompleteBooleanAlgebra B]
variable {C : K → Set B} {x l t : K → ℕ → B} {d : J → B} {k : J → K}

omit [LinearOrder J] in
theorem shortList {A : ℕ → J → B} (ha : ∀ n, partitionB (A n))
    (hk : firstUncountable K) {p : B} (hs : listed (K := K) A p) :
    ∃ f : ℕ → K → J, ∃ D : ℕ → K → B,
      (∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j))) ∧
      (∀ n b, D n b ≤ A n (f n b)) ∧ ∀ n, p ≤ ⨆ b, D n b := by
  choose f hf using hs
  let U := fun n b => A n (f n b)
  refine ⟨f,fun n => firstCell (U n),fun n => cellDisjoint _,fun _ _ => inf_le_left,?_⟩
  intro n
  by_contra h
  obtain ⟨q,hq,hqp,hq'⟩ := cut h
  obtain ⟨j,z,hz,hzq,hzj⟩ := meet hq (f := A n) (by rw [(ha n).1]; exact le_top)
  have hj : p ⊓ A n j ≠ ⊥ := fun e => hz
    (le_bot_iff.mp ((le_inf (hzq.trans hqp) hzj).trans e.le))
  obtain ⟨b,rfl⟩ := hf n j hj
  obtain ⟨i,_,v,hv,hvz,hvi⟩ := locate hk.1 (f := U n) hz b hzj
  exact zeroPart hv (hvi.trans (le_iSup _ _)) (hvz.trans (hzq.trans hq'))

variable {D : ℕ → K → B} {S : K → ℕ → K → B}

def address (D : ℕ → K → B) (S : K → ℕ → K → B) (s : K → ℕ → K)
    (j : ℕ) (a : K) : B :=
  ⨆ b, D (Nat.unpair j).1 b ⊓ S a (Nat.unpair j).1 (s b (Nat.unpair j).2)

theorem separate (hd : ∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j)))
    (hs : orderedSlots l S) (s : K → ℕ → K) (j : ℕ) :
    Pairwise (fun a b => Disjoint (address D S s j a) (address D S s j b)) := by
  intro a b hab
  apply disjoint_iff.mpr
  by_contra he
  let n := (Nat.unpair j).1
  let m := (Nat.unpair j).2
  obtain ⟨c,p,hp,hp',hpc⟩ := meet (f := fun i => D n i ⊓ S a n (s i m)) he inf_le_left
  obtain ⟨d,q,hq,hqp,hqd⟩ := meet (f := fun i => D n i ⊓ S b n (s i m))
    hp (hp'.trans inf_le_right)
  have hqc := hqp.trans hpc
  by_cases h : c = d
  · subst d
    exact noOverlap hq (hqc.trans inf_le_right) (hqd.trans inf_le_right)
      (hs.once n (s c m) hab)
  exact noOverlap hq (hqc.trans inf_le_left) (hqd.trans inf_le_left) (hd n h)

theorem numberSlots (hk : firstUncountable K) (hl : legal C l t)
    (hs : orderedSlots l S) {p : B} (hd : ∀ n, Pairwise (fun i j => Disjoint (D n i) (D n j)))
    (hcov : ∀ n, p ≤ ⨆ b, D n b)
    (hfree : ∀ n b a, Disjoint (p ⊓ D n b) (S a n b)) : collapse K p := by
  choose s he using fun b => (hk.2.1 b).exists_eq_range ⟨b,le_rfl⟩
  refine ⟨address D S s,separate hd hs s,?_⟩
  intro a
  by_contra h
  obtain ⟨z,hz,hzp,hz'⟩ := cut h
  obtain ⟨n,y,hy,hyz,hyn⟩ := meet hz (f := l a) (by rw [(hl.1 a).1]; exact le_top)
  obtain ⟨b,w,hw,hwy,hwb⟩ := meet hy ((hyz.trans hzp).trans (hcov n))
  have hwp : w ≤ p ⊓ D n b := le_inf (hwy.trans (hyz.trans hzp)) hwb
  obtain ⟨i,hi,v,hv,hvw,hvi⟩ := hs.cover hk hw (hwy.trans hyn) b
    (fun j => (hfree n b j).mono_left hwp)
  have hi' : i ∈ range (s b) := he b ▸ (show i ∈ Iic b from hi)
  obtain ⟨m,hm⟩ := hi'
  have hval : v ≤ address D S s (Nat.pair n m) a := by
    unfold address
    rw [Nat.unpair_pair]
    refine le_iSup_of_le b (le_inf (hvw.trans hwb) ?_)
    simpa only [hm] using hvi
  exact zeroPart hv (hval.trans (le_iSup (fun j => address D S s j a) _))
    (hvw.trans (hwy.trans (hyz.trans hz')))

end

end

end OMA.S_mo_79917

open OMA.S_mo_79917 Set

theorem OMA.solution : type_of% @OMA.S_mo_79917.main := by
  intro K J B _ _ _ _ C x d k hk hc hf hr u hu
  have hn : Nonempty K := by
    by_contra h
    exact hk.2.2 (Set.countable_empty.mono fun i _ => (h ⟨i⟩).elim)
  obtain ⟨A,g,hg⟩ := forecasts hn hc hf hr
  by_cases h : ∀ j, d j ≤ u → widely A K (d j)
  · exact ⟨u,hu,le_rfl,many hg.1 hr h⟩
  push Not at h
  obtain ⟨j,hj,hsmall⟩ := h
  obtain ⟨f,D,hd,he,hcov⟩ := shortList hg.1 hk ((alternatives A K (d j)).resolve_right hsmall)
  obtain ⟨l,t,hl,hfit⟩ := hf.2 (d j) (hr.2.2.1 j)
  obtain ⟨S,hs,ht⟩ := schedule hk hc hl
  obtain ⟨p,hp,hp',hdef⟩ := defeat hc hf hg hl hs ht f
  have pd := hfit p hp'
  refine ⟨p,hp,pd.trans hj,numberSlots hk hl hs hd (fun n => pd.trans (hcov n)) ?_⟩
  exact fun n b a => (hdef n b a).mono_left (inf_le_inf le_rfl (he n b))
