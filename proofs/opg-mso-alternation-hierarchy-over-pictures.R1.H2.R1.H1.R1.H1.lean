import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @William7743
/-
# Locality of first-order sentences over finite square pictures

This is a direct grid version of Hanf locality. Compare capped counts of
window tests and mark each assigned variable by one extra singleton set.
A point can be matched by a point with the same double-radius view. Only
centres within the smaller radius notice the new mark. Translation matches
those centres and their windows both before and after the change, including
at the boundary. Reserving the size of one square in the old count cap
therefore suffices to recover the smaller capped counts.

Induct on the first-order formula, with no restriction on the side lengths.
Finally index all tests and bounded thresholds by a finite type and use
their answer vectors to define the required Boolean function.
-/

namespace GridLocality

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open Finset
open scoped Classical

noncomputable section

section

abbrev Off (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev View (d : ℕ) (V : Type) := Off d × Off d → V → Prop

variable {d D n m : ℕ} {V W : Type} {p x : Pixel n} {q y : Pixel m}
  {X : Pixel n → V} {Y : Pixel m → V}

def view (d : ℕ) (X : Pixel n → V) (p : Pixel n) : View d V :=
  fun o z => ∃ x : Pixel n, p.1.val + o.1.1.val = x.1.val + o.1.2.val ∧
    p.2.val + o.2.1.val = x.2.val + o.2.2.val ∧ X x = z

def Near (d : ℕ) (p x : Pixel n) : Prop :=
  x.1.val ≤ p.1.val + d ∧ p.1.val ≤ x.1.val + d ∧
  x.2.val ≤ p.2.val + d ∧ p.2.val ≤ x.2.val + d

/-- The displacement of x from p is the displacement of y from q. -/
def Aligned (p : Pixel n) (q : Pixel m) (x : Pixel n) (y : Pixel m) : Prop :=
  x.1.val + q.1.val = y.1.val + p.1.val ∧ x.2.val + q.2.val = y.2.val + p.2.val

lemma Aligned.flip (a : Aligned p q x y) : Aligned q p y x :=
  ⟨a.1.symm, a.2.symm⟩

lemma Aligned.near (a : Aligned p q x y) (h : Near d p x) : Near d q y := by
  unfold Aligned at a
  unfold Near at *
  omega

lemma Aligned.centre (a : Aligned p q x y) (h : x = p) : y = q := by
  subst x
  unfold Aligned at a
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma match_point (h : view d X p = view d Y q) (b : Near d p x) :
    ∃ y, Aligned p q x y ∧ X x = Y y := by
  unfold Near at b
  let o : Off d × Off d :=
    ((⟨x.1.val - p.1.val, by omega⟩, ⟨p.1.val - x.1.val, by omega⟩),
     (⟨x.2.val - p.2.val, by omega⟩, ⟨p.2.val - x.2.val, by omega⟩))
  have hit : view d X p o (X x) := ⟨x, by dsimp [o]; omega, by dsimp [o]; omega, rfl⟩
  rw [h] at hit
  obtain ⟨y, hi, hj, hv⟩ := hit
  dsimp [o] at hi hj
  exact ⟨y, by unfold Aligned; omega, hv.symm⟩

lemma view_le (g : ∀ x, Near d p x → ∃ y, Aligned p q x y ∧ X x = Y y) :
    view d X p ≤ view d Y q := by
  rintro o z ⟨x, hi, hj, hv⟩
  obtain ⟨y, a, hy⟩ := g x (by unfold Near; omega)
  unfold Aligned at a
  exact ⟨y, by omega, by omega, hy.symm.trans hv⟩

lemma on_subwindow {U : Pixel n → W} {Z : Pixel m → W}
    (h : view D X p = view D Y q) (a : Aligned p q x y)
    (b : Near (D-d) p x) (hd : d ≤ D)
    (g : ∀ u v, Aligned p q u v → X u = Y v → U u = Z v) :
    view d U x = view d Z y := by
  have b' := a.near b
  apply le_antisymm
  · apply view_le
    intro u hu
    obtain ⟨v, av, hv⟩ := match_point (x := u) h (by unfold Near at b hu ⊢; omega)
    refine ⟨v, ?_, g u v av hv⟩
    unfold Aligned at *
    omega
  · apply view_le
    intro v hv
    obtain ⟨u, au, hu⟩ := match_point (x := v) h.symm (by unfold Near at b' hv ⊢; omega)
    refine ⟨u, ?_, (g u v au.flip hu.symm).symm⟩
    unfold Aligned at *
    omega

lemma restrict_view (hd : d ≤ D) (h : view D X p = view D Y q) (g : V → W) :
    view d (g ∘ X) p = view d (g ∘ Y) q :=
  on_subwindow h ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩ (by unfold Near; omega) hd
    (fun _ _ _ he => congrArg g he)

end

section

variable {d D t T n m : ℕ} {V W : Type} {X : Pixel n → V} {Y : Pixel m → V}

def tally {A : Type} [Fintype A] (P : A → Prop) : ℕ :=
  (univ.filter P).card

def Agree (d T : ℕ) (X : Pixel n → V) (Y : Pixel m → V) : Prop :=
  ∀ f : View d V → Prop,
    min T (tally fun p => f (view d X p)) = min T (tally fun q => f (view d Y q))

lemma Agree.symm (h : Agree d T X Y) : Agree d T Y X :=
  fun f => (h f).symm

lemma tally_mono {A : Type} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : tally P ≤ tally Q := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ a, h a (mem_filter.mp ha).2⟩

lemma Agree.transfer_le (h : Agree d T X Y) {P : Pixel n → Prop} {Q : Pixel m → Prop}
    (g : ∀ p q, view d X p = view d Y q → P p → Q q) :
    min T (tally P) ≤ min T (tally Q) := by
  let f : View d V → Prop := fun w => ∃ p, view d X p = w ∧ P p
  refine le_trans ?_ ((h f).le.trans ?_)
  · exact min_le_min_left _ (tally_mono fun p hp => ⟨p, rfl, hp⟩)
  · apply min_le_min_left
    apply tally_mono
    rintro q ⟨p, he, hp⟩
    exact g p q he hp

lemma Agree.transfer (h : Agree d T X Y) {P : Pixel n → Prop} {Q : Pixel m → Prop}
    (g : ∀ p q, view d X p = view d Y q → (P p ↔ Q q)) :
    min T (tally P) = min T (tally Q) :=
  le_antisymm (h.transfer_le fun p q he => (g p q he).mp)
    (h.symm.transfer_le fun q p he => (g p q he.symm).mpr)

lemma Agree.mono (h : Agree D T X Y) (hd : d ≤ D) (ht : t ≤ T) : Agree d t X Y := by
  intro f
  have e : min T (tally fun p => f (view d X p)) =
      min T (tally fun q => f (view d Y q)) := by
    apply h.transfer
    intro p q he
    exact Iff.of_eq (congrArg f (restrict_view hd he id))
  omega

lemma tally_pos {A : Type} [Fintype A] {P : A → Prop} :
    0 < tally P ↔ ∃ a, P a := by
  simp [tally, card_pos, Finset.Nonempty]

lemma Agree.find (h : Agree d T X Y) (ht : 0 < T) (p : Pixel n) :
    ∃ q, view d X p = view d Y q := by
  have hh := h (fun w => view d X p = w)
  have hp : 0 < tally (fun x => view d X p = view d X x) :=
    tally_pos.mpr ⟨p, rfl⟩
  have hq : 0 < tally (fun y => view d X p = view d Y y) := by omega
  exact tally_pos.mp hq

end

section

variable {n m d : ℕ} {V : Type} {p : Pixel n} {q : Pixel m}
  {X : Pixel n → V} {Y : Pixel m → V}

def volume (d : ℕ) := (2*d+1)^2

lemma tally_compare {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {P : A → Prop} {Q : B → Prop} (R : A → B → Prop)
    (maps : ∀ a, P a → ∃ b, Q b ∧ R a b)
    (inj : ∀ a a' b, R a b → R a' b → a = a') :
    tally P ≤ tally Q := by
  choose! f hf hr using maps
  apply card_le_card_of_injOn f
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, hf a (mem_filter.mp ha).2⟩
  · intro a ha a' ha' he
    exact inj a a' (f a') (he ▸ hr a (mem_filter.mp ha).2) (hr a' (mem_filter.mp ha').2)

lemma near_bound (p : Pixel n) (d : ℕ) (P : Pixel n → Prop) :
    tally (fun x => Near d p x ∧ P x) ≤ volume d := by
  let B := Fin (2*d+1) × Fin (2*d+1)
  have hb : tally (fun _ : B => True) = volume d := by
    simp [B, tally, volume, sq]
  rw [← hb]
  refine tally_compare (fun x (b : B) =>
    x.1.val + d = b.1.val + p.1.val ∧ x.2.val + d = b.2.val + p.2.val) ?_ ?_
  · rintro x ⟨hx, _⟩
    unfold Near at hx
    refine ⟨(⟨x.1.val + d - p.1.val, by omega⟩,
      ⟨x.2.val + d - p.2.val, by omega⟩), trivial, ?_⟩
    dsimp
    omega
  · intro x x' b h h'
    apply Prod.ext <;> apply Fin.ext <;> omega

lemma near_count_le (h : view (2*d) X p = view (2*d) Y q)
    {P : Pixel n → Prop} {Q : Pixel m → Prop}
    (g : ∀ x y, Near d p x → Aligned p q x y → P x → Q y) :
    tally (fun x => Near d p x ∧ P x) ≤ tally (fun y => Near d q y ∧ Q y) := by
  have : Nonempty (Pixel m) := ⟨q⟩
  apply tally_compare (Aligned p q)
  · rintro x ⟨hx, hp⟩
    obtain ⟨y, a, _⟩ := match_point (x := x) h (by unfold Near at hx ⊢; omega)
    exact ⟨y, ⟨a.near hx, g x y hx a hp⟩, a⟩
  · intro x x' y h h'
    unfold Aligned at h h'
    apply Prod.ext <;> apply Fin.ext <;> omega

lemma near_count (h : view (2*d) X p = view (2*d) Y q)
    {P : Pixel n → Prop} {Q : Pixel m → Prop}
    (g : ∀ x y, Near d p x → Aligned p q x y → (P x ↔ Q y)) :
    tally (fun x => Near d p x ∧ P x) = tally (fun y => Near d q y ∧ Q y) :=
  le_antisymm (near_count_le h fun x y b a => (g x y b a).mp)
    (near_count_le h.symm fun y x b a => (g x y (a.near b) a.flip).mpr)

lemma tally_split {A : Type} [Fintype A] (B P : A → Prop) :
    tally (fun x => B x ∧ P x) + tally (fun x => ¬B x ∧ P x) = tally P := by
  have h := card_filter_add_card_filter_not (s := univ.filter P) B
  unfold tally
  rw [← h]
  congr 2 <;> ext x <;> simp [and_comm]

end

section

variable {n m d T : ℕ} {V W : Type} {p : Pixel n} {q : Pixel m}
  {X : Pixel n → V} {Y : Pixel m → V}

def point (g : V → Prop → W) (X : Pixel n → V) (p : Pixel n) (x : Pixel n) : W :=
  g (X x) (x = p)

lemma away (g : V → Prop → W) (X : Pixel n → V) {x : Pixel n} (b : ¬Near d p x) :
    view d (point g X p) x = view d (fun u => g (X u) False) x := by
  have hv (u : Pixel n) (h : Near d x u) : point g X p u = g (X u) False := by
    have hn : u ≠ p := by
      rintro rfl
      exact b (by unfold Near at *; omega)
    simp [point, hn]
  apply le_antisymm
  · exact view_le fun u h => ⟨u, ⟨rfl, rfl⟩, hv u h⟩
  · exact view_le fun u h => ⟨u, ⟨rfl, rfl⟩, (hv u h).symm⟩

lemma marked_near (g : V → Prop → W) (h : view (2*d) X p = view (2*d) Y q)
    (f : View d W → Prop) :
    tally (fun x => Near d p x ∧ f (view d (point g X p) x)) =
    tally (fun y => Near d q y ∧ f (view d (point g Y q) y)) := by
  apply near_count h
  intro x y hx a
  apply Iff.of_eq
  apply congrArg f
  apply on_subwindow h a (by unfold Near at hx ⊢; omega) (by omega)
  intro u v au he
  exact congrArg₂ g he (propext ⟨au.centre, au.flip.centre⟩)

lemma change_tally (g : V → Prop → W) (X : Pixel n → V) (p : Pixel n)
    (f : View d W → Prop) :
    let P := fun x => f (view d (point g X p) x)
    let Q := fun x => f (view d (fun u => g (X u) False) x)
    tally P + tally (fun x => Near d p x ∧ Q x) =
      tally Q + tally (fun x => Near d p x ∧ P x) := by
  intro P Q
  have he : (fun x => ¬Near d p x ∧ P x) = (fun x => ¬Near d p x ∧ Q x) := by
    funext x
    apply propext
    by_cases hx : Near d p x
    · simp [hx]
    · simp [P, Q, away g X hx]
  have hs := tally_split (Near d p) P
  rw [he] at hs
  have hs' := tally_split (Near d p) Q
  omega

lemma capped_update {u v a b x y r s t k : ℕ}
    (base : min (t+k) u = min (t+k) v) (before : a = b) (after : r = s)
    (lim : a ≤ k) (left : x + a = u + r) (right : y + b = v + s) :
    min t x = min t y := by
  omega

/-- Matching a new marked pixel only changes the small windows near it.
Before and after the change those local contributions match exactly. -/
lemma Agree.pointed (h : Agree (2*d) (T + volume d) X Y)
    (g : V → Prop → W) (e : view (2*d) X p = view (2*d) Y q) :
    Agree d T (point g X p) (point g Y q) := by
  intro f
  let g₀ := fun v => g v False
  have base : min (T + volume d) (tally fun x => f (view d (g₀ ∘ X) x)) =
      min (T + volume d) (tally fun y => f (view d (g₀ ∘ Y) y)) := by
    apply h.transfer
    intro x y a
    exact Iff.of_eq (congrArg f (restrict_view (by omega) a g₀))
  have before := marked_near (fun v (_ : Prop) => g v False) e f
  have after := marked_near g e f
  have lim := near_bound p d (fun x => f (view d (g₀ ∘ X) x))
  have left := change_tally g X p f
  have right := change_tally g Y q f
  exact capped_update base before after lim left right

lemma Agree.extend (h : Agree (2*d) (T + volume d) X Y) (g : V → Prop → W)
    (p : Pixel n) : ∃ q, Agree d T (point g X p) (point g Y q) := by
  obtain ⟨q, e⟩ := h.find (by unfold volume; positivity) p
  exact ⟨q, h.pointed g e⟩

end

section

variable {V : Type} {n m k d T : ℕ} {X : Pixel n → V} {Y : Pixel m → V}
  {xs : Fin k → Pixel n} {ys : Fin k → Pixel m}

abbrev Label (V : Type) (k : ℕ) := V × (Fin k → Prop)

def bindVars (X : Pixel n → V) (xs : Fin k → Pixel n) (p : Pixel n) : Label V k :=
  (X p, fun i => p = xs i)

def push (z : Label V k) (b : Prop) : Label V (k+1) :=
  (z.1, Fin.snoc z.2 b)

lemma bind_snoc (X : Pixel n → V) (xs : Fin k → Pixel n) (p : Pixel n) :
    bindVars X (Fin.snoc xs p) = point push (bindVars X xs) p := by
  funext u
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  induction i using Fin.lastCases <;> simp [bindVars, point, push]

lemma next_var (h : Agree (2*d) (T + volume d) (bindVars X xs) (bindVars Y ys))
    (p : Pixel n) : ∃ q, Agree d T (bindVars X (Fin.snoc xs p))
      (bindVars Y (Fin.snoc ys q)) := by
  simp only [bind_snoc]
  exact h.extend push p

lemma slot {i : Fin k} {y : Pixel m}
    (e : bindVars X xs (xs i) = bindVars Y ys y) : y = ys i := by
  have he := congrFun (congrArg Prod.snd e) i
  exact Eq.mp he rfl

lemma at_variable (h : Agree 1 1 (bindVars X xs) (bindVars Y ys)) (i : Fin k) :
    view 1 (bindVars X xs) (xs i) = view 1 (bindVars Y ys) (ys i) ∧
    X (xs i) = Y (ys i) := by
  obtain ⟨y, e⟩ := h.find (by decide) (xs i)
  obtain ⟨z, a, hv⟩ := match_point (x := xs i) e (by unfold Near; omega)
  have hy := a.centre rfl
  subst z
  have eq := slot hv
  subst y
  exact ⟨e, congrArg Prod.fst hv⟩

lemma at_neighbour (h : Agree 1 1 (bindVars X xs) (bindVars Y ys)) (i j : Fin k)
    (b : Near 1 (xs i) (xs j)) : Aligned (xs i) (ys i) (xs j) (ys j) := by
  obtain ⟨z, a, hv⟩ := match_point (at_variable h i).1 b
  rw [slot hv] at a
  exact a

lemma same_pixel (h : Agree 1 1 (bindVars X xs) (bindVars Y ys)) (i j : Fin k) :
    xs i = xs j ↔ ys i = ys j := by
  constructor
  · intro e
    have a := at_neighbour h i j (by rw [e]; unfold Near; omega)
    exact (a.centre e.symm).symm
  · intro e
    have a := at_neighbour h.symm i j (by rw [e]; unfold Near; omega)
    exact (a.centre e.symm).symm

def stepBy (r s : ℕ) (p q : Pixel n) : Prop :=
  p.1.val + r = q.1.val ∧ p.2.val + s = q.2.val

lemma preserve_step (h : Agree 1 1 (bindVars X xs) (bindVars Y ys)) (i j : Fin k)
    {r s : ℕ} (hr : r ≤ 1) (hs : s ≤ 1) :
    stepBy r s (xs i) (xs j) → stepBy r s (ys i) (ys j) := by
  unfold stepBy
  intro e
  have a := at_neighbour h i j (by unfold Near; omega)
  unfold Aligned at a
  omega

end

section

open FirstOrder FirstOrder.Language

variable {n n' c m k l : ℕ} {P : Picture n c} {Q : Picture n' c}
  {M : Fin m → Set (Pixel n)} {N : Fin m → Set (Pixel n')}
  {xs : Fin k → Pixel n} {ys : Fin k → Pixel n'}

abbrev Cell (c m : ℕ) := Fin c × (Fin m → Prop)

def cells (P : Picture n c) (M : Fin m → Set (Pixel n)) (p : Pixel n) : Cell c m :=
  (P p, fun j => p ∈ M j)

abbrev Expr (c m k : ℕ) := (pixelLanguage c m).BoundedFormula Empty k

def holds (φ : Expr c m k) (P : Picture n c) (M : Fin m → Set (Pixel n))
    (xs : Fin k → Pixel n) : Prop :=
  letI := pixelStructure P M
  φ.Realize default xs

/-- The signature has no function symbols, so each term selects one variable. -/
def index (t : (pixelLanguage c m).Term (Empty ⊕ Fin k)) : Fin k :=
  match t with
  | .var (.inl e) => nomatch e
  | .var (.inr i) => i
  | .func f _ => nomatch f

lemma term_index (P : Picture n c) (M : Fin m → Set (Pixel n)) (xs : Fin k → Pixel n)
    (t : (pixelLanguage c m).Term (Empty ⊕ Fin k)) :
    letI := pixelStructure P M
    t.realize (Sum.elim default xs) = xs (index t) := by
  cases t with
  | var z =>
    cases z with
    | inl e => exact nomatch e
    | inr i => rfl
  | func f _ => exact nomatch f

lemma atomic (h : Agree 1 1 (bindVars (cells P M) xs) (bindVars (cells Q N) ys))
    (R : PixelRelation c m l) (u : Fin l → Fin k) :
    @Language.Structure.RelMap (pixelLanguage c m) _ (pixelStructure P M) _ R (fun j => xs (u j)) ↔
    @Language.Structure.RelMap (pixelLanguage c m) _ (pixelStructure Q N) _ R (fun j => ys (u j)) := by
  cases R with
  | horizontal =>
    have hv : stepBy 0 1 (xs (u 0)) (xs (u 1)) ↔ stepBy 0 1 (ys (u 0)) (ys (u 1)) :=
      ⟨preserve_step h _ _ (by decide) (by decide), preserve_step h.symm _ _ (by decide) (by decide)⟩
    change (_ = _ ∧ _ + 1 = _) ↔ (_ = _ ∧ _ + 1 = _)
    simpa only [stepBy, Nat.add_zero, Fin.val_inj] using hv
  | vertical =>
    have hv : stepBy 1 0 (xs (u 0)) (xs (u 1)) ↔ stepBy 1 0 (ys (u 0)) (ys (u 1)) :=
      ⟨preserve_step h _ _ (by decide) (by decide), preserve_step h.symm _ _ (by decide) (by decide)⟩
    change (_ = _ ∧ _ + 1 = _) ↔ (_ = _ ∧ _ + 1 = _)
    simpa only [stepBy, Nat.add_zero, Fin.val_inj, and_comm] using hv
  | color b =>
    have he : P (xs (u 0)) = Q (ys (u 0)) := congrArg Prod.fst (at_variable h (u 0)).2
    exact Iff.of_eq (congrArg (fun z => z = b) he)
  | mark i =>
    exact Iff.of_eq (congrFun (congrArg Prod.snd (at_variable h (u 0)).2) i)

end

section

open FirstOrder FirstOrder.Language

variable {c m k : ℕ}

/-- The bound is uniform in both side lengths and all variable assignments. -/
def Local (φ : Expr c m k) : Prop :=
  ∃ d T : ℕ, ∀ {n n' : ℕ} (P : Picture n c) (M : Fin m → Set (Pixel n))
    (xs : Fin k → Pixel n) (Q : Picture n' c) (N : Fin m → Set (Pixel n'))
    (ys : Fin k → Pixel n'),
    Agree d T (bindVars (cells P M) xs) (bindVars (cells Q N) ys) →
      (holds φ P M xs ↔ holds φ Q N ys)

lemma local_formula (φ : Expr c m k) : Local φ := by
  induction φ with
  | falsum =>
    refine ⟨1, 1, ?_⟩
    intro n n' P M xs Q N ys h
    simp [holds, BoundedFormula.Realize]
  | equal a b =>
    refine ⟨1, 1, ?_⟩
    intro n n' P M xs Q N ys h
    simp only [holds, BoundedFormula.Realize, term_index]
    exact same_pixel h (index a) (index b)
  | rel R ts =>
    refine ⟨1, 1, ?_⟩
    intro n n' P M xs Q N ys h
    simp only [holds, BoundedFormula.Realize, term_index]
    exact atomic h R (fun i => index (ts i))
  | imp φ ψ ih jh =>
    obtain ⟨d, T, left⟩ := ih
    obtain ⟨e, U, right⟩ := jh
    refine ⟨max d e, max T U, ?_⟩
    intro n n' P M xs Q N ys h
    simp only [holds, BoundedFormula.Realize]
    exact imp_congr (left P M xs Q N ys (h.mono (le_max_left ..) (le_max_left ..)))
      (right P M xs Q N ys (h.mono (le_max_right ..) (le_max_right ..)))
  | all φ ih =>
    obtain ⟨d, T, inside⟩ := ih
    refine ⟨2*d, T + volume d, ?_⟩
    intro n n' P M xs Q N ys h
    simp only [holds, BoundedFormula.Realize]
    constructor
    · intro hall q
      obtain ⟨p, hp⟩ := next_var h.symm q
      exact (inside Q N _ P M _ hp).mpr (hall p)
    · intro hall p
      obtain ⟨q, hq⟩ := next_var h p
      exact (inside P M _ Q N _ hq).mpr (hall q)

lemma local_sentence (φ : (pixelLanguage c m).Sentence) :
    ∃ d T : ℕ, ∀ {n n' : ℕ} (P : Picture n c) (M : Fin m → Set (Pixel n))
      (Q : Picture n' c) (N : Fin m → Set (Pixel n')),
      Agree d T (cells P M) (cells Q N) →
        ((letI := pixelStructure P M; φ.Realize (Pixel n)) ↔
          (letI := pixelStructure Q N; φ.Realize (Pixel n'))) := by
  obtain ⟨d, T, h⟩ := local_formula φ
  refine ⟨d, T, ?_⟩
  intro n n' P M Q N he
  apply h P M default Q N default
  intro f
  apply he.transfer
  intro x y hv
  have hx : bindVars (cells P M) (default : Fin 0 → Pixel n) =
      (fun z => (z, fun _ : Fin 0 => False)) ∘ cells P M := by
    funext p
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have hy : bindVars (cells Q N) (default : Fin 0 → Pixel n') =
      (fun z => (z, fun _ : Fin 0 => False)) ∘ cells Q N := by
    funext p
    exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [hx, hy]
  exact Iff.of_eq (congrArg f (restrict_view le_rfl hv (fun z => (z, fun _ : Fin 0 => False))))

end

section

variable {A : Type} [Fintype A]

def atLeast (P : A → Prop) (t : ℕ) : Prop :=
  ∃ S : Finset A, t ≤ S.card ∧ ∀ x ∈ S, P x

lemma atLeast_iff (P : A → Prop) (t : ℕ) : atLeast P t ↔ t ≤ tally P := by
  constructor
  · rintro ⟨S, hs, h⟩
    exact hs.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, h x hx⟩)
  · exact fun h => ⟨univ.filter P, h, fun _ hx => (mem_filter.mp hx).2⟩

lemma cap_eq {t a b : ℕ} (h : ∀ j : Fin (t+1), j.val ≤ a ↔ j.val ≤ b) :
    min t a = min t b := by
  have ha := h ⟨min t a, by omega⟩
  have hb := h ⟨min t b, by omega⟩
  dsimp at ha hb
  omega

end

end
end GridLocality

open OMA.S_opg_mso_alternation_hierarchy_over_pictures GridLocality
open scoped Classical

theorem OMA.solution : OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1.H1 := by
  intro c m _ φ
  obtain ⟨d, T, h⟩ := local_sentence φ
  let I := (View d (Cell c m) → Prop) × Fin (T+1)
  let _ : Fintype I := Fintype.ofFinite _
  let b := Fintype.card I
  let e : I ≃ Fin b := Fintype.equivFin _
  let f := fun i : Fin b => (e.symm i).1
  let t := fun i : Fin b => (e.symm i).2.val
  let answers := fun (n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (i : Fin b) =>
    atLeast (fun p => f i (view d (cells P M) p)) (t i)
  let test := fun v : Fin b → Prop =>
    ∃ n : ℕ, ∃ P : Picture n c, ∃ M : Fin m → Set (Pixel n),
      v = answers n P M ∧ (letI := pixelStructure P M; φ.Realize (Pixel n))
  refine ⟨d, b, T, f, t, fun i => Nat.le_of_lt_succ (e.symm i).2.isLt, test, ?_⟩
  intro n _ P M
  change _ ↔ test (answers n P M)
  constructor
  · exact fun hp => ⟨n, P, M, rfl, hp⟩
  · rintro ⟨n', Q, N, he, hq⟩
    refine (h P M Q N ?_).mpr hq
    intro w
    apply cap_eq
    intro j
    have bit := Iff.of_eq (congrFun he (e (w, j)))
    simpa only [answers, t, f, Equiv.symm_apply_apply, atLeast_iff] using bit
