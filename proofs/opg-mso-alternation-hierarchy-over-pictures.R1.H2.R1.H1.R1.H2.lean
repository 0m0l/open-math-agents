import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @William7743
/-
# Local certificates for bounded window counts

A state is checked by comparing each labelled neighbourhood with one that
occurs in a correctly labelled picture. Such a local witness may vary from
pixel to pixel. To prove soundness, project these checks to simpler signals
and use induction along a line for every directional recurrence.

After opposite offsets cancel, repeated shifts read the window. Capped
prefix sums followed by reverse broadcasts compute row and grid totals.
Taking a finite product over tests and thresholds fixes the width. One
extra bit gives the chosen answer at every pixel.
-/

namespace GridCertificate

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open Finset
open scoped Classical

noncomputable section

section

abbrev Dir := Option (Bool × Bool)

def adjacent (n : ℕ) (p q : Pixel n) : Dir → Prop
  | none => p = q
  | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
  | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val

abbrev Signal (V A : Type) := ∀ n : ℕ, (Pixel n → V) → Pixel n → A

variable {V A B K L : Type}

/-- Every labelled neighbourhood occurs in a correctly labelled picture.
Different centres are allowed to use different witness pictures. -/
def Fits (W : Signal V K) (n : ℕ) (X : Pixel n → V) (Y : Pixel n → K) : Prop :=
  ∀ p : Pixel n, ∃ k : ℕ, ∃ U : Pixel k → V, ∃ r : Pixel k, ∀ d : Dir,
    (∀ q, adjacent n p q d → ∃ s, adjacent k r s d ∧ X q = U s ∧ Y q = W k U s) ∧
    (∀ s, adjacent k r s d → ∃ q, adjacent n p q d ∧ X q = U s ∧ Y q = W k U s)

/-- A finite state with a readout that is forced by radius-one checks. -/
def Certified (F : Signal V A) : Prop :=
  ∃ K : Type, Finite K ∧ ∃ W : Signal V K, ∃ read : K → A,
    (∀ n X p, read (W n X p) = F n X p) ∧
    ∀ n X Y, Fits W n X Y → ∀ p, read (Y p) = F n X p

lemma Fits.map {W : Signal V K} {n : ℕ} {X : Pixel n → V} {Y : Pixel n → K}
    (h : Fits W n X Y) (g : K → L) :
    Fits (fun k U r => g (W k U r)) n X (fun p => g (Y p)) := by
  intro p
  obtain ⟨k, U, r, hr⟩ := h p
  refine ⟨k, U, r, fun d => ⟨?_, ?_⟩⟩
  · intro q hq
    obtain ⟨s, hs, he, hy⟩ := (hr d).1 q hq
    exact ⟨s, hs, he, congrArg g hy⟩
  · intro s hs
    obtain ⟨q, hq, he, hy⟩ := (hr d).2 s hs
    exact ⟨q, hq, he, congrArg g hy⟩

lemma input [Finite V] : Certified (V := V) (fun _ X p => X p) := by
  refine ⟨V, inferInstance, fun _ X p => X p, id, fun _ _ _ => rfl, ?_⟩
  intro n X Y h p
  obtain ⟨k, U, r, hr⟩ := h p
  obtain ⟨s, _, hx, hy⟩ := (hr none).1 p (show p = p from rfl)
  exact hy.trans hx.symm

lemma Certified.map {F : Signal V A} (h : Certified F) (g : A → B) :
    Certified (fun n X p => g (F n X p)) := by
  obtain ⟨K, hK, W, read, hw, hs⟩ := h
  exact ⟨K, hK, W, g ∘ read, fun n X p => congrArg g (hw n X p),
    fun n X Y hfit p => congrArg g (hs n X Y hfit p)⟩

lemma parallel {I : Type} [Finite I] (F : I → Signal V A)
    (h : ∀ i, Certified (F i)) :
    Certified (fun n X p i => F i n X p) := by
  unfold Certified at h
  choose K hk W read hw hs using h
  let (i : I) : Finite (K i) := hk i
  refine ⟨(i : I) → K i, inferInstance, (fun n X p i => W i n X p),
    (fun y i => read i (y i)), ?_, ?_⟩
  · exact fun n X p => funext fun i => hw i n X p
  · intro n X Y fit p
    funext i
    exact hs i n X (fun q => Y q i) (fit.map (fun y => y i)) p

end

section

variable {V A B : Type}

def coord {n : ℕ} (axis : Bool) (p : Pixel n) : Fin n :=
  if axis then p.1 else p.2

def replaceAt {n : ℕ} (axis : Bool) (p : Pixel n) (i : Fin n) : Pixel n :=
  if axis then (i, p.2) else (p.1, i)

def height {n : ℕ} (axis rev : Bool) (p : Pixel n) : ℕ :=
  if rev then (coord axis p).val else n - (coord axis p).val

lemma decreases {n : ℕ} {p q : Pixel n} {axis rev : Bool}
    (h : adjacent n p q (some (axis, rev))) : height axis rev q < height axis rev p := by
  cases axis <;> cases rev <;> simp [height, coord, adjacent] at h ⊢ <;> omega

lemma unique_step {n : ℕ} {p q r : Pixel n} {axis rev : Bool}
    (hq : adjacent n p q (some (axis, rev))) (hr : adjacent n p r (some (axis, rev))) :
    q = r := by
  apply Prod.ext <;> apply Fin.ext <;>
    cases axis <;> cases rev <;> simp [adjacent, Fin.ext_iff] at hq hr <;> omega

/-- Attach a directional recurrence. Boundary values are determined by the
input signal. At an interior cell the recurrence may also read both signals
one step closer to the chosen boundary. -/
lemma Certified.scan [Finite B] {F : Signal V A} (h : Certified F)
    (axis rev : Bool) (G : Signal V B) (start : A → B) (step : A → A → B → B)
    (edge : ∀ n X p, (¬ ∃ q, adjacent n p q (some (axis, rev))) →
      G n X p = start (F n X p))
    (next : ∀ n X p q, adjacent n p q (some (axis, rev)) →
      G n X p = step (F n X p) (F n X q) (G n X q)) : Certified G := by
  obtain ⟨K, hK, W, read, hw, hs⟩ := h
  let L : Signal V (K × B) := fun n X p => (W n X p, G n X p)
  refine ⟨K × B, inferInstance, L, Prod.snd, fun _ _ _ => rfl, ?_⟩
  intro n X Y fit
  have old := hs n X (fun q => (Y q).1) (fit.map Prod.fst)
  intro p
  induction p using (measure (height (n := n) axis rev)).wf.induction with
  | h p ih =>
    obtain ⟨k, U, r, hr⟩ := fit p
    obtain ⟨s, hsr, _, he⟩ := (hr none).1 p (show p = p from rfl)
    change r = s at hsr
    subst s
    have hcur : F k U r = F n X p :=
      (hw k U r).symm.trans ((congrArg (fun x : K × B => read x.1) he).symm.trans (old p))
    change (Y p).2 = _
    rw [he]
    change G k U r = _
    by_cases ex : ∃ q, adjacent n p q (some (axis, rev))
    · obtain ⟨q, hq⟩ := ex
      obtain ⟨s, hs', _, eq⟩ := (hr (some (axis, rev))).1 q hq
      have hprev : F k U s = F n X q :=
        (hw k U s).symm.trans ((congrArg (fun x : K × B => read x.1) eq).symm.trans (old q))
      have hval : G k U s = G n X q :=
        (congrArg Prod.snd eq).symm.trans (ih q (decreases hq))
      rw [next _ _ _ _ hs', next _ _ _ _ hq, hcur, hprev, hval]
    · have no : ¬ ∃ s, adjacent k r s (some (axis, rev)) := by
        rintro ⟨s, hsr⟩
        obtain ⟨q, hq, _⟩ := (hr (some (axis, rev))).2 s hsr
        exact ex ⟨q, hq⟩
      rw [edge _ _ _ no, edge _ _ _ ex, hcur]

lemma Certified.shift {F : Signal V Prop} (h : Certified F) (axis rev : Bool) :
    Certified (fun n X p => ∃ q, adjacent n p q (some (axis, rev)) ∧ F n X q) := by
  apply h.scan axis rev _ (fun _ => False) (fun _ x _ => x)
  · intro n X p empty
    exact propext ⟨fun ⟨q, hq, _⟩ => empty ⟨q, hq⟩, False.elim⟩
  · intro n X p q hq
    exact propext ⟨fun ⟨r, hr, hf⟩ => unique_step hr hq ▸ hf, fun hf => ⟨q, hq, hf⟩⟩

end

section

variable {V : Type}

lemma coord_at {n : ℕ} (u : Bool) (p : Pixel n) (i : Fin n) :
    coord u (replaceAt u p i) = i := by cases u <;> rfl

lemma other_at {n : ℕ} (u : Bool) (p : Pixel n) (i : Fin n) :
    coord (!u) (replaceAt u p i) = coord (!u) p := by cases u <;> rfl

lemma same_line {n : ℕ} {p q : Pixel n} {u : Bool} (h : coord (!u) p = coord (!u) q)
    (i : Fin n) : replaceAt u p i = replaceAt u q i := by
  cases u <;> simp [coord, replaceAt] at h ⊢ <;> exact h

lemma replace_self {n : ℕ} (u : Bool) (p : Pixel n) :
    replaceAt u p (coord u p) = p := by cases u <;> rfl

lemma step_iff {n : ℕ} {p q : Pixel n} (u b : Bool) :
    adjacent n p q (some (u,b)) ↔ coord (!u) p = coord (!u) q ∧
      (if b then (coord u q).val + 1 = (coord u p).val
       else (coord u p).val + 1 = (coord u q).val) := by
  cases u <;> cases b <;> simp [adjacent, coord, eq_comm]

def atDistance (F : Signal V Prop) (u b : Bool) (k : ℕ) : Signal V Prop :=
  fun n X p => ∃ q : Pixel n, coord (!u) p = coord (!u) q ∧
    (if b then (coord u q).val + k = (coord u p).val
     else (coord u p).val + k = (coord u q).val) ∧ F n X q

lemma Certified.distance {F : Signal V Prop} (h : Certified F) (u b : Bool) (k : ℕ) :
    Certified (atDistance F u b k) := by
  induction k with
  | zero =>
    have e : atDistance F u b 0 = F := by
      funext n X p
      apply propext
      constructor
      · rintro ⟨q, hl, hx, hq⟩
        have hi : coord u p = coord u q := by
          apply Fin.ext
          split at hx <;> omega
        have he := same_line hl (coord u p)
        rw [replace_self, hi, replace_self] at he
        exact he.symm ▸ hq
      · intro hp
        exact ⟨p, rfl, by simp, hp⟩
    rwa [e]
  | succ k ih =>
    have e : atDistance F u b (k + 1) =
        (fun n X p => ∃ r, adjacent n p r (some (u,b)) ∧ atDistance F u b k n X r) := by
      funext n X p
      apply propext
      constructor
      · rintro ⟨q, hl, hx, hq⟩
        have ex : ∃ i : Fin n,
            (if b then i.val + 1 = (coord u p).val else (coord u p).val + 1 = i.val) ∧
            (if b then (coord u q).val + k = i.val else i.val + k = (coord u q).val) := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
            exact ⟨⟨(coord u p).val + 1, by omega⟩, rfl, by dsimp; omega⟩
          · simp only [↓reduceIte] at hx ⊢
            exact ⟨⟨(coord u q).val + k, by omega⟩, by dsimp; omega, rfl⟩
        obtain ⟨i, hi, hj⟩ := ex
        refine ⟨replaceAt u p i, (step_iff u b).mpr ⟨(other_at u p i).symm, ?_⟩,
          q, (other_at u p i).trans hl, ?_, hq⟩
        · rwa [coord_at]
        · rwa [coord_at]
      · rintro ⟨r, hr, q, hl, hx, hq⟩
        obtain ⟨he, hi⟩ := (step_iff u b).mp hr
        refine ⟨q, he.trans hl, ?_, hq⟩
        cases b <;> simp at hx hi ⊢ <;> omega
    rw [e]
    exact ih.shift u b

/-- Cancel opposite shifts before walking. This matters at the border. -/
lemma Certified.offset {F : Signal V Prop} (h : Certified F) (u : Bool) (a b : ℕ) :
    Certified (fun n X p => ∃ q : Pixel n, coord (!u) p = coord (!u) q ∧
      (coord u p).val + a = (coord u q).val + b ∧ F n X q) := by
  have e : (fun n X p => ∃ q : Pixel n, coord (!u) p = coord (!u) q ∧
      (coord u p).val + a = (coord u q).val + b ∧ F n X q) =
      atDistance F u (decide (a < b)) (a - b + (b - a)) := by
    funext n X p
    simp only [atDistance, decide_eq_true_eq]
    apply propext
    refine exists_congr fun q => and_congr_right fun _ => and_congr_left fun _ => ?_
    split <;> omega
  rw [e]
  exact h.distance _ _ _

end

section

abbrev Off (d : ℕ) := Fin (d + 1) × Fin (d + 1)
abbrev View (d : ℕ) (V : Type) := Off d × Off d → V → Prop

def window {V : Type} (d : ℕ) : Signal V (View d V) :=
  fun n X p o z => ∃ q : Pixel n,
    p.1.val + o.1.1.val = q.1.val + o.1.2.val ∧
    p.2.val + o.2.1.val = q.2.val + o.2.2.val ∧ X q = z

lemma read_window (V : Type) [Finite V] (d : ℕ) : Certified (window (V := V) d) := by
  apply parallel (fun o n X p => window d n X p o)
  intro o
  apply parallel (fun z n X p => window d n X p o z)
  intro z
  have origin := (input (V := V)).map (fun x => x = z)
  have walk := (origin.offset false o.2.1.val o.2.2.val).offset true o.1.1.val o.1.2.val
  convert! walk using 1
  funext n X p
  apply propext
  simp only [window, coord, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨q, hr, hc, eq⟩
    exact ⟨(q.1, p.2), rfl, hr, q, rfl, hc, eq⟩
  · rintro ⟨r, he, hr, q, he', hc, eq⟩
    exact ⟨q, by rwa [← he'], by rwa [he], eq⟩

end

section

variable {V : Type}

def saturate (T x : ℕ) : Fin (T + 1) := ⟨min T x, by omega⟩

def initialSum (F : Signal V ℕ) (u : Bool) (T : ℕ) : Signal V (Fin (T+1)) :=
  fun n X p => saturate T (∑ i : Fin n with i.val ≤ (coord u p).val, F n X (replaceAt u p i))

def lineSum (F : Signal V ℕ) (u : Bool) (T : ℕ) : Signal V (Fin (T+1)) :=
  fun n X p => saturate T (∑ i : Fin n, F n X (replaceAt u p i))

lemma no_prev {u : Bool} {n : ℕ} {p : Pixel n}
    (h : ¬ ∃ q, adjacent n p q (some (u, true))) : (coord u p).val = 0 := by
  by_contra hn
  let i : Fin n := ⟨(coord u p).val - 1, by omega⟩
  apply h
  refine ⟨replaceAt u p i, (step_iff u true).mpr ⟨(other_at u p i).symm, ?_⟩⟩
  simp [coord_at, i]
  omega

lemma no_next {u : Bool} {n : ℕ} {p : Pixel n}
    (h : ¬ ∃ q, adjacent n p q (some (u, false))) : n ≤ (coord u p).val + 1 := by
  by_contra hn
  let i : Fin n := ⟨(coord u p).val + 1, by omega⟩
  apply h
  exact ⟨replaceAt u p i, (step_iff u false).mpr ⟨(other_at u p i).symm, by rw [coord_at]; rfl⟩⟩

lemma Certified.initial_sum {F : Signal V ℕ} (h : Certified F) (u : Bool) (T : ℕ) :
    Certified (initialSum F u T) := by
  apply h.scan u true _ (saturate T) (fun x _ s => saturate T (x + s.val))
  · intro n X p hn
    have hz := no_prev hn
    have hh : (univ.filter fun i : Fin n => i.val ≤ (coord u p).val) = {coord u p} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    unfold initialSum
    rw [hh, sum_singleton, replace_self]
  · intro n X p q hq
    obtain ⟨hl, hi⟩ := (step_iff u true).mp hq
    change (coord u q).val + 1 = (coord u p).val at hi
    have hh : (univ.filter fun i : Fin n => i.val ≤ (coord u p).val) =
        insert (coord u p) (univ.filter fun i : Fin n => i.val ≤ (coord u q).val) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have out : coord u p ∉ (univ.filter fun i : Fin n => i.val ≤ (coord u q).val) := by
      simp only [mem_filter, mem_univ, true_and]
      omega
    unfold initialSum
    rw [hh, sum_insert out, replace_self]
    simp_rw [same_line hl]
    apply Fin.ext
    simp only [saturate]
    omega

/-- Broadcast the terminal prefix value in the opposite direction. -/
lemma Certified.line_sum {F : Signal V ℕ} (h : Certified F) (u : Bool) (T : ℕ) :
    Certified (lineSum F u T) := by
  apply (h.initial_sum u T).scan u false _ id (fun _ _ s => s)
  · intro n X p hn
    have ht := no_next hn
    have hh : (univ.filter fun i : Fin n => i.val ≤ (coord u p).val) = univ :=
      filter_true_of_mem (fun i _ => by omega)
    unfold initialSum lineSum
    rw [hh]
    rfl
  · intro n X p q hq
    have hl := ((step_iff u false).mp hq).1
    unfold lineSum
    simp_rw [same_line hl]

end

section

lemma cap_totals {I : Type} (T : ℕ) (s : Finset I) (f : I → ℕ) :
    min T (∑ i ∈ s, min T (f i)) = min T (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

variable {V : Type}

/-- First sum each row and then sum those totals down each column. -/
lemma Certified.total {F : Signal V ℕ} (h : Certified F) (T : ℕ) :
    Certified (fun n X (_ : Pixel n) => saturate T (∑ q : Pixel n, F n X q)) := by
  have hrow := (h.line_sum false T).map Fin.val
  have hgrid := hrow.line_sum true T
  convert! hgrid using 1
  funext n X p
  apply Fin.ext
  rw [Fintype.sum_prod_type]
  change min T (∑ i : Fin n, ∑ j : Fin n, F n X (i,j)) =
    min T (∑ i : Fin n, min T (∑ j : Fin n, F n X (i,j)))
  exact (cap_totals T univ (fun i => ∑ j : Fin n, F n X (i,j))).symm

def occurs (F : Signal V Prop) (t : ℕ) : Signal V Prop :=
  fun n X _ => ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ p ∈ S, F n X p

lemma Certified.threshold {F : Signal V Prop} (h : Certified F) (t : ℕ) :
    Certified (occurs F t) := by
  have num := h.map (fun b : Prop => if b then (1 : ℕ) else 0)
  have ans := (num.total t).map (fun i => t ≤ i.val)
  convert! ans using 1
  funext n X p
  apply propext
  change (∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ q ∈ S, F n X q) ↔
    t ≤ min t (∑ q : Pixel n, if F n X q then 1 else 0)
  rw [le_min_iff, and_iff_right le_rfl, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨S, hS, hg⟩
    exact hS.trans (card_le_card (fun q hq => mem_filter.mpr ⟨mem_univ q, hg q hq⟩))
  · exact fun hh => ⟨_, hh, fun _ hq => (mem_filter.mp hq).2⟩

/-- Parallel certification over all tests and all bounded thresholds fixes the
alphabet before the particular test and threshold are chosen. -/
lemma all_tests (V : Type) [Finite V] (d T : ℕ) :
    Certified (fun n (X : Pixel n → V) p (f : View d V → Prop) (t : Fin (T+1)) =>
      occurs (fun k U r => f (window d k U r)) t.val n X p) := by
  apply parallel (fun (f : View d V → Prop) n X p t => occurs (fun k U r => f (window d k U r))
    (Fin.val (n := T+1) t) n X p)
  intro f
  apply parallel (fun (t : Fin (T+1)) => occurs (fun k U r => f (window d k U r)) t.val)
  intro t
  exact ((read_window V d).map f).threshold t.val

end

section

abbrev Cell (c m : ℕ) := Fin c × (Fin m → Prop)
abbrev Neighbourhood (c m : ℕ) := Dir × Cell c m → Prop

variable {a c m n : ℕ} {K : Type}

/-- One distinguished bit gives the readout. The other bits encode the state. -/
def bits (e : Option K ≃ Fin a) (g : K → Prop) (x : K) (i : Fin a) : Prop :=
  match e.symm i with
  | none => g x
  | some y => x = y

lemma bits_injective (e : Option K ≃ Fin a) (g : K → Prop) :
    Function.Injective (bits e g) := by
  intro x y h
  have hxy := congrFun h (e (some y))
  simpa [bits] using hxy

def label (x : Cell c m) (v : Fin a → Prop) : Cell c (a+m) :=
  (x.1, Fin.append v x.2)

lemma label_eq {x y : Cell c m} {u v : Fin a → Prop} (h : label x u = label y v) :
    x = y ∧ u = v := by
  have h' : Fin.append u x.2 = Fin.append v y.2 := congrArg Prod.snd h
  constructor
  · refine Prod.ext ?_ ?_
    · have hx := congrArg Prod.fst h
      exact hx
    funext i
    simpa using congrFun h' (Fin.natAdd a i)
  · funext i
    simpa using congrFun h' (Fin.castAdd m i)

def profile (X : Pixel n → Cell c m) (p : Pixel n) : Neighbourhood c m :=
  fun dt => ∃ q : Pixel n, adjacent n p q dt.1 ∧ X q = dt.2

/-- Allow precisely those local views occurring in some canonical labelling.
The rule's input consists only of the centre and its four possible neighbours. -/
def rule (W : Signal (Cell c m) K) (e : Option K ≃ Fin a) (g : K → Prop)
    (D : Neighbourhood c (a+m)) : Prop :=
  ∃ k : ℕ, ∃ U : Pixel k → Cell c m, ∃ r : Pixel k,
    D = profile (fun s => label (U s) (bits e g (W k U s))) r

lemma decode_rule {W : Signal (Cell c m) K} {e : Option K ≃ Fin a} {g : K → Prop}
    {X : Pixel n → Cell c m} {L : Pixel n → Fin a → Prop}
    (ok : ∀ p, rule W e g (profile (fun q => label (X q) (L q)) p)) :
    ∃ Y : Pixel n → K, Fits W n X Y ∧ ∀ p, L p = bits e g (Y p) := by
  have valid (p : Pixel n) : ∃ y, L p = bits e g y := by
    obtain ⟨k, U, r, he⟩ := ok p
    have here : profile (fun q => label (X q) (L q)) p (none, label (X p) (L p)) :=
      ⟨p, rfl, rfl⟩
    rw [he] at here
    obtain ⟨s, _, h⟩ := here
    exact ⟨_, (label_eq h.symm).2⟩
  choose Y hy using valid
  refine ⟨Y, ?_, hy⟩
  intro p
  obtain ⟨k, U, r, he⟩ := ok p
  refine ⟨k, U, r, fun d => ⟨?_, ?_⟩⟩
  · intro q hq
    have hit : profile (fun t => label (X t) (L t)) p (d, label (X q) (L q)) :=
      ⟨q, hq, rfl⟩
    rw [he] at hit
    obtain ⟨s, hs, h⟩ := hit
    obtain ⟨hx, hl⟩ := label_eq h.symm
    exact ⟨s, hs, hx, bits_injective e g ((hy q).symm.trans hl)⟩
  · intro s hs
    have hit : profile (fun t => label (U t) (bits e g (W k U t))) r
        (d, label (U s) (bits e g (W k U s))) := ⟨s, hs, rfl⟩
    rw [← he] at hit
    obtain ⟨q, hq, h⟩ := hit
    obtain ⟨hx, hl⟩ := label_eq h
    exact ⟨q, hq, hx, bits_injective e g ((hy q).symm.trans hl)⟩

def cellData (P : Picture n c) (M : Fin m → Set (Pixel n)) (p : Pixel n) : Cell c m :=
  (P p, fun j => p ∈ M j)

lemma cellData_append (P : Picture n c) (A : Fin a → Set (Pixel n))
    (M : Fin m → Set (Pixel n)) :
    cellData P (Fin.append A M) =
      fun p => label (cellData P M p) (fun i => p ∈ A i) := by
  funext p
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  induction i using Fin.addCases <;> simp [cellData, label]

end

end
end GridCertificate

open OMA.S_opg_mso_alternation_hierarchy_over_pictures GridCertificate
open scoped Classical

theorem OMA.solution : OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1.H2 := by
  intro c m _ d T
  obtain ⟨K, hK, W, read, _, hs⟩ := all_tests (Cell c m) d T
  let _ : Fintype (Option K) := Fintype.ofFinite _
  let a := Fintype.card (Option K)
  let e : Option K ≃ Fin a := Fintype.equivFin _
  refine ⟨a, e none, ?_⟩
  intro f t ht
  let j : Fin (T+1) := ⟨t, by omega⟩
  let g : K → Prop := fun x => read x f j
  refine ⟨rule W e g, ?_⟩
  intro n _ P M
  constructor
  · let A : Fin a → Set (Pixel n) := fun i => {p | bits e g (W n (cellData P M) p) i}
    refine ⟨A, ?_⟩
    change ∀ p, rule W e g (profile (cellData P (Fin.append A M)) p)
    rw [cellData_append]
    exact fun p => ⟨n, cellData P M, p, rfl⟩
  · intro A hA p
    change ∀ p, rule W e g (profile (cellData P (Fin.append A M)) p) at hA
    rw [cellData_append] at hA
    obtain ⟨Y, fit, hy⟩ := decode_rule (L := fun q i => q ∈ A i) hA
    have hb : (p ∈ A (e none)) = g (Y p) := by
      have hh := congrFun (hy p) (e none)
      simpa [bits] using hh
    exact Iff.of_eq (hb.trans (congrArg
      (fun v : (View d (Cell c m) → Prop) → Fin (T+1) → Prop => v f j)
      (hs n (cellData P M) Y fit p)))
