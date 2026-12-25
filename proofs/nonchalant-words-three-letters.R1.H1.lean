import OMAReductions.R_nonchalant_words_three_letters_R1

-- Step nonchalant-words-three-letters.R1.H1
-- Credit: @a458312

/-!
Pack false positives of the bounded-period insertion test by scales.

Deleting an inserted letter from a new square gives X Y X c Y or
X c Y X Y. Record its period p, the direction of the matching letter
c, and one long side. For m ≤ p < m+(⌊m/4⌋+1), one side has at least
2⌊m/4⌋ letters. Two cuts of equal direction and side in the same
bin of width ⌊m/4⌋+1 give two copies of a block of length ⌊m/4⌋,
at distance at most that length. Square-freeness makes the copies
coincide. Then one inserted letter equals its immediate neighbor.

This bounds the number at the current scale by 16 |w| / m.
Increase m by ⌊m/4⌋+1 and iterate. In the last occupied scale
2m ≤ |w|+1, giving a terminal saving of 128 in the geometric sum.
-/

namespace Ternary
open OMA.S_nonchalant_words_three_letters

abbrev W := List (Fin 3)

variable {w : W} {c : Fin 3} {S : Finset ℕ} {n u v i j a b x y k m t p r s : ℕ}

def Square (w : W) (a p : ℕ) : Prop :=
  0 < p ∧ a+2*p ≤ w.length ∧ ∀ t < p, w[a+t]? = w[a+p+t]?

def Blk (w : W) (u v k : ℕ) : Prop :=
  ∀ s t, u ≤ s ∧ s < u+k ∧ s+v = t+u → w[s]? = w[t]?

lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

lemma test_iff : squareFree w ↔ ∀ a p, ¬Square w a p := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · rintro h a p ⟨hp,he,e⟩
    apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
    rw [show p-1+1=p by omega, List.drop_drop]
    exact eq_blocks.2 e
  · intro h s hs i hi e
    have := hs.length_le
    rw [List.suffix_iff_eq_drop.1 hs, List.drop_drop] at e
    exact h _ (i+1) ⟨by omega, by omega, eq_blocks.1 e⟩

lemma near_equal (h : squareFree w)
    (hb : u+k ≤ w.length ∧ v+k ≤ w.length ∧ v ≤ u+k ∧ u ≤ v+k) (e : Blk w u v k) : u = v := by
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · exact test_iff.1 h u (v-u) ⟨by omega, by omega, fun t ht => e _ _ (by omega)⟩
  · exact test_iff.1 h v (u-v) ⟨by omega, by omega, fun t ht => (e _ _ (by omega)).symm⟩

def put (w : W) (i : ℕ) (c : Fin 3) := w.take i ++ (c :: w.drop i)

lemma size_put (hi : i ≤ w.length) : (put w i c).length = w.length + 1 := by
  simp [put]; omega

lemma getp (hi : i ≤ w.length) (h : t < i ∧ s = t ∨ i < t ∧ t = s+1) :
    (put w i c)[t]? = w[s]? := by
  unfold put
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hi,
      Nat.sub_add_comm (by omega), List.getElem?_cons_succ, List.getElem?_drop,
      Nat.add_sub_cancel' (by omega)]

lemma at_put (hi : i ≤ w.length) (h : t = i) : (put w i c)[t]? = some c := by
  subst h
  unfold put
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

lemma through_cut (hs : squareFree w) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : a ≤ i ∧ i < a+2*p := by
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  constructor <;> by_contra! h <;>
    exact test_iff.1 hs (a - min 1 (a+2*p-i)) p ⟨hp, by omega, fun t ht =>
      (getp hi (by omega)).symm.trans ((E t ht).trans (getp hi (by omega)))⟩

lemma avoid_neighbors (hi : i ≤ w.length) (tiny : ∀ a, ¬Square (put w i c) a 1) :
    (0 < i → some c ≠ w[i-1]?) ∧ (i < w.length → some c ≠ w[i]?) :=
  ⟨fun l h => tiny (i-1) ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (getp hi (by omega)).trans (h.symm.trans (at_put hi (by omega)).symm)⟩,
   fun l h => tiny i ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (at_put hi (by omega)).trans (h.trans (getp hi (by omega)).symm)⟩⟩

structure Encounter (w : W) (i p : ℕ) (c : Fin 3) where
  (j x y : ℕ)
  forward : Bool
  hb : x+y+1=p ∧ x ≤ i ∧ x ≤ j ∧ i+y ≤ w.length ∧ j+1+y ≤ w.length
  offset : if forward then j+1=i+p else j+p=i
  letter : w[j]?=some c
  left : Blk w (i-x) (j-x) x
  right : Blk w i (j+1) y

lemma get_encounter (hs : squareFree w) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : Nonempty (Encounter w i p c) := by
  obtain ⟨hl,hr⟩ := through_cut hs hi sq
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  by_cases h : i < a+p
  · exact ⟨⟨i+p-1,i-a,a+p-i-1,true,by omega,by simp; omega,
      (getp hi (by omega)).symm.trans ((E (i-a) (by omega)).symm.trans (at_put hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans ((E (s-a) (by omega)).trans (getp hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s+1-a) (by omega)).trans (getp hi (by omega)))⟩⟩
  · exact ⟨⟨i-p,i-(a+p),a+2*p-i-1,false,by omega,by simp; omega,
      (getp hi (by omega)).symm.trans ((E (i-p-a) (by omega)).trans (at_put hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s-p-a) (by omega)).symm.trans (getp hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s+1-p-a) (by omega)).symm.trans (getp hi (by omega)))⟩⟩

def RightPart (w : W) (i j r : ℕ) : Prop :=
  j+1+2*r ≤ w.length ∧ Blk w i (j+1) (2*r)

def LeftPart (w : W) (i j r : ℕ) : Prop :=
  2*r ≤ i ∧ 2*r ≤ j ∧ j < w.length ∧ Blk w (i-2*r) (j-2*r) (2*r)

lemma apart_right (h : squareFree w) (u : RightPart w i j r) (v : RightPart w a b r)
    (ne : w[b]? ≠ w[a-1]?) (d : i < a ∧ a ≤ i+r ∧ i+b ≤ j+a+r ∧ j+a ≤ i+b+r) : False := by
  obtain ⟨uj,U⟩ := u
  obtain ⟨vb,V⟩ := v
  have := near_equal (u := j+1+(a-i)) (v := b+1) (k := r) h (by omega)
    fun s t h => (U (s+i-(j+1)) _ (by omega)).symm.trans (V _ _ (by omega))
  exact ne (U _ _ (by omega)).symm

lemma apart_left (h : squareFree w) (u : LeftPart w i j r) (v : LeftPart w a b r)
    (ne : w[j]? ≠ w[i]?) (d : i < a ∧ a ≤ i+r ∧ i+b ≤ j+a+r ∧ j+a ≤ i+b+r) : False := by
  obtain ⟨ui,uj,uj',U⟩ := u
  obtain ⟨va,vb,vb',V⟩ := v
  have := near_equal (u := j-r) (v := b-(a-i)-r) (k := r) h (by omega)
    fun s t h => (U (s+i-j) _ (by omega)).symm.trans (V _ _ (by omega))
  exact ne (V _ _ (by omega)).symm

def Clean (w : W) (i m : ℕ) (c : Fin 3) : Prop :=
  ∀ a p, p < m → ¬Square (put w i c) a p

def Band (w : W) (i m : ℕ) : Prop :=
  i ≤ w.length ∧ ∃ c, Clean w i m c ∧ ∃ a p, p < m+(m/4+1) ∧ Square (put w i c) a p

structure Mark (w : W) (i m : ℕ) where
  (j p : ℕ)
  (forward side : Bool)
  hb : i ≤ w.length ∧ j < w.length ∧ m ≤ p ∧ p < m+(m/4+1)
  loc : if forward then j+1=i+p else j+p=i
  avoidL : 0 < i → w[j]? ≠ w[i-1]?
  avoidR : i < w.length → w[j]? ≠ w[i]?
  edge : if side then RightPart w i j (m/4) else LeftPart w i j (m/4)

lemma match_mark (hs : squareFree w) (hm : 4 ≤ m)
    (hb : Band w i m) : Nonempty (Mark w i m) := by
  obtain ⟨hi,c,ok,a,p,hp,sq⟩ := hb
  have pm : m ≤ p := not_lt.1 fun l => ok a p l sq
  obtain ⟨e⟩ := get_encounter hs hi sq
  obtain ⟨f,g⟩ := avoid_neighbors hi fun a => ok a 1 (by omega)
  rw [← e.letter] at f g
  have := e.hb
  by_cases h : 2*(m/4) ≤ e.y
  · exact ⟨⟨e.j,p,e.forward,true,by omega,e.offset,f,g,by omega,
      fun s t h => e.right s t (by omega)⟩⟩
  · exact ⟨⟨e.j,p,e.forward,false,by omega,e.offset,f,g,by omega,by omega,by omega,
      fun s t h => e.left s t (by omega)⟩⟩

def basePos (n i : ℕ) (f : Bool) : ℕ := if f then i else n-i

def label (u : Mark w i m) : Bool × Bool × ℕ :=
  (u.forward,u.side,basePos w.length i u.forward / (m/4+1))

lemma label_bound (hm : 4 ≤ m) (u : Mark w i m) :
    (label u).2.2 < w.length / (m/4+1) := by
  have := u.hb
  have := u.loc
  have h : basePos w.length i u.forward + (m/4+1) ≤ w.length := by
    cases h : u.forward <;> simp [basePos, h] at this ⊢ <;> omega
  have := Nat.div_le_div_right (c := m/4+1) h
  rwa [Nat.add_div_right _ (by omega)] at this

lemma same_bucket (h : x / (r+1) = y / (r+1)) : x ≤ y+r ∧ y ≤ x+r := by
  have e := Nat.div_add_mod x (r+1)
  have := Nat.div_add_mod y (r+1)
  have := Nat.mod_lt x (by omega : 0 < r+1)
  have := Nat.mod_lt y (by omega : 0 < r+1)
  rw [h] at e
  omega

lemma no_collision (hs : squareFree w) (u : Mark w i m) (v : Mark w a m)
    (lt : i < a) : label u = label v → False := by
  obtain ⟨j,p,f,sd,hu,lu,-,aR,eu⟩ := u
  obtain ⟨b,q,f',sd',hv,lv,bL,-,ev⟩ := v
  simp only [label, Prod.mk.injEq]
  rintro ⟨rfl,rfl,e⟩
  have := same_bucket e
  have rel : i < a ∧ a ≤ i+m/4 ∧ i+b ≤ j+a+m/4 ∧ j+a ≤ i+b+m/4 := by
    cases f <;> simp [basePos] at lu lv this <;> omega
  cases sd <;> simp at eu ev
  exacts [apart_left hs eu ev (aR (by omega)) rel, apart_right hs eu ev (bL (by omega)) rel]

open Finset in
lemma scale (hs : squareFree w) (hm : 4 ≤ m)
    (all : ∀ i ∈ S, Band w i m) :
    m*S.card ≤ 16*w.length := by
  have := card_le_card_of_injective (t := univ ×ˢ univ ×ˢ range (w.length / (m/4+1)))
    (f := fun i : S =>
      ⟨label (Classical.choice (match_mark hs hm (all i i.2))), by simp [label_bound hm]⟩)
    fun i a e => by
      have e := congrArg Subtype.val e
      rcases lt_trichotomy i.1 a.1 with h|h|h
      exacts [(no_collision hs _ _ h e).elim, Subtype.ext h, (no_collision hs _ _ h e.symm).elim]
  simp at this
  linarith [Nat.mul_le_mul_left m this, Nat.div_mul_le_self w.length (m/4+1),
    Nat.mul_le_mul_right (w.length / (m/4+1)) (by omega : m ≤ 4*(m/4+1))]

def Bad (w : W) (i m : ℕ) : Prop :=
  i ≤ w.length ∧ ∃ c, Clean w i m c ∧ ¬squareFree (put w i c)

lemma long_enough (h : Bad w i m) : 2*m ≤ w.length+1 := by
  obtain ⟨hi,c,ok,no⟩ := h
  by_contra
  exact no (test_iff.2 fun a p sq => ok a p (by have := sq.2.1; rw [size_put hi] at this; omega) sq)

lemma residual (h : Bad w i m) (h' : ¬Band w i m) : Bad w i (m+(m/4+1)) :=
  let ⟨hi,c,ok,no⟩ := h
  ⟨hi,c,fun a p hp sq => h' ⟨hi,c,ok,a,p,hp,sq⟩,no⟩

lemma combine_bounds (ha : m*s ≤ 16*n) (hb : (m+(m/4+1))*(t+128) ≤ 80*(n+1)) :
    m*(s+t+128) ≤ 80*(n+1) := by
  nlinarith [Nat.mul_le_mul_right (t+128) (by omega : 5*m ≤ 4*(m+(m/4+1)))]

open Finset in
theorem packed {S : Finset ℕ} {m : ℕ} (hs : squareFree w) (hm : 4 ≤ m)
    (ne : S.Nonempty) (all : ∀ i ∈ S, Bad w i m) :
    2*m ≤ w.length+1 ∧ m*(S.card+128) ≤ 80*(w.length+1) := by
  classical
  have bound := long_enough (all _ ne.choose_spec)
  refine ⟨bound,?_⟩
  have small := scale hs hm (S := S.filter (Band w · m)) fun i hi => (mem_filter.1 hi).2
  rw [← card_filter_add_card_filter_not (Band w · m)]
  rcases (S.filter (¬Band w · m)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    linarith
  · exact combine_bounds small (packed hs (by omega) h fun i hi =>
      residual (all i (mem_filter.1 hi).1) (mem_filter.1 hi).2).2
termination_by w.length+1-m
decreasing_by omega

end Ternary

theorem OMA.solution : OMA.R_nonchalant_words_three_letters_R1.H1 := by
  intro w m S hs hm ne all
  refine Ternary.packed hs hm ne fun i hi => ?_
  obtain ⟨le,c,no,ok⟩ := all i hi
  refine ⟨le,c,fun a p hp sq => ?_,no⟩
  obtain ⟨t,ht,neq⟩ := (Ternary.through_cut hs le sq).elim (ok a p sq.1 hp) sq.2.1
  exact neq (sq.2.2 t ht)
