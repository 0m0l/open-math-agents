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
open OMA.S_nonchalant_words_three_letters (squareFree)
variable {v n i j a b x y k l d g m h t p q : ℕ}

section Copies

abbrev W := List (Fin 3)

def EqBlock (w : W) (u v k : ℕ) : Prop :=
  ∀ t < k, w[u+t]? = w[v+t]?

def Square (w : W) (a p : ℕ) : Prop :=
  0 < p ∧ a+2*p ≤ w.length ∧ EqBlock w a (a+p) p

variable {w : W} {u : ℕ}

lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ EqBlock w a (a+p) p := by
  constructor
  · intro h t ht
    simpa [List.getElem?_take,ht] using
      congrArg (fun s : W => s[t]?) h
  · intro h
    apply List.ext_getElem?
    intro t
    by_cases ht : t < p
    · simpa [List.getElem?_take,ht] using h t ht
    · simp [ht]

lemma test_iff :
    squareFree w = true ↔ ∀ a p, ¬ Square w a p := by
  unfold squareFree
  simp only [List.all_eq_true, List.mem_range, bne_iff_ne]
  constructor
  · intro h a p sq
    rcases sq with ⟨hp,he,eq⟩
    have mem : w.drop a ∈ w.tails := (List.mem_tails _ _).mpr (List.drop_suffix _ _)
    have hne := h (w.drop a) mem (p-1) (by rw [List.length_drop]; omega)
    rw [show p-1+1 = p by omega, List.drop_drop] at hne
    exact hne (eq_blocks.mpr eq)
  · intro h s hs i hi heq
    have hd : w.drop (w.length-s.length) = s := by
      obtain ⟨v,rfl⟩ := (List.mem_tails _ _).mp hs
      simp
    apply h (w.length-s.length) (i+1)
    refine ⟨by omega, ?_, eq_blocks.mp ?_⟩
    · have hlen := congrArg List.length hd
      rw [List.length_drop] at hlen
      omega
    · rw [← List.drop_drop,hd]
      exact heq

lemma far_apart (h : squareFree w = true) (hb : v+k ≤ w.length)
    (huv : u < v) (hd : v ≤ u+k) (e : EqBlock w u v k) : False := by
  apply test_iff.mp h u (v-u)
  refine ⟨by omega, by omega, ?_⟩
  rw [show u+(v-u)=v by omega]
  exact fun t ht => e t (by omega)

lemma near_equal (h : squareFree w = true)
    (hu : u+k ≤ w.length) (hv : v+k ≤ w.length)
    (h₁ : v ≤ u+k) (h₂ : u ≤ v+k) (e : EqBlock w u v k) : u=v := by
  rcases lt_trichotomy u v with hlt | eq | hgt
  · exact (far_apart h hv hlt h₁ e).elim
  · exact eq
  · exact (far_apart h hu hgt h₂ (fun t ht => (e t ht).symm)).elim

end Copies

section Insert

variable {w : W} {c : Fin 3}

def put (w : W) (i : ℕ) (c : Fin 3) := w.take i ++ (c :: w.drop i)

lemma size_put (hi : i ≤ w.length) :
    (put w i c).length = w.length + 1 := by
  simp only [put, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

lemma left_put (hi : i ≤ w.length) (ht : t < i) :
    (put w i c)[t]? = w[t]? := by
  have h : (w.take i).length = i := by simp [hi]
  unfold put
  rw [List.getElem?_append_left (by omega),List.getElem?_take,if_pos ht]

lemma at_put (hi : i ≤ w.length) :
    (put w i c)[i]? = some c := by
  unfold put
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

lemma right_put (hi : i ≤ w.length) (ht : i < t) :
    (put w i c)[t]? = w[t-1]? := by
  have h : (w.take i).length = i := by simp [hi]
  unfold put
  rw [List.getElem?_append_right (by omega),h,show t-i = t-i-1+1 by omega,
      List.getElem?_cons_succ,List.getElem?_drop,show i+(t-i-1)=t-1 by omega]

lemma through_cut (hs : squareFree w = true) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : a ≤ i ∧ i < a+2*p := by
  rcases sq with ⟨hp,he,eq⟩
  rw [size_put hi] at he
  constructor
  · by_contra! h
    apply test_iff.mp hs (a-1) p
    refine ⟨hp,by omega,?_⟩
    intro t ht
    have e := eq t ht
    rw [right_put hi (by omega),right_put hi (by omega),
        show a+t-1=a-1+t by omega,show a+p+t-1=a-1+p+t by omega] at e
    exact e
  · by_contra! h
    apply test_iff.mp hs a p
    refine ⟨hp,by omega,?_⟩
    intro t ht
    have e := eq t ht
    rw [left_put hi (by omega),left_put hi (by omega)] at e
    exact e

lemma avoid_neighbors (hi : i ≤ w.length)
    (tiny : ∀ a, ¬ Square (put w i c) a 1) :
    (0 < i → some c ≠ w[i-1]?) ∧ (i < w.length → some c ≠ w[i]?) := by
  constructor
  · intro hn h
    apply tiny (i-1)
    refine ⟨by omega,by rw [size_put hi];omega,?_⟩
    intro t ht
    have : t = 0 := by omega
    subst t
    rw [Nat.add_zero,Nat.add_zero,show i-1+1=i by omega,left_put hi (by omega), at_put hi]
    exact h.symm
  · intro hn h
    apply tiny i
    refine ⟨by omega,by rw [size_put hi];omega,?_⟩
    intro t ht
    have : t = 0 := by omega
    subst t
    rw [Nat.add_zero,Nat.add_zero, at_put hi,right_put hi (by omega),Nat.add_sub_cancel]
    exact h

end Insert

section Witness

variable {w : W} {c : Fin 3} {r : ℕ}

structure Encounter (w : W) (i p : ℕ) (c : Fin 3) where
  j : ℕ
  x : ℕ
  y : ℕ
  forward : Bool
  span : x+y+1=p
  offset : if forward then j+1=i+p else j+p=i
  letter : w[j]?=some c
  low : x ≤ i ∧ x ≤ j
  high : i+y ≤ w.length ∧ j+1+y ≤ w.length
  left : EqBlock w (i-x) (j-x) x
  right : EqBlock w i (j+1) y

lemma get_encounter (hs : squareFree w = true) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : Nonempty (Encounter w i p c) := by
  obtain ⟨hl,hr⟩ := through_cut hs hi sq
  rcases sq with ⟨hp,he,E⟩
  rw [size_put hi] at he
  by_cases h : i < a+p
  · refine ⟨⟨i+p-1,i-a,a+p-i-1,true,by omega,?_,?_,by omega,by omega,?_,?_⟩⟩
    · simp; omega
    · have e := E (i-a) (by omega)
      rw [show a+(i-a)=i by omega, show a+p+(i-a)=i+p by omega,
          at_put hi, right_put hi (by omega)] at e
      exact e.symm
    · intro t ht
      have e := E t (by omega)
      rw [left_put hi (by omega),right_put hi (by omega)] at e
      rw [show i-(i-a)+t=a+t by omega,show i+p-1-(i-a)+t=a+p+t-1 by omega]
      exact e
    · intro t ht
      have e := E (i-a+1+t) (by omega)
      rw [right_put hi (by omega),right_put hi (by omega),
          show a+(i-a+1+t)-1 = i+t by omega,
          show a+p+(i-a+1+t)-1=i+p-1+1+t by omega] at e
      exact e
  · refine ⟨⟨i-p,i-(a+p),a+2*p-i-1,false,by omega,?_,?_,by omega,by omega,?_,?_⟩⟩
    · simp; omega
    · have e := E (i-(a+p)) (by omega)
      rw [show a+(i-(a+p))=i-p by omega,show a+p+(i-(a+p))=i by omega,
          left_put hi (by omega), at_put hi] at e
      exact e
    · intro t ht
      have e := E t (by omega)
      rw [left_put hi (by omega),left_put hi (by omega)] at e
      rw [show i-(i-(a+p))+t=a+p+t by omega,show i-p-(i-(a+p))+t=a+t by omega]
      exact e.symm
    · intro t ht
      have e := E (i-(a+p)+1+t) (by omega)
      rw [left_put hi (by omega),right_put hi (by omega),
          show a+(i-(a+p)+1+t)=i-p+1+t by omega,
          show a+p+(i-(a+p)+1+t)-1=i+t by omega] at e
      exact e.symm

end Witness

section Apart

variable {w : W} {r : ℕ}

def RightPart (w : W) (i j r : ℕ) : Prop :=
  j+1+2*r ≤ w.length ∧ EqBlock w i (j+1) (2*r)

def LeftPart (w : W) (i j r : ℕ) : Prop :=
  2*r ≤ i ∧ 2*r ≤ j ∧ j < w.length ∧ EqBlock w (i-2*r) (j-2*r) (2*r)

lemma apart_right (h : squareFree w = true)
    (u : RightPart w i j r) (v : RightPart w a b r)
    (ne : 0 < a → w[b]? ≠ w[a-1]?)
    (lt : i < a) (le : a ≤ i+r)
    (d₁ : i+b ≤ j+a+r) (d₂ : j+a ≤ i+b+r) : False := by
  obtain ⟨uj,U⟩ := u
  obtain ⟨vb,V⟩ := v
  have E : EqBlock w (j+1+(a-i)) (b+1) r := by
    intro t ht
    have e := U (a-i+t) (by omega)
    rw [show i+(a-i+t)=a+t by omega,← Nat.add_assoc] at e
    exact e.symm.trans (V t (by omega))
  have eq := near_equal h (by omega) (by omega) (by omega) (by omega) E
  have e := U (a-1-i) (by omega)
  rw [show i+(a-1-i)=a-1 by omega,show j+1+(a-1-i)=b by omega] at e
  exact ne (by omega) e.symm

lemma apart_left (h : squareFree w = true)
    (u : LeftPart w i j r) (v : LeftPart w a b r)
    (ne : i < w.length → w[j]? ≠ w[i]?)
    (lt : i < a) (le : a ≤ i+r)
    (d₁ : i+b ≤ j+a+r) (d₂ : j+a ≤ i+b+r) : False := by
  obtain ⟨ui,uj,uj',U⟩ := u
  obtain ⟨va,vb,vb',V⟩ := v
  have E : EqBlock w (j-r) (b-(a-i)-r) r := by
    intro t ht
    have e := U (r+t) (by omega)
    have f := V (r-(a-i)+t) (by omega)
    rw [show i-2*r+(r+t)=i-r+t by omega,show j-2*r+(r+t)=j-r+t by omega] at e
    rw [show a-2*r+(r-(a-i)+t)=i-r+t by omega,
        show b-2*r+(r-(a-i)+t)=b-(a-i)-r+t by omega] at f
    exact e.symm.trans f
  have eq := near_equal h (by omega) (by omega) (by omega) (by omega) E
  have e := V (2*r-(a-i)) (by omega)
  rw [show a-2*r+(2*r-(a-i))=i by omega,show b-2*r+(2*r-(a-i))=j by omega] at e
  have hlen : a ≤ w.length := by
    by_contra! hgt
    have f := V (2*r-1) (by omega)
    rw [show a-2*r+(2*r-1) = a-1 by omega, show b-2*r+(2*r-1) = b-1 by omega,
        List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at f
    contradiction
  exact ne (by omega) e.symm

end Apart

section Bands

variable {w : W} {c : Fin 3} {r : ℕ}

def Clean (w : W) (i m : ℕ) (c : Fin 3) : Prop :=
  ∀ a p, p < m → ¬Square (put w i c) a p

def Eligible (w : W) (i m : ℕ) : Prop :=
  i ≤ w.length ∧ ∃ c, Clean w i m c

def Band (w : W) (i m : ℕ) : Prop :=
  i ≤ w.length ∧ ∃ c, Clean w i m c ∧
    ∃ a p, p < m+(m/4+1) ∧ Square (put w i c) a p

structure Mark (w : W) (i m : ℕ) where
  j : ℕ
  p : ℕ
  forward : Bool
  side : Bool
  ci : i ≤ w.length
  cj : j < w.length
  pl : m ≤ p
  ph : p < m+(m/4+1)
  loc : if forward then j+1=i+p else j+p=i
  avoidL : 0 < i → w[j]? ≠ w[i-1]?
  avoidR : i < w.length → w[j]? ≠ w[i]?
  edge : if side then RightPart w i j (m/4) else LeftPart w i j (m/4)

lemma match_mark (hs : squareFree w = true) (hm : 4 ≤ m)
    (hb : Band w i m) : Nonempty (Mark w i m) := by
  obtain ⟨hi,c,ok,a,p,hp,sq⟩ := hb
  have pm : m ≤ p := le_of_not_gt (fun lt => ok a p lt sq)
  obtain ⟨e⟩ := get_encounter hs hi sq
  obtain ⟨f,g⟩ := avoid_neighbors hi (fun a => ok a 1 (by omega))
  rw [← e.letter] at f g
  obtain ⟨li,lj⟩ := e.low
  obtain ⟨ui,uj⟩ := e.high
  have sp := e.span
  by_cases h : 2*(m/4) ≤ e.y
  · refine ⟨⟨e.j,p,e.forward,true,hi,by omega,pm,hp,e.offset,f,g,?_⟩⟩
    exact show RightPart w i e.j (m/4) from
      ⟨by omega,fun t ht => e.right t (by omega)⟩
  · refine ⟨⟨e.j,p,e.forward,false,hi,by omega,pm,hp,e.offset,f,g,?_⟩⟩
    show LeftPart w i e.j (m/4)
    refine ⟨by omega,by omega,by omega,?_⟩
    intro t ht
    have eq := e.left (e.x-2*(m/4)+t) (by omega)
    rw [show i-e.x+(e.x-2*(m/4)+t) = i-2*(m/4)+t by omega,
        show e.j-e.x+(e.x-2*(m/4)+t) = e.j-2*(m/4)+t by omega] at eq
    exact eq

end Bands

section Slots

variable {w : W} {r : ℕ}

def basePos (n i : ℕ) (f : Bool) : ℕ := if f then i else n-i

def label (u : Mark w i m) : Bool × Bool × ℕ :=
  (u.forward,u.side,basePos w.length i u.forward / (m/4+1))

lemma label_bound (hm : 4 ≤ m) (u : Mark w i m) :
    (label u).2.2 < w.length / (m/4+1) := by
  have hoff := u.loc
  have := u.pl
  have hj := u.cj
  have hi := u.ci
  have hroom : basePos w.length i u.forward + (m/4+1) ≤ w.length := by
    unfold basePos
    split at hoff <;> simp [*] <;> omega
  change _ / (m/4+1) + 1 ≤ _
  apply (Nat.le_div_iff_mul_le (by omega : 0 < m/4+1)).mpr
  rw [Nat.succ_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans hroom

lemma same_bucket (h : x / (r+1) = y / (r+1)) :
    x ≤ y+r ∧ y ≤ x+r := by
  have eq := Nat.div_add_mod x (r+1)
  have ey := Nat.div_add_mod y (r+1)
  have hx := Nat.mod_lt x (by omega : 0 < r+1)
  have hy := Nat.mod_lt y (by omega : 0 < r+1)
  rw [h] at eq
  omega

lemma no_collision (hs : squareFree w = true)
    (u : Mark w i m) (v : Mark w a m)
    (e : label u = label v) (lt : i < a) : False := by
  simp only [label,Prod.mk.injEq] at e
  obtain ⟨hf,hsd,hdiv⟩ := e
  have hnear := same_bucket hdiv
  have ci := u.ci
  have ca := v.ci
  have ou := u.loc
  have ov := v.loc
  rw [← hf] at hnear ov
  have pl := u.pl
  have pl' := v.pl
  have ph := u.ph
  have ph' := v.ph
  have rel : a ≤ i+m/4 ∧ i+v.j ≤ u.j+a+m/4 ∧ u.j+a ≤ i+v.j+m/4 := by
    unfold basePos at hnear
    cases how : u.forward <;> simp [how] at ou ov hnear <;> omega
  have su := u.edge
  have sv := v.edge
  rw [← hsd] at sv
  cases h : u.side <;> simp [h] at su sv
  · exact apart_left hs su sv u.avoidR lt rel.1 rel.2.1 rel.2.2
  · exact apart_right hs su sv v.avoidL lt rel.1 rel.2.1 rel.2.2

end Slots

section Count

open Finset
variable {w : W} {S : Finset ℕ}

lemma band_card (hs : squareFree w = true) (hm : 4 ≤ m)
    (all : ∀ i ∈ S, Band w i m) :
    S.card ≤ 4 * (w.length / (m/4+1)) := by
  let T := (univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ range (w.length / (m/4+1)))
  let M : ∀ i : ↥S, Mark w i.val m :=
    fun i => Classical.choice (match_mark hs hm (all i i.property))
  let f : ↥S → ↥T := fun i =>
    ⟨label (M i),by
      simp only [T,mem_product,mem_univ,mem_range,true_and]
      exact label_bound hm _⟩
  have inj : Function.Injective f := by
    intro i a eq
    have e : label (M i) = label (M a) := congrArg Subtype.val eq
    apply Subtype.ext
    rcases lt_trichotomy i.val a.val with h|h|h
    · exact (no_collision hs _ _ e h).elim
    · exact h
    · exact (no_collision hs _ _ e.symm h).elim
  have h := Finset.card_le_card_of_injective inj
  have ht : T.card = 4 * (w.length / (m/4+1)) := by
    simp [T,← mul_assoc]
  exact h.trans ht.le

lemma scale (hs : squareFree w = true) (hm : 4 ≤ m)
    (all : ∀ i ∈ S, Band w i m) :
    m*S.card ≤ 16*w.length := by
  calc
    m*S.card ≤ (4*(m/4+1)) * (4 * (w.length / (m/4+1))) :=
      Nat.mul_le_mul (by omega) (band_card hs hm all)
    _ = 16 * (w.length / (m/4+1) * (m/4+1)) := by ring
    _ ≤ 16*w.length := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end Count

section Pack

open Finset
variable {w : W} {S : Finset ℕ}

def Bad (w : W) (i m : ℕ) : Prop :=
  i ≤ w.length ∧ ∃ c, Clean w i m c ∧ squareFree (put w i c) ≠ true

lemma long_enough (h : Bad w i m) : 2*m ≤ w.length+1 := by
  obtain ⟨hi,c,ok,no⟩ := h
  rw [ne_eq, test_iff] at no
  push Not at no
  obtain ⟨a,p,sq⟩ := no
  have pm : m ≤ p := le_of_not_gt (fun lt => ok a p lt sq)
  have he := sq.2.1
  rw [size_put hi] at he
  omega

lemma residual (h : Bad w i m) (h' : ¬Band w i m) :
    Bad w i (m+(m/4+1)) := by
  obtain ⟨hi,c,ok,no⟩ := h
  exact ⟨hi,c,fun a p hp sq => h' ⟨hi,c,ok,a,p,hp,sq⟩,no⟩

lemma combine_bounds {s t : ℕ} (ha : m*s ≤ 16*n)
    (hb : (m+(m/4+1))*(t+128) ≤ 80*(n+1)) :
    m*((s+t)+128) ≤ 80*(n+1) := by
  have aux : 5*m ≤ 4*(m+(m/4+1)) := by omega
  have h : 5*m*(t+128) ≤ 4*(80*(n+1)) := (Nat.mul_le_mul_right (t+128) aux).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hb)
  rw [mul_assoc] at h
  rw [add_assoc, mul_add m s]
  omega

theorem packed {S : Finset ℕ} {m : ℕ} (hs : squareFree w = true) (hm : 4 ≤ m)
    (ne : S.Nonempty) (all : ∀ i ∈ S, Bad w i m) :
    2*m ≤ w.length+1 ∧ m*(S.card+128) ≤ 80*(w.length+1) := by
  classical
  obtain ⟨i,hi⟩ := ne
  have bound := long_enough (all i hi)
  refine ⟨bound,?_⟩
  let A := S.filter (fun i => Band w i m)
  let B := S.filter (fun i => ¬Band w i m)
  have hcard : A.card+B.card = S.card := card_filter_add_card_filter_not _
  have small : m*A.card ≤ 16*w.length :=
    scale hs hm (fun i hi => (mem_filter.mp hi).2)
  rw [← hcard]
  by_cases h : B.Nonempty
  · have rest : ∀ i ∈ B, Bad w i (m+(m/4+1)) := by
      intro i hi
      obtain ⟨hi',hk⟩ := mem_filter.mp hi
      exact residual (all i hi') hk
    have ub := packed (S:=B) (m:=m+(m/4+1)) hs (by omega : 4 ≤ m+(m/4+1)) h rest
    exact combine_bounds small ub.2
  · have hb : B.card = 0 := by simp [not_nonempty_iff_eq_empty.mp h]
    rw [hb, add_zero, mul_add]
    omega
termination_by w.length+1-m
decreasing_by omega

end Pack

end Ternary

theorem OMA.solution : OMA.R_nonchalant_words_three_letters_R1.H1 := by
  intro w m S hs hm ne all
  apply Ternary.packed hs hm ne
  intro i hi
  obtain ⟨le,c,no,ok⟩ := all i hi
  refine ⟨le,c,?_,no⟩
  intro a p hp sq
  obtain ⟨lo,up⟩ := Ternary.through_cut hs le sq
  obtain ⟨t,ht,neq⟩ := ok a p sq.1 hp lo up sq.2.1
  exact neq (sq.2.2 t ht)
