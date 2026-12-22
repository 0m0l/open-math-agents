import OMAReductions.R_arxiv_2005_05505_R1
import Mathlib

/-
# Four-letter avoidance for two classes of patterns

Credit: @William7743 with OpenAI Codex.
This proves H2 of @artnoage's reduction of arXiv:2005.05505.

The conflicting-parity palindrome criterion is from the paper by
Pascal Ochem and Matthieu Rosenfeld linked above.
We implement the four-letter fixed point 01/21/03/23 used for locked
patterns by Baker, McNulty and Taylor. See also Clark's thesis, section 1.7,
https://www.lirmm.fr/~ochem/morphisms/clark_thesis.pdf .
Two adjacent symbols decode the previous-scale symbol in either alignment.
A conflicting parity forces all the substituted blocks to have even length,
so a forbidden occurrence would descend to a shorter one.

For doubled patterns with at least three variables we use a direct
weighted extension count in the spirit of the power series method
for pattern avoidance. Each variable costs at most 16/33 at weight
2/7, so the number of avoiding words grows by a factor at least 7/2.
A compactness argument supplies the infinite word. With fewer variables,
we use square avoidance instead. The stronger three-letter doubled-pattern
theorem (Ochem, arXiv:1510.01753) is not needed.
-/

namespace FourLetter
open OMA.S_arxiv_2005_05505

abbrev Letter := Fin 4
abbrev Word := List Letter
abbrev Pattern := List ℕ

def Repeated (p : Pattern) : Prop := ∀ x ∈ p, 2 ≤ p.count x

def Separated (p : Pattern) : Prop :=
  ∀ i j : ℕ, ∀ (hi : i < p.length) (hj : j < p.length),
    p[i] = p[j] → i%2 = j%2

def Nonerasing (p : Pattern) (f : ℕ → Word) : Prop := ∀ x ∈ p, f x ≠ []

def Reads (w : ℕ → Letter) (i : ℕ) (u : Word) : Prop :=
  ∀ j : ℕ, ∀ hj : j < u.length, w (i+j) = u[j]

theorem reads_iff (w : ℕ → Letter) (i : ℕ) (u : Word) :
    Reads w i u ↔ List.ofFn (fun j : Fin u.length => w (i+j)) = u := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp
    intro j hj hj'
    rw [List.getElem_ofFn]
    exact h _ hj'
  · intro h j hj
    have k : j < (List.ofFn (fun j : Fin u.length => w (i+j))).length := by simpa using hj
    have he := List.getElem_ofFn (f:=fun j : Fin u.length => w (i+j)) k
    exact he.symm.trans (by simp only [h])

theorem Reads.left {w : ℕ → Letter} {i : ℕ} {a b : Word} (h : Reads w i (a++b)) :
    Reads w i a := by
  intro j hj
  exact (h j (by simp; omega)).trans (List.getElem_append_left hj)

theorem Reads.right {w : ℕ → Letter} {i : ℕ} {a b : Word} (h : Reads w i (a++b)) :
    Reads w (i+a.length) b := by
  intro j hj
  have he := h (a.length+j) (by simp [hj])
  rw [List.getElem_append_right (by omega)] at he
  simpa [Nat.add_assoc] using he

theorem Reads.head {w : ℕ → Letter} {i : ℕ} {a : Word} (h : Reads w i a)
    (ne : a ≠ []) : w i = a.headD 0 := by
  cases a with
  | nil => contradiction
  | cons x xs => exact h 0 (by simp)

theorem Reads.pair {w : ℕ → Letter} {i : ℕ} {a b : Letter} {u : Word}
    (h : Reads w i (a::b::u)) :
    w i = a ∧ w (i+1) = b ∧ Reads w (i+2) u := by
  exact ⟨h 0 (by simp), h 1 (by simp),
    (show Reads w i ([a,b]++u) from h).right⟩

theorem Reads.of_infix {w : ℕ → Letter} {i : ℕ} {a b : Word}
    (h : Reads w i b) (sub : List.IsInfix a b) : ∃ j, Reads w j a := by
  obtain ⟨x,y,rfl⟩ := sub
  exact ⟨_, h.left.right⟩

theorem Nonerasing.pos {p : Pattern} {f : ℕ → Word}
    (hne : Nonerasing p f) (np : p ≠ []) : 0 < (p.flatMap f).length := by
  apply List.length_pos_iff.mpr
  intro bad
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ np
  exact hne x hx (List.flatMap_eq_nil_iff.mp bad x hx)

theorem from_cases
    (d : ∀ p : Pattern, p ≠ [] → Repeated p → KAvoidable 4 p)
    (e : ∀ p : Pattern, p ≠ [] → p.reverse=p → ¬ Separated p → KAvoidable 4 p) :
    OMA.R_arxiv_2005_05505_R1.H2 := by
  intro p hn hs
  rcases hs with hd | ⟨rev,hbad⟩
  · exact d p hn hd
  · exact e p hn rev hbad

def secondLetter (x : Letter) : Letter := ⟨1+2*(x.val/2),by omega⟩

def dean (n : ℕ) : Letter :=
  if n % 2 = 0 then ⟨2*(n/2%2),by omega⟩
  else secondLetter (dean (n/2))
termination_by n
decreasing_by omega

theorem colour (n : ℕ) : (dean n).val%2 = n%2 := by
  rw [dean]
  split <;> simp only [secondLetter] <;> omega

theorem even_at (k : ℕ) : (dean (2*k)).val = 2*(k%2) := by
  rw [dean, if_pos (by omega)]
  simp

theorem odd_at (k : ℕ) : (dean (2*k+1)).val = 1+2*((dean k).val/2) := by
  rw [dean, if_neg (by omega),show (2*k+1)/2=k by omega]
  rfl

def decode (a b : Letter) : Letter :=
  if a.val%2=0 then ⟨a.val/2+2*(b.val/2),by omega⟩
  else ⟨1-b.val/2+2*(a.val/2),by omega⟩

theorem recover_even (k : ℕ) :
    decode (dean (2*k)) (dean (2*k+1)) = dean k := by
  apply Fin.ext
  unfold decode
  rw [if_pos (by rw [even_at];omega)]
  simp only [even_at,odd_at]
  have := colour k
  omega

theorem recover_odd (k : ℕ) :
    decode (dean (2*k+1)) (dean (2*k+1+1)) = dean k := by
  apply Fin.ext
  unfold decode
  rw [if_neg (by rw [odd_at];omega),show 2*k+1+1=2*(k+1) by omega]
  simp only [even_at,odd_at]
  have := colour k
  omega

theorem recover (i : ℕ) : decode (dean i) (dean (i+1)) = dean (i/2) := by
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with h|h
  · exact (by rw [← h] : decode (dean i) (dean (i+1)) =
        decode (dean (2*(i/2))) (dean (2*(i/2)+1))).trans (recover_even (i/2))
  · exact (by rw [← h] : decode (dean i) (dean (i+1)) =
        decode (dean (2*(i/2)+1)) (dean (2*(i/2)+1+1))).trans (recover_odd (i/2))

def halve : Word → Word
  | [] => []
  | [_] => []
  | a::b::u => decode a b :: halve u

theorem halve_length (u : Word) : (halve u).length = u.length/2 := by
  induction u using halve.induct with
  | case1 => rfl
  | case2 a => simp [halve]
  | case3 a b u ih => simp only [halve,List.length_cons,ih];omega

theorem halve_append (u v : Word) (h : u.length%2=0) :
    halve (u++v) = halve u ++ halve v := by
  induction u using halve.induct with
  | case1 => rfl
  | case2 a => simp at h
  | case3 a b u ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append,halve,ih (by omega)]

theorem Reads.halve_word {i : ℕ} {u : Word} (h : Reads dean i u) :
    Reads dean (i/2) (halve u) := by
  induction u using halve.induct generalizing i with
  | case1 => intro j hj; simp [halve] at hj
  | case2 a => intro j hj; simp [halve] at hj
  | case3 a b u ih =>
    obtain ⟨ha,hb,ht⟩ := h.pair
    have tail := ih ht
    rw [halve]
    intro j hj
    cases j with
    | zero =>
      have r := recover i
      rw [ha,hb] at r
      exact r.symm
    | succ j =>
      have z := tail j (by simpa using hj)
      rw [show (i+2)/2+j = i/2+(j+1) by omega] at z
      exact z

def startBit (f : ℕ → Word) (x : ℕ) := ((f x).headD 0).val % 2

def follows (f : ℕ → Word) (x y : ℕ) : Prop :=
  (startBit f x + (f x).length)%2 = startBit f y

theorem start_eq {f : ℕ → Word} {i x : ℕ} (u : Pattern)
    (hne : f x ≠ []) (h : Reads dean i ((x::u).flatMap f)) :
    startBit f x = i%2 := by
  rw [List.flatMap_cons] at h
  unfold startBit
  rw [← h.left.head hne,colour]

theorem boundary_chain {f : ℕ → Word} {i : ℕ} {p : Pattern}
    (ne : Nonerasing p f) (h : Reads dean i (p.flatMap f)) :
    List.IsChain (follows f) p := by
  induction p generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have e := start_eq (y::ys) (ne x (by simp)) h
      rw [List.flatMap_cons] at h
      have e' := start_eq ys (ne y (by simp)) h.right
      apply List.IsChain.cons_cons
      · unfold follows
        rw [e,e']
        omega
      · exact ih (fun t ht => ne t (List.mem_cons_of_mem x ht)) h.right

theorem block_parity {p : Pattern} {f : ℕ → Word} (rev : p.reverse = p)
    (bad : ¬ Separated p) (chain : List.IsChain (follows f) p) :
    ∀ x ∈ p, (f x).length%2 = 0 := by
  have backwards := List.isChain_reverse.mp (show List.IsChain (follows f) p.reverse by rwa [rev])
  have next := List.isChain_iff_getElem.mp chain
  have prior := List.isChain_iff_getElem.mp backwards
  have pos : 0 < p.length := by
    by_contra! zp
    exact bad (fun i j hi hj hij => by omega)
  have constant (i : ℕ) (hi : i < p.length) :
      (f p[i]).length%2 = (f p[0]).length%2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e₁ : follows f p[i] p[i+1] := next i hi
      have e₂ : follows f p[i+1] p[i] := prior i hi
      unfold follows at e₁ e₂
      have ei := ih (by omega)
      omega
  have first : (f p[0]).length%2 = 0 := by
    by_contra hf
    apply bad
    have walk (i : ℕ) (hi : i < p.length) :
        startBit f p[i] = (startBit f p[0] + i)%2 := by
      induction i with
      | zero => unfold startBit;omega
      | succ i ih =>
        have e₁ : follows f p[i] p[i+1] := next i hi
        unfold follows at e₁
        have e₂ := constant i (by omega)
        have ei := ih (by omega)
        omega
    intro i j hi hj eq
    have q := walk i hi
    rw [eq,walk j hj] at q
    omega
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact (constant i hi).trans first

theorem shorten {f : ℕ → Word} {p : Pattern} (even : ∀ x ∈ p, (f x).length%2=0) :
    halve (p.flatMap f) = p.flatMap (fun x => halve (f x)) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,halve_append _ _ (even _ (by simp)),
      ih (fun y hy => even y (List.mem_cons_of_mem _ hy))]

theorem no_read (p : Pattern) (hn : p ≠ []) (rev : p.reverse = p)
    (bad : ¬ Separated p) (n : ℕ) :
    ∀ f : ℕ → Word, ∀ i : ℕ, Nonerasing p f → Reads dean i (p.flatMap f) →
      (p.flatMap f).length ≤ n → False := by
  induction n with
  | zero =>
    intro f i ne _ le
    exact (ne.pos hn).not_ge le
  | succ n ih =>
    intro f i ne r le
    have even := block_parity rev bad (boundary_chain ne r)
    apply ih (fun x => halve (f x)) (i/2)
    · intro x hx
      have hp := List.length_pos_iff.mpr (ne x hx)
      apply List.length_pos_iff.mp
      rw [halve_length]
      have := even x hx
      omega
    · rw [← shorten even]
      exact r.halve_word
    · rw [← shorten even,halve_length]
      omega

theorem avoid_palindrome (p : Pattern) (hn : p ≠ []) (rev : p.reverse = p)
    (bad : ¬ Separated p) : KAvoidable 4 p := by
  refine ⟨dean,?_⟩
  rintro ⟨f,ne,i,h⟩
  exact no_read p hn rev bad _ f i ne ((reads_iff _ _ _).mpr h) le_rfl

theorem avoid_square {p t : Pattern} (ht : t ≠ []) (hs : List.IsInfix (t++t) p) :
    KAvoidable 4 p := by
  refine ⟨dean,?_⟩
  rintro ⟨f,hf,i,h⟩
  have good : Nonerasing t f := by
    intro x hx
    apply hf
    obtain ⟨a,b,rfl⟩ := hs
    simp [hx]
  obtain ⟨j,hj⟩ := ((reads_iff _ _ _).mpr h).of_infix (hs.flatMap f)
  rw [List.flatMap_append] at hj
  let g : ℕ → Word := fun _ => t.flatMap f
  have dup : Reads dean j (([0,0] : Pattern).flatMap g) := by
    simpa [g] using hj
  have ne : Nonerasing [0,0] g := fun _ _ => List.length_pos_iff.mp (good.pos ht)
  have mixed : ¬ Separated [0,0] := by
    intro a
    exact absurd (a 0 1 (by decide) (by decide) rfl) (by decide)
  exact no_read [0,0] (by decide) rfl mixed _ g j ne dup le_rfl

theorem two_letters (p : Pattern) (n : p.toFinset.card ≤ 2)
    {x y z : ℕ} (hx : x ∈ p) (hy : y ∈ p) (hz : z ∈ p) (xy : x ≠ y) (yz : y ≠ z) :
    x = z := by
  by_contra xz
  have sub : ({x,y,z} : Finset ℕ) ⊆ p.toFinset := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp_all
  have eq : ({x,y,z} : Finset ℕ).card = 3 := by simp [xy,xz,yz]
  have h := Finset.card_le_card sub
  omega

theorem small_pattern (p : Pattern) (np : p ≠ []) (rep : Repeated p)
    (few : p.toFinset.card ≤ 2) : KAvoidable 4 p := by
  match p with
  | [] => contradiction
  | [a] =>
    have h := rep a (by simp)
    simp at h
  | a::b::tail =>
    by_cases eq : a=b
    · subst b
      exact avoid_square (t:=[a]) (by simp) (List.infix_append_left (l₁:=[a,a]) (l₂:=tail))
    cases tail with
    | nil =>
      have h := rep a (by simp)
      simp [eq] at h
    | cons c tail =>
      by_cases bc : b=c
      · subst c
        exact avoid_square (t:=[b]) (by simp)
          (List.infix_cons (List.infix_append_left (l₁:=[b,b]) (l₂:=tail)))
      cases tail with
      | nil =>
        have h := rep b (by simp)
        simp [eq,bc] at h
      | cons d tail =>
        by_cases cd : c=d
        · subst d
          exact avoid_square (t:=[c]) (by simp)
            (List.infix_cons (List.infix_cons (List.infix_append_left (l₁:=[c,c]) (l₂:=tail))))
        have ac := two_letters _ few (by simp) (by simp) (by simp) eq bc
        have bd := two_letters _ few (by simp) (by simp) (by simp) bc cd
        subst c
        subst d
        exact avoid_square (t := [a,b]) (by simp) (List.infix_append_left (l₁:=[a,b,a,b]) (l₂:=tail))

open Finset

def words (n : ℕ) : Finset Word :=
  (Finset.univ : Finset (Fin n → Letter)).image List.ofFn

theorem mem_words {n : ℕ} {x : Word} : x ∈ words n ↔ x.length = n := by
  rw [words,Finset.mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact List.length_ofFn
  · intro h
    subst n
    exact ⟨x.get,Finset.mem_univ _,List.ofFn_get x⟩

theorem card_words (n : ℕ) : (words n).card = 4^n := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def bag (n : ℕ) : Finset Word := (range n).biUnion (fun k => words (k+1))

theorem mem_bag {n : ℕ} {x : Word} : x ∈ bag n ↔ 0 < x.length ∧ x.length ≤ n := by
  rw [bag,mem_biUnion]
  simp only [mem_range,mem_words]
  constructor
  · rintro ⟨k,hk,he⟩
    omega
  · intro hx
    exact ⟨x.length-1,by omega,by omega⟩

theorem geometric (n : ℕ) :
    (∑ k ∈ range n, (16/49:ℝ)^(k+1)) ≤ 16/33 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ (16/49:ℝ) (_+1), ← sum_mul]
    norm_num
    linarith only [ih]

theorem bag_bound (n : ℕ) :
    (∑ x : ↥(bag n), (2/7:ℝ)^(2*x.val.length)) ≤ 16/33 := by
  let w (u : Word) := (2/7:ℝ)^(2*u.length)
  have split : (∑ u ∈ bag n, w u) =
      ∑ k ∈ range n, ∑ u ∈ words (k+1), w u := by
    unfold bag
    apply Finset.sum_biUnion
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro u hi hj
    have a := mem_words.mp hi
    have b := mem_words.mp hj
    omega
  change (∑ x : ↥(bag n), w x.val) ≤ _
  rw [← Finset.sum_subtype (bag n) (fun _ => Iff.rfl) w,split]
  apply le_trans _ (geometric n)
  apply Finset.sum_le_sum
  intro k _
  have h : ∀ u ∈ words (k+1), w u = (2/7:ℝ)^(2*(k+1)) := by
    intro u hu
    unfold w
    rw [mem_words.mp hu]
  rw [Finset.sum_congr rfl h,Finset.sum_const,card_words,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_pow]
  norm_num

theorem flat_length (p : Pattern) (f : ℕ → Word) (V : Finset ℕ)
    (inc : ∀ x ∈ p, x ∈ V) :
    (p.flatMap f).length = ∑ x ∈ V, p.count x * (f x).length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have mem := inc a (by simp)
    have sub : ∀ x ∈ p, x ∈ V := fun x hx => inc x (List.mem_cons_of_mem a hx)
    rw [List.flatMap_cons,List.length_append,ih sub]
    simp only [List.count_cons,beq_iff_eq,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
    simp [Finset.sum_ite_eq,mem,add_comm]

abbrev Assignment (p : Pattern) (N : ℕ) := ↥p.toFinset → ↥(bag N)

def extend (p : Pattern) (N : ℕ) (a : Assignment p N) (x : ℕ) : Word :=
  if h : x ∈ p.toFinset then (a ⟨x,h⟩).val else []

theorem extend_get (p : Pattern) (N : ℕ) (a : Assignment p N) (x : ↥p.toFinset) :
    extend p N a x.val = (a x).val := by
  simp only [extend,dif_pos x.property]

theorem extend_ne (p : Pattern) (N : ℕ) (a : Assignment p N) :
    Nonerasing p (extend p N a) := by
  intro x hx
  let z : ↥p.toFinset := ⟨x,List.mem_toFinset.mpr hx⟩
  change extend p N a z.val ≠ []
  rw [extend_get]
  exact List.length_pos_iff.mp (mem_bag.mp (a z).property).1

theorem doubled_lower (p : Pattern) (N : ℕ) (a : Assignment p N) (h : Repeated p) :
    (∑ z : ↥p.toFinset, 2*(a z).val.length) ≤ (p.flatMap (extend p N a)).length := by
  rw [flat_length p _ p.toFinset (by simp),Finset.sum_subtype p.toFinset (fun _ => Iff.rfl)]
  apply Finset.sum_le_sum
  intro z _
  rw [extend_get]
  exact Nat.mul_le_mul_right _ (h _ (List.mem_toFinset.mp z.property))

theorem doubled_weight (p : Pattern) (N : ℕ) (h : Repeated p) (wide : 3 ≤ p.toFinset.card) :
    (∑ a : Assignment p N, (2/7:ℝ) ^ (p.flatMap (extend p N a)).length) ≤ (16/33:ℝ)^3 := by
  let f (_ : ↥p.toFinset) (x : ↥(bag N)) := (2/7:ℝ) ^ (2*x.val.length)
  calc
    _ ≤ ∑ a : Assignment p N, ∏ z : ↥p.toFinset, f z (a z) := by
      apply Finset.sum_le_sum
      intro a _
      unfold f
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (doubled_lower p N a h)
    _ = ∏ z : ↥p.toFinset, ∑ x : ↥(bag N), f z x :=
      (Fintype.prod_sum (κ := fun _ => ↥(bag N)) f).symm
    _ ≤ ∏ _z : ↥p.toFinset, (16/33:ℝ) := by
      exact Finset.prod_le_prod (by intros;unfold f;positivity) (fun _ _ => bag_bound N)
    _ = (16/33:ℝ)^p.toFinset.card := by rw [prod_const,card_univ,Fintype.card_coe]
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) wide

def Safe (p : Pattern) (u : Word) : Prop :=
  ∀ f : ℕ → Word, Nonerasing p f → ¬ List.IsInfix (p.flatMap f) u

noncomputable def good (p : Pattern) (n : ℕ) : Finset Word := by
  classical
  exact (words n).filter (Safe p)

theorem mem_good {p : Pattern} {u : Word} {n : ℕ} :
    u ∈ good p n ↔ u.length=n ∧ Safe p u := by
  classical
  simp only [good,Finset.mem_filter,mem_words]

theorem Safe.sub {p : Pattern} {u v : Word} (h : Safe p u) (hv : List.IsInfix v u) :
    Safe p v := fun f hne bad => h f hne (bad.trans hv)

theorem length_le (p : Pattern) (f : ℕ → Word) (x : ℕ) (hx : x ∈ p) :
    (f x).length ≤ (p.flatMap f).length := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem map_equal (p : Pattern) (f g : ℕ → Word) (eq : ∀ x ∈ p, f x = g x) :
    p.flatMap f = p.flatMap g := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.flatMap_cons,List.flatMap_cons, eq a (by simp),
      ih (fun x hx => eq _ (List.mem_cons_of_mem _ hx))]

theorem encode (p : Pattern) (N : ℕ) (f : ℕ → Word) (ne : Nonerasing p f)
    (le : (p.flatMap f).length ≤ N) :
    ∃ a : Assignment p N, p.flatMap (extend p N a) = p.flatMap f := by
  have legal (x : ↥p.toFinset) : f x.val ∈ bag N := by
    have mem := List.mem_toFinset.mp x.property
    exact mem_bag.mpr ⟨List.length_pos_iff.mpr (ne _ mem),(length_le _ _ _ mem).trans le⟩
  let a : Assignment p N := fun x => ⟨f x.val,legal x⟩
  refine ⟨a,map_equal _ _ _ ?_⟩
  intro x hx
  exact extend_get p N a ⟨x,List.mem_toFinset.mpr hx⟩

theorem bad_prefix {p : Pattern} (np : p ≠ []) {u : Word} {a : Letter}
    (safe : Safe p u) (bad : ¬Safe p (a::u)) :
    ∃ f : ℕ → Word, Nonerasing p f ∧ ∃ v : Word, p.flatMap f ++ v = a::u ∧ Safe p v := by
  classical
  unfold Safe at bad
  push Not at bad
  obtain ⟨f,ne,b⟩ := bad
  obtain ⟨x,y,e⟩ := b
  cases x with
  | nil =>
    have he : p.flatMap f ++ y = a::u := by simpa using e
    refine ⟨f,ne,y,he, safe.sub ?_⟩
    have hp := ne.pos np
    cases hz : p.flatMap f with
    | nil => rw [hz] at hp; simp at hp
    | cons z zs =>
      rw [hz,List.cons_append,List.cons.injEq] at he
      rw [← he.2]
      exact List.infix_append_right
  | cons b xs =>
    rw [List.cons_append,List.cons_append,List.cons.injEq] at e
    exact (safe f ne ⟨xs,y,e.2⟩).elim

noncomputable def grown (p : Pattern) (n : ℕ) : Finset Word :=
  (Finset.univ ×ˢ good p n).image (fun x : Letter × Word => x.1::x.2)

theorem card_grown (p : Pattern) (n : ℕ) :
    (grown p n).card = 4*(good p n).card := by
  have hin : Function.Injective (fun x : Letter × Word => x.1::x.2) := by
    intro a b h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  rw [grown,card_image_of_injective _ hin,card_product,card_univ,Fintype.card_fin]

noncomputable def lost (p : Pattern) (n : ℕ) (a : Assignment p n) : Finset Word :=
  let v := p.flatMap (extend p n a)
  if v.length ≤ n then (good p (n-v.length)).image (v ++ ·) else ∅

theorem cover (p : Pattern) (np : p ≠ []) (n : ℕ) :
    grown p n ⊆ good p (n+1) ∪ Finset.univ.biUnion (lost p (n+1)) := by
  intro v hv
  obtain ⟨⟨a,u⟩,hu,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨len,ok⟩ := mem_good.mp (Finset.mem_product.mp hu).2
  change a::u ∈ _
  by_cases safe : Safe p (a::u)
  · exact Finset.mem_union_left _ (mem_good.mpr ⟨by simp [len],safe⟩)
  obtain ⟨f,hf,t,he,ht⟩ := bad_prefix np ok safe
  have heq := congrArg List.length he
  rw [List.length_append,List.length_cons,len] at heq
  have le : (p.flatMap f).length ≤ n+1 := by omega
  obtain ⟨w,hw⟩ := encode p (n+1) f hf le
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨w,Finset.mem_univ _,?_⟩
  unfold lost
  simp only [hw,if_pos le]
  exact Finset.mem_image.mpr ⟨t,mem_good.mpr ⟨by omega,ht⟩,he⟩

theorem count_extensions (p : Pattern) (np : p ≠ []) (n : ℕ) :
    4*(good p n).card ≤ (good p (n+1)).card +
      ∑ a : Assignment p (n+1), (lost p (n+1) a).card := by
  rw [← card_grown]
  exact (Finset.card_le_card (cover p np n)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))

noncomputable def number (p : Pattern) (n : ℕ) : ℝ := (good p n).card

theorem number_nonneg (p : Pattern) (n : ℕ) : 0 ≤ number p n :=
  Nat.cast_nonneg _

theorem decay (p : Pattern) (n : ℕ)
    (h : ∀ m < n, (7/2:ℝ)*number p m ≤ number p (m+1)) (r : ℕ) (hr : r ≤ n) :
    number p (n-r) ≤ (2/7:ℝ)^r * number p n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a := h (n-(r+1)) (by omega)
    rw [show n-(r+1)+1=n-r by omega] at a
    rw [pow_succ]
    linarith only [a,ih (by omega)]

theorem lost_bound (p : Pattern) (hp : p ≠ []) (n : ℕ)
    (h : ∀ m < n, (7/2:ℝ)*number p m ≤ number p (m+1)) (a : Assignment p (n+1)) :
    ((lost p (n+1) a).card:ℝ) ≤
      (7/2:ℝ) * (2/7:ℝ)^(p.flatMap (extend p (n+1) a)).length * number p n := by
  let v := p.flatMap (extend p (n+1) a)
  have hv : 0 < v.length := (extend_ne p _ a).pos hp
  by_cases hi : v.length ≤ n+1
  · have sub : ((lost p (n+1) a).card : ℝ) ≤ number p (n+1-v.length) := by
      change (((if v.length ≤ n+1 then (good p (n+1-v.length)).image (v ++ ·)
        else ∅).card) : ℝ) ≤ _
      rw [if_pos hi]
      unfold number
      exact_mod_cast Finset.card_image_le
    apply sub.trans
    have t := decay p n h (v.length-1) (by omega)
    rw [show n+1-v.length=n-(v.length-1) by omega]
    apply t.trans
    change (2/7:ℝ)^(v.length-1) * number p n ≤ (7/2:ℝ)*(2/7:ℝ)^v.length * number p n
    have e : (2/7:ℝ)^v.length = (2/7:ℝ)^(v.length-1) * (2/7:ℝ) := by
      rw [← pow_succ,Nat.sub_add_cancel hv]
    rw [e]
    linarith
  · have empty : lost p (n+1) a = ∅ := if_neg hi
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (number_nonneg p n)

/-- With at least three variables, the weighted cost of all forbidden
extensions is bounded by half the number of good words at the previous length. -/
theorem loss_total (p : Pattern) (hp : p ≠ []) (rep : Repeated p)
    (wide : 3 ≤ p.toFinset.card) (n : ℕ)
    (h : ∀ m < n, (7/2:ℝ)*number p m ≤ number p (m+1)) :
    (∑ a : Assignment p (n+1), ((lost p (n+1) a).card:ℝ)) ≤ number p n / 2 := by
  calc
    _ ≤ ∑ a : Assignment p (n+1),
        (7/2:ℝ) * (2/7:ℝ)^(p.flatMap (extend p (n+1) a)).length * number p n :=
      Finset.sum_le_sum (fun a _ => lost_bound p hp n h a)
    _ = (7/2:ℝ) * (∑ a : Assignment p (n+1),
        (2/7:ℝ)^(p.flatMap (extend p (n+1) a)).length) * number p n := by
      rw [← sum_mul,← mul_sum]
    _ ≤ ((7/2:ℝ)*(16/33:ℝ)^3) * number p n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (doubled_weight p (n+1) rep wide) (by norm_num))
        (number_nonneg p n)
    _ ≤ _ := by linarith only [number_nonneg p n]

theorem growth (p : Pattern) (hp : p ≠ []) (rep : Repeated p)
    (wide : 3 ≤ p.toFinset.card) (n : ℕ) :
    (7/2:ℝ)*number p n ≤ number p (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : 4*number p n ≤ number p (n+1) +
        ∑ a : Assignment p (n+1), ((lost p (n+1) a).card:ℝ) := by
      unfold number
      exact_mod_cast count_extensions p hp n
    linarith only [he,loss_total p hp rep wide n ih]

theorem available (p : Pattern) (hp : p ≠ []) (rep : Repeated p)
    (wide : 3 ≤ p.toFinset.card) (n : ℕ) : (good p n).Nonempty := by
  have pos (m : ℕ) : 0 < number p m := by
    induction m with
    | zero =>
      have fits : ([] : Word) ∈ good p 0 := by
        refine mem_good.mpr ⟨rfl,?_⟩
        intro f hf bad
        obtain ⟨a,b,he⟩ := bad
        have hn : Nonerasing p f := hf
        have hlen := hn.pos hp
        have k := congrArg List.length he
        simp only [List.length_append,List.length_nil] at k
        omega
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,fits⟩)
    | succ m ih =>
      exact lt_of_lt_of_le (mul_pos (by norm_num) ih) (growth p hp rep wide m)
  exact Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (pos n))

open Filter

def pad (u : Word) (i : ℕ) : Letter := u.getD i 0

theorem extract_factor {u v : Word} {i : ℕ} (fits : i+v.length ≤ u.length)
    (r : Reads (pad u) i v) : List.IsInfix v u := by
  have he : (u.drop i).take v.length = v := by
    apply List.ext_getElem
    · rw [List.length_take,List.length_drop]
      omega
    intro j _ hj
    rw [List.getElem_take,List.getElem_drop]
    have h := r j hj
    unfold pad at h
    rwa [List.getD_eq_getElem u _ (by omega : i+j < u.length)] at h
  refine ⟨u.take i,(u.drop i).drop v.length,?_⟩
  calc
    _ = u.take i ++ ((u.drop i).take v.length ++ (u.drop i).drop v.length) := by
        rw [List.append_assoc,he]
    _ = u := by rw [List.take_append_drop,List.take_append_drop]

theorem infinite_word (p : Pattern) (exists_good : ∀ n, (good p n).Nonempty) :
    KAvoidable 4 p := by
  classical
  choose w hw using exists_good
  let f : ℕ → ℕ → Letter := fun n => pad (w n)
  obtain ⟨x,φ,hinc,lim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨x,?_⟩
  rintro ⟨g,ne,i,eq⟩
  let v := p.flatMap g
  have occ : Reads x i v := (reads_iff _ _ _).mpr eq
  have stable : ∀ᶠ n in atTop, ∀ j : Fin v.length, f (φ n) (i+j) = x (i+j) := by
    rw [Filter.eventually_all]
    intro j
    have h := tendsto_pi_nhds.mp lim (i+j)
    exact h.eventually ((isOpen_discrete ({x (i+j)} : Set Letter)).mem_nhds (Set.mem_singleton _))
  obtain ⟨n,hn,hn'⟩ := (stable.and (eventually_ge_atTop (i+v.length))).exists
  obtain ⟨len,ok⟩ := mem_good.mp (hw (φ n))
  have fits : i+v.length ≤ (w (φ n)).length := by
    rw [len]
    exact hn'.trans (hinc.id_le n)
  apply ok g ne
  apply extract_factor fits
  intro j hj
  exact (hn ⟨j,hj⟩).trans (occ j hj)

/-- Every nonempty doubled pattern is avoidable on four letters. -/
theorem doubled (p : Pattern) (hp : p ≠ []) (rep : Repeated p) :
    KAvoidable 4 p := by
  rcases le_or_gt 3 p.toFinset.card with wide|few
  · exact infinite_word p (available p hp rep wide)
  · exact small_pattern p hp rep (by omega)

end FourLetter

theorem OMA.solution : OMA.R_arxiv_2005_05505_R1.H2 := by
  exact FourLetter.from_cases FourLetter.doubled FourLetter.avoid_palindrome
