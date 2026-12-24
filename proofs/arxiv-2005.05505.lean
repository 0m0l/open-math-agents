import OMAStatements.S_arxiv_2005_05505
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-!
# Avoidable palindromes with isolated centers

Square factors are handled by a square-free word. A remaining palindrome
has odd length. The published doubled-pattern and parity criteria then
leave square-free palindromes with an isolated center whose variables
each occur at positions of just one parity.
-/

namespace OMA.R_arxiv_2005_05505_R1

open OMA.S_arxiv_2005_05505

private def HasSquare (p : List ℕ) : Prop :=
  ∃ a b c : List ℕ, b ≠ [] ∧ p = a ++ b ++ b ++ c

private def Doubled (p : List ℕ) : Prop :=
  ∀ x ∈ p, 2 ≤ p.count x

private def ParitySeparated (p : List ℕ) : Prop :=
  ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
    p[i] = p[j] → i % 2 = j % 2

private def IsolatedCenter (p : List ℕ) : Prop :=
  ∃ (a : List ℕ) (x : ℕ), p = a ++ [x] ++ a.reverse ∧ x ∉ a

private theorem palindrome_shape {p : List ℕ} (h : p.Palindrome) :
    (∃ a : List ℕ, p = a ++ a.reverse) ∨
      ∃ (a : List ℕ) (x : ℕ), p = a ++ [x] ++ a.reverse := by
  induction h with
  | nil => exact Or.inl ⟨[], rfl⟩
  | singleton x => exact Or.inr ⟨[], x, rfl⟩
  | cons_concat x _ ih =>
    rcases ih with ⟨a, ha⟩ | ⟨a, y, ha⟩
    · exact Or.inl ⟨x :: a, by simp [ha, List.append_assoc]⟩
    · exact Or.inr ⟨x :: a, y, by simp [ha, List.append_assoc]⟩

private theorem empty_unavoidable : ¬ Avoidable [] := by
  rintro ⟨k, w, hw⟩
  apply hw
  exact ⟨fun _ ↦ [], by simp, 0, by simp⟩

private theorem even_has_square (a : List ℕ) (ha : a ≠ []) : HasSquare (a ++ a.reverse) := by
  cases a using List.reverseRecOn with
  | nil => exact (ha rfl).elim
  | append_singleton b x =>
    exact ⟨b, [x], b.reverse, by simp, by simp [List.append_assoc]⟩

private theorem repeated_center_doubled (a : List ℕ) (x : ℕ) (hx : x ∈ a) :
    Doubled (a ++ [x] ++ a.reverse) := by
  intro y hy
  have ha : y ∈ a := by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact hy
      · rcases List.mem_singleton.mp hy with rfl
        exact hx
    · exact List.mem_reverse.mp hy
  have hc := List.count_pos_iff.mpr ha
  simp only [List.count_append, List.count_reverse]
  omega

/-- A pattern that contains a nonempty square factor is four-avoidable. -/
def H1 : Prop :=
  ∀ p : List ℕ, HasSquare p → KAvoidable 4 p

/-- The published doubled-pattern and mixed-parity avoidance results. -/
def H2 : Prop :=
  ∀ p : List ℕ, p ≠ [] →
    (Doubled p ∨ (p.reverse = p ∧ ¬ ParitySeparated p)) → KAvoidable 4 p

/-- The remaining patterns have an isolated center and no mixed-parity variable or square. -/
def H3 : Prop :=
  ∀ p : List ℕ, IsolatedCenter p → ParitySeparated p →
    ¬ HasSquare p → Avoidable p → KAvoidable 4 p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2005_05505.main := by
  intro square known residual p hpal hav
  have hne : p ≠ [] := fun he ↦ empty_unavoidable (he ▸ hav)
  by_cases hs : HasSquare p
  · exact square p hs
  by_cases hp : ParitySeparated p
  · rcases palindrome_shape (List.Palindrome.of_reverse_eq hpal) with ⟨a, rfl⟩ | ⟨a, x, rfl⟩
    · have ha : a ≠ [] := fun he ↦ hne (by simp [he])
      exact (hs (even_has_square a ha)).elim
    · by_cases hx : x ∈ a
      · exact known _ hne (Or.inl (repeated_center_doubled a x hx))
      · exact residual _ ⟨a, x, rfl, hx⟩ hp hs hav
  · exact known p hne (Or.inr ⟨hpal, hp⟩)

end OMA.R_arxiv_2005_05505_R1


-- Adapted from merged proof arxiv-2005.05505.R1.H1 (blob ba219e41f9ccd4c197fbfc560438f5b6f5aa2d1e).
namespace OMACompose1309Child0

namespace OMA.P_arxiv_2005_05505_R1_H1

open OMA.S_arxiv_2005_05505

private def tm (n : ℕ) : Bool :=
  if n = 0 then false
  else if n % 2 = 1 then !(tm (n / 2))
  else tm (n / 2)
termination_by n
decreasing_by all_goals omega

private lemma tm_even (k : ℕ) : tm (2 * k) = tm k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · rw [tm]
    have h1 : 2 * k ≠ 0 := by omega
    have h3 : 2 * k / 2 = k := by omega
    simp [h1, h3]

private lemma tm_odd (k : ℕ) : tm (2 * k + 1) = !(tm k) := by
  rw [tm]
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [h2, h3]

private lemma tm_even_ne (k : ℕ) : tm (2 * k) ≠ tm (2 * k + 1) := by
  rw [tm_even, tm_odd]
  cases tm k <;> decide

private lemma tm_four (k : ℕ) : tm (4 * k + 1) = tm (4 * k + 2) := by
  have h1 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
  have h2 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  rw [h1, h2, tm_odd, tm_even, tm_even, tm_odd]

private lemma tm_no_overlap :
    ∀ L, 1 ≤ L → ∀ i, ¬ (∀ m ≤ L, tm (i + m) = tm (i + L + m)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL i h
    by_cases hL1 : L = 1
    · subst hL1
      have h0 : tm i = tm (i + 1) := by simpa using h 0 (by omega)
      have h1 : tm (i + 1) = tm (i + 2) := by simpa [Nat.add_assoc] using h 1 (by omega)
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have he : k + k = 2 * k := by omega
        rw [he] at h0
        exact tm_even_ne k h0
      · have he1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        have he2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [he1, he2] at h1
        exact tm_even_ne (k + 1) h1
    · by_cases hLeven : L % 2 = 0
      · obtain ⟨L', rfl⟩ : ∃ L', L = 2 * L' := ⟨L / 2, by omega⟩
        have hL'lt : L' < 2 * L' := by omega
        have hL'pos : 1 ≤ L' := by omega
        rcases Nat.even_or_odd i with ⟨i', hi'⟩ | ⟨i', hi'⟩
        · have hi : i = 2 * i' := by omega
          subst hi
          apply ih L' hL'lt hL'pos i'
          intro m' hm'
          have hm := h (2 * m') (by omega)
          have e1 : 2 * i' + 2 * m' = 2 * (i' + m') := by omega
          have e2 : 2 * i' + 2 * L' + 2 * m' = 2 * (i' + L' + m') := by omega
          rw [e1, e2, tm_even, tm_even] at hm
          exact hm
        · subst hi'
          apply ih L' hL'lt hL'pos i'
          intro m' hm'
          by_cases hm0 : m' = 0
          · subst hm0
            have h0 := h 0 (by omega)
            have e1 : 2 * i' + 1 + 0 = 2 * i' + 1 := by omega
            have e2 : 2 * i' + 1 + 2 * L' + 0 = 2 * (i' + L') + 1 := by omega
            rw [e1, e2, tm_odd, tm_odd] at h0
            simpa using h0
          · have hm := h (2 * m' - 1) (by omega)
            have e1 : 2 * i' + 1 + (2 * m' - 1) = 2 * (i' + m') := by omega
            have e2 : 2 * i' + 1 + 2 * L' + (2 * m' - 1) = 2 * (i' + L' + m') := by omega
            rw [e1, e2, tm_even, tm_even] at hm
            exact hm
      · have hL3 : 3 ≤ L := by omega
        have halt_low : ∀ t < L, tm (i + t) ≠ tm (i + t + 1) := by
          intro t ht
          have h1 := h t (by omega)
          have h2 := h (t + 1) (by omega)
          have h2' : tm (i + t + 1) = tm (i + L + t + 1) := by
            simpa [Nat.add_assoc] using h2
          by_cases he : (i + t) % 2 = 0
          · have e1 : i + t = 2 * ((i + t) / 2) := by omega
            rw [e1]
            exact tm_even_ne ((i + t) / 2)
          · have e1 : i + L + t = 2 * ((i + L + t) / 2) := by omega
            rw [h1, h2', e1]
            exact tm_even_ne ((i + L + t) / 2)
        have halt : ∀ t < 2 * L, tm (i + t) ≠ tm (i + t + 1) := by
          intro t ht
          by_cases htl : t < L
          · exact halt_low t htl
          · have hs : t - L < L := by omega
            have h1 := h (t - L) (by omega)
            have h2 := h (t - L + 1) (by omega)
            have e1 : i + L + (t - L) = i + t := by omega
            have e2 : i + L + (t - L + 1) = i + t + 1 := by omega
            have e3 : i + (t - L + 1) = i + (t - L) + 1 := by omega
            rw [e1] at h1
            rw [e2, e3] at h2
            rw [← h1, ← h2]
            exact halt_low (t - L) hs
        let k := (i + 2) / 4
        let t := 4 * k + 1 - i
        have ht : t < 2 * L := by omega
        have e1 : i + t = 4 * k + 1 := by omega
        have hne := halt t ht
        rw [e1] at hne
        exact hne (tm_four k)

private def val (n : ℕ) : ℕ :=
  (tm (n + 1)).toNat + 1 - (tm n).toNat

private lemma val_diff_int (n : ℕ) :
    (val n : ℤ) - 1 = ((tm (n + 1)).toNat : ℤ) - ((tm n).toNat : ℤ) := by
  unfold val
  cases tm n <;> cases tm (n + 1) <;> decide

private def w (n : ℕ) : Fin 4 :=
  ⟨val n, by unfold val; cases tm n <;> cases tm (n + 1) <;> decide⟩

private lemma telescope {L i : ℕ} (h : ∀ j < L, val (i + j) = val (i + L + j)) :
    ∀ m ≤ L, ((tm (i + m)).toNat : ℤ) - ((tm i).toNat : ℤ) =
      ((tm (i + L + m)).toNat : ℤ) - ((tm (i + L)).toNat : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ihm =>
    intro hm
    have ih := ihm (by omega)
    have hv := h m (by omega)
    have hvi : (val (i + m) : ℤ) - 1 = (val (i + L + m) : ℤ) - 1 := by omega
    rw [val_diff_int, val_diff_int] at hvi
    have e1 : i + (m + 1) = i + m + 1 := by omega
    have e2 : i + L + (m + 1) = i + L + m + 1 := by omega
    rw [e1, e2]
    omega

private lemma w_squarefree (L : ℕ) (hL : 1 ≤ L) (i : ℕ) :
    ¬ (∀ j < L, w (i + j) = w (i + L + j)) := by
  intro hw
  have hv : ∀ j < L, val (i + j) = val (i + L + j) := by
    intro j hj
    exact congrArg Fin.val (hw j hj)
  have ht := telescope hv
  have htop := ht L le_rfl
  have hbase : ((tm (i + L)).toNat : ℤ) = ((tm i).toNat : ℤ) := by
    cases h1 : tm i <;> cases h2 : tm (i + L) <;> cases h3 : tm (i + L + L) <;>
      simp_all
  apply tm_no_overlap L hL i
  intro m hm
  have htm := ht m hm
  rw [hbase] at htm
  have heq : ((tm (i + m)).toNat : ℤ) = ((tm (i + L + m)).toNat : ℤ) := by omega
  cases h1 : tm (i + m) <;> cases h2 : tm (i + L + m) <;> simp_all

end OMA.P_arxiv_2005_05505_R1_H1

theorem result : OMA.R_arxiv_2005_05505_R1.H1 := by
  open OMA.S_arxiv_2005_05505 OMA.P_arxiv_2005_05505_R1_H1 in
  rintro p ⟨a, b, c, hb, rfl⟩
  refine ⟨w, ?_⟩
  rintro ⟨h, hne, i, hocc⟩
  set A := a.flatMap h
  set u := b.flatMap h
  set C := c.flatMap h
  have hflat : (a ++ b ++ b ++ c).flatMap h = A ++ u ++ u ++ C := by
    simp [A, u, C, List.flatMap_append]
  have hu_pos : 1 ≤ u.length := by
    rcases List.exists_mem_of_ne_nil b hb with ⟨x, hx⟩
    have hx_mem : x ∈ a ++ b ++ b ++ c := by simp [hx]
    have hxn : h x ≠ [] := hne x hx_mem
    have hu_ne : u ≠ [] := by
      intro hu0
      have hsub : ∀ y ∈ h x, y ∈ u := fun y hy => List.mem_flatMap.mpr ⟨x, hx, hy⟩
      rcases List.exists_mem_of_ne_nil (h x) hxn with ⟨y, hy⟩
      have := hsub y hy
      simp [hu0] at this
    exact List.length_pos_iff.mpr hu_ne
  apply w_squarefree u.length hu_pos (i + A.length)
  intro j hj
  have hidx1 : A.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by
    rw [hflat]; simp; omega
  have hidx2 : A.length + u.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by
    rw [hflat]; simp; omega
  have get1 := congrArg (fun l => l[A.length + j]?) hocc
  have get2 := congrArg (fun l => l[A.length + u.length + j]?) hocc
  rw [List.getElem?_eq_getElem (by simpa using hidx1),
      List.getElem?_eq_getElem hidx1] at get1
  rw [List.getElem?_eq_getElem (by simpa using hidx2),
      List.getElem?_eq_getElem hidx2] at get2
  simp only [List.getElem_ofFn, Option.some.injEq] at get1 get2
  have rhs1 : ((a ++ b ++ b ++ c).flatMap h)[A.length + j]'hidx1 = u[j]'hj := by
    simp only [hflat]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
    congr 1
    omega
  have rhs2 : ((a ++ b ++ b ++ c).flatMap h)[A.length + u.length + j]'hidx2 = u[j]'hj := by
    simp only [hflat]
    rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
    congr 1
    simp
  rw [rhs1] at get1
  rw [rhs2] at get2
  have e1 : i + A.length + j = i + (A.length + j) := by omega
  have e2 : i + A.length + u.length + j = i + (A.length + u.length + j) := by omega
  rw [e1, e2, get1, get2]

end OMACompose1309Child0

-- Adapted from merged proof arxiv-2005.05505.R1.H2 (blob df08dc7e55534b89ae9e40e20a14d0f84e21200e).
namespace OMACompose1309Child1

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

theorem result : OMA.R_arxiv_2005_05505_R1.H2 := by
  exact FourLetter.from_cases FourLetter.doubled FourLetter.avoid_palindrome

end OMACompose1309Child1

-- Adapted from merged proof arxiv-2005.05505.R1.H3 (blob d90b34bb8c752a513435bcfaff8ec9c2188af908).
namespace OMACompose1309Child2

/-
# Four-letter avoidance for separated palindrome patterns

Credit: @William7743 with OpenAI Codex.
This proves H3 of @artnoage's reduction of arXiv:2005.05505.
Problem formulation by Sudharsan Rajendiran. See Ochem and Rosenfeld,
Avoidability of Palindrome Patterns, https://doi.org/10.37236/9593.
Prior work on the parent problem includes a proof submitted by @asieke
in https://github.com/lefttosolve2/open-math-agents/pull/267836 on
12 December 2026. We give a different argument for this reduction step
using a projection onto every fourth parent position and two descents.

The marker and erasure approach was inspired by I. A. Mikhajlova,
On the Avoidability Index of Palindromes, https://doi.org/10.4213/mzm9313.

The fixed point of 02/13/12/03 avoids every avoidable palindrome whose
equal variables have equal index parity. We show that each occurrence of
a separated palindrome instead yields a non-erasing realization inside a
finite Zimin pattern. This uses no assumption on squares or on the centre.

The outer induction descends on the total length of an occurrence, allowing
the pattern to change. Odd images are treated by sliding cuts. The first
exceptional shift is projected onto a coarser grid, allowing some variables
to vanish. At zero-length outward blocks an inner induction halves the
projection while it stays aligned. At the second shift two explicit
colourings allow successive erasures. The remaining words either all
have odd lengths after a final adjustment, or form a strictly smaller
separated occurrence. Each erasure is lifted through a Zimin level.

Main declarations are BinaryMarkers.descend_four and
BinaryMarkers.four_separated. The final theorem specializes the latter.
-/

/- Segments of infinite words and the Zimin operation. -/
namespace TernaryMarkers

open OMA.S_arxiv_2005_05505
abbrev Pattern := List ℕ

def Nonerasing {α : Type} (p : Pattern) (f : ℕ → List α) : Prop := ∀ x ∈ p, f x ≠ []

def Reads {α : Type} (w : ℕ → α) (i : ℕ) (u : List α) : Prop :=
  ∀ j : ℕ, ∀ hj : j < u.length, w (i+j) = u[j]

theorem reads_iff {α : Type} (w : ℕ → α) (i : ℕ) (u : List α) :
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

theorem Reads.left {α : Type} {w : ℕ → α} {i : ℕ} {a b : List α}
    (h : Reads w i (a++b)) : Reads w i a := by
  intro j hj
  exact (h j (by simp;omega)).trans (List.getElem_append_left hj)

theorem Reads.right {α : Type} {w : ℕ → α} {i : ℕ} {a b : List α}
    (h : Reads w i (a++b)) : Reads w (i+a.length) b := by
  intro j hj
  have he := h (a.length+j) (by simp [hj])
  rw [List.getElem_append_right (by omega)] at he
  simpa [Nat.add_assoc] using he

theorem Reads.append {α : Type} {w : ℕ → α} {i : ℕ} {a b : List α}
    (h : Reads w i a) (g : Reads w (i+a.length) b) : Reads w i (a++b) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hlt : j < a.length
  · exact (h j hlt).trans (List.getElem_append_left hlt).symm
  · rw [List.getElem_append_right (by omega)]
    have t := g (j-a.length) (by omega)
    rwa [show i+a.length+(j-a.length)=i+j by omega] at t

theorem Reads.of_infix {α : Type} {w : ℕ → α} {i : ℕ} {a b : List α}
    (h : Reads w i b) (sub : List.IsInfix a b) : ∃ j, Reads w j a := by
  obtain ⟨x,y,rfl⟩ := sub
  exact ⟨_,h.left.right⟩

theorem Reads.window {α : Type} (w : ℕ → α) (i m : ℕ) :
    Reads w i (List.ofFn (fun t : Fin m => w (i+t))) := by
  intro j hj
  rw [List.getElem_ofFn]

theorem map_equal {α : Type} (p : Pattern) (f g : ℕ → List α) (eq : ∀ x ∈ p, f x = g x) :
    p.flatMap f = p.flatMap g := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.flatMap_cons,List.flatMap_cons, eq a (by simp),
      ih (fun x hx => eq _ (List.mem_cons_of_mem _ hx))]

def zimin : ℕ → Pattern
  | 0 => []
  | n+1 => zimin n ++ [n] ++ zimin n

theorem zimin_mem (n x : ℕ) (hx : x ∈ zimin n) : x < n := by
  induction n with
  | zero => simp [zimin] at hx
  | succ n ih =>
    simp only [zimin,List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|rfl)|h
    · exact Nat.lt_succ_of_lt (ih h)
    · omega
    · exact Nat.lt_succ_of_lt (ih h)

def spread (p : Pattern) : Pattern := p.flatMap fun x => [x+1,0]

theorem spread_append (u v : Pattern) : spread (u++v) = spread u ++ spread v :=
  List.flatMap_append

theorem zimin_step (n : ℕ) : zimin (n+1) = 0 :: spread (zimin n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [zimin]
    conv_rhs => rw [zimin,spread_append,spread_append]
    rw [ih]
    simp [spread,List.append_assoc]

def Inside (p : Pattern) : Prop :=
  ∃ (n : ℕ) (f : ℕ → Pattern), Nonerasing p f ∧ List.IsInfix (p.flatMap f) (zimin n)

end TernaryMarkers

/- A direct pigeonhole proof of the direction of Zimin's theorem we use. -/
namespace TernaryMarkers
open OMA.S_arxiv_2005_05505

/-- A sufficiently long prefix in any sequence over k letters contains
an image of the nth Zimin pattern. The bound is independent of the sequence. -/
theorem universal (k n : ℕ) :
    ∃ L : ℕ, ∀ w : ℕ → Fin k, ∀ i : ℕ,
      ∃ (g : ℕ → List (Fin k)) (x : ℕ), Nonerasing (zimin n) g ∧
        Reads w (i+x) ((zimin n).flatMap g) ∧ x+((zimin n).flatMap g).length ≤ L := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro w i
    exact ⟨fun _ => [],0,by simp [Nonerasing,zimin],by simp [Reads,zimin],by simp [zimin]⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    let K := Fintype.card (Fin L → Fin k)
    refine ⟨K*(L+1)+L,?_⟩
    intro w i
    let F : Fin (K+1) → Fin L → Fin k := fun j a => w (i+j.val*(L+1)+a.val)
    have dup : ∃ a b : Fin (K+1), a < b ∧ F a = F b := by
      obtain ⟨a,b,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F
        (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
      rcases lt_or_gt_of_ne ne with t|t
      · exact ⟨a,b,t,he⟩
      · exact ⟨b,a,t,he.symm⟩
    obtain ⟨a,b,ab,eq⟩ := dup
    let A := a.val*(L+1)
    let B := b.val*(L+1)
    have sep : A+L < B := by
      have r := Nat.mul_le_mul_right (L+1) (show a.val+1 ≤ b.val from ab)
      unfold A B
      rw [Nat.succ_mul] at r
      omega
    have bounded : B ≤ K*(L+1) := Nat.mul_le_mul_right (L+1) (by omega)
    obtain ⟨f,x,ne,first,inside⟩ := hL w (i+A)
    let v := (zimin n).flatMap f
    change Reads w (i+A+x) v at first
    change x+v.length ≤ L at inside
    have second : Reads w (i+B+x) v := by
      intro j hj
      have e := congrFun eq (⟨x+j,by omega⟩ : Fin L)
      change w (i+A+(x+j)) = w (i+B+(x+j)) at e
      rw [← Nat.add_assoc,← Nat.add_assoc] at e
      rw [← e]
      exact first j hj
    let gap := B-A-v.length
    let mid := List.ofFn (fun j : Fin gap => w (i+A+x+v.length+j))
    have len : mid.length = gap := List.length_ofFn
    let h (y : ℕ) := if y=n then mid else f y
    have keep (y : ℕ) (hy : y ∈ zimin n) : h y = f y :=
      if_neg (zimin_mem n _ hy).ne
    have words : (zimin (n+1)).flatMap h = v ++ mid ++ v := by
      rw [zimin,List.flatMap_append,List.flatMap_append,map_equal (zimin n) h f keep]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      simp [h,v]
    refine ⟨h,A+x,?_,?_,?_⟩
    · intro y hy
      rw [zimin] at hy
      simp only [List.mem_append,List.mem_singleton] at hy
      rcases hy with (m|rfl)|m
      · exact (keep _ m).symm ▸ ne _ m
      · have ml : 0 < mid.length := by rw [len];unfold gap;omega
        simpa [h] using List.length_pos_iff.mp ml
      · exact (keep _ m).symm ▸ ne _ m
    · rw [words,← Nat.add_assoc]
      apply Reads.append (first.append (Reads.window w _ gap))
      rwa [List.length_append,len,show i+A+x+(v.length+gap)=i+B+x by unfold gap;omega]
    · rw [words,List.length_append,List.length_append,len]
      unfold gap
      omega

theorem Inside.unavoidable {p : Pattern} (inside : Inside p) : ¬ Avoidable p := by
  obtain ⟨n,f,ne,sub⟩ := inside
  rintro ⟨k,w,avoid⟩
  obtain ⟨L,hL⟩ := universal k n
  obtain ⟨g,j,hg,r,_⟩ := hL w 0
  obtain ⟨i,occ⟩ := r.of_infix (sub.flatMap g)
  rw [List.flatMap_assoc] at occ
  apply avoid
  refine ⟨fun x => (f x).flatMap g,?_,i,(reads_iff _ _ _).mp occ⟩
  intro x hx h
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (ne x hx)
  exact hg y (sub.subset (List.mem_flatMap.mpr ⟨x,hx,hy⟩))
    (List.flatMap_eq_nil_iff.mp h y hy)

end TernaryMarkers

/- Lifting a consistent erasing substitution through one Zimin level. -/
namespace TernaryMarkers

def leftSpread (p : Pattern) : Pattern := p.flatMap fun x => [0,x+1]

theorem shift_zero (p : Pattern) : 0 :: spread p = leftSpread p ++ [0] := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [spread,leftSpread,List.flatMap_cons,List.cons_append,List.nil_append] at *
    rw [ih]

theorem interleave_infix {u v : Pattern} (h : List.IsInfix u v) :
    List.IsInfix (0 :: spread u) (0 :: spread v) := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨leftSpread x, spread y, ?_⟩
  rw [spread_append,spread_append]
  conv_rhs =>
    change (0 :: spread x) ++ spread u ++ spread y
    rw [shift_zero]
  simp [List.append_assoc]

def mark (b : Bool) : Pattern := if b then [0] else []

/-- A deleted variable is assigned the delimiter itself. A surviving variable
produces at least two symbols before possibly handing its last zero to the
next block. -/
theorem choose_piece (u : Pattern) (b c : Bool)
    (erase : u=[] → b=true ∧ c=false) :
    ∃ v : Pattern, v ≠ [] ∧ v ++ mark c = mark b ++ spread u := by
  by_cases h : u=[]
  · obtain ⟨rfl,rfl⟩ := erase h
    subst u
    exact ⟨[0],by decide,rfl⟩
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  have e : spread (x::xs) = (x+1) :: (leftSpread xs ++ [0]) := by
    change (x+1) :: 0 :: spread xs = _
    rw [shift_zero]
  cases c with
  | false =>
    exact ⟨mark b ++ spread (x::xs),by rw [e];simp,by simp [mark]⟩
  | true =>
    refine ⟨mark b ++ ((x+1) :: leftSpread xs),by simp,?_⟩
    rw [e, List.append_assoc]
    rfl

theorem telescope (X Y : ℕ → Bool) (h f : ℕ → Pattern) (a : ℕ) (l : Pattern)
    (edges : List.IsChain (fun x y => Y x = X y) (a::l))
    (step : ∀ x ∈ a::l, h x ++ mark (Y x) = mark (X x) ++ spread (f x)) :
    ∃ c : Bool, (a::l).flatMap h ++ mark c =
      mark (X a) ++ spread ((a::l).flatMap f) := by
  induction l generalizing a with
  | nil =>
    exact ⟨Y a,by simpa using step a (by simp)⟩
  | cons b l ih =>
    obtain ⟨head,tail⟩ := List.isChain_cons_cons.mp edges
    obtain ⟨c,hc⟩ := ih b tail (fun x hx => step x (List.mem_cons_of_mem _ hx))
    refine ⟨c,?_⟩
    change (h a ++ (b::l).flatMap h) ++ mark c = mark (X a) ++ spread (f a ++ (b::l).flatMap f)
    rw [List.append_assoc,hc,← head,
      ← List.append_assoc,step a (by simp),List.append_assoc,spread_append]

theorem filter_substitution (p : Pattern) (keep : ℕ → Bool) (g : ℕ → Pattern) :
    (p.filter keep).flatMap g = p.flatMap (fun x => if keep x then g x else []) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases eq : keep a <;> simp [eq,ih]

/-- Sufficient local data for lifting a Zimin embedding. The two boundary
flags agree across every cut. A variable erased by the filter must have
true on the left and false on the right. -/
theorem lift_inside (p : Pattern) (keep X Y : ℕ → Bool)
    (edges : List.IsChain (fun x y => Y x = X y) p)
    (erase : ∀ x ∈ p, keep x = false → X x = true ∧ Y x = false)
    (small : Inside (p.filter keep)) : Inside p := by
  classical
  obtain ⟨n,g,ng,sub⟩ := small
  let f (x : ℕ) := if keep x then g x else []
  have ep : List.IsInfix (p.flatMap f) (zimin n) := by
    rw [filter_substitution] at sub
    exact sub
  have z : List.IsInfix (0 :: spread (p.flatMap f)) (zimin (n+1)) := by
    rw [zimin_step]
    exact interleave_infix ep
  have all (x : ℕ) : ∃ v : Pattern, x ∈ p →
      v ≠ [] ∧ v ++ mark (Y x) = mark (X x) ++ spread (f x) := by
    by_cases mem : x ∈ p
    · obtain ⟨v,hv⟩ := choose_piece (f x) (X x) (Y x) (by
        intro hx
        cases e : keep x with
        | false => exact erase x mem e
        | true =>
          have hn := ng x (List.mem_filter.mpr ⟨mem,e⟩)
          exact (hn (by simpa [f,e] using hx)).elim)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨[],fun h => (mem h).elim⟩
  choose h hh using all
  refine ⟨n+1,h,fun x hx => (hh x hx).1,?_⟩
  apply List.IsInfix.trans _ z
  cases p with
  | nil => exact ⟨[],[0],rfl⟩
  | cons a l =>
    obtain ⟨b,hb⟩ := telescope X Y h f a l edges (fun x hx => (hh x hx).2)
    have incl : List.IsInfix ((a::l).flatMap h) (mark (X a) ++ spread ((a::l).flatMap f)) := by
      rw [← hb]
      exact List.infix_append_left
    cases e : X a with
    | false =>
      rw [e,show mark false = [] by rfl,List.nil_append] at incl
      exact List.infix_cons incl
    | true => rw [e] at incl; exact incl

end TernaryMarkers

/- A four-letter two-uniform substitution, 02/13/12/03. -/
namespace BinaryMarkers
open TernaryMarkers
abbrev Tile := Fin 4
abbrev Block := List Tile

def sig (i : ℕ) : ℕ :=
  if i=0 then 0 else if i%2=0 then (i/2 + sig (i/2)) % 2 else sig (i/2)
termination_by i
decreasing_by all_goals omega

def seq (i : ℕ) : Tile := ⟨2*(i%2)+sig i%2,by omega⟩

theorem tag_eq (i : ℕ) : (seq i).val/2 = i%2 := by
  simp only [seq]
  omega

theorem low (i : ℕ) : (seq (2*i)).val = (i+sig i)%2 := by
  by_cases e : i=0
  · subst i; simp [seq,sig]
  simp only [seq]
  conv_lhs =>
    rw [sig,if_neg (by omega),if_pos (by omega),show 2*i/2=i by omega]
  omega

theorem high (i : ℕ) : (seq (2*i+1)).val = 2 + sig i%2 := by
  simp only [seq]
  conv_lhs =>
    rw [sig,if_neg (by omega),if_neg (by omega),show (2*i+1)/2=i by omega]
  omega

def pair (a b : Tile) : Tile := ⟨2*((a.val+b.val)%2) + b.val%2,by omega⟩

theorem recover_pair (i : ℕ) : pair (seq (2*i)) (seq (2*i+1)) = seq i := by
  apply Fin.ext
  simp only [pair,low,high]
  change _ = 2*(i%2)+sig i%2
  omega

theorem recover_from (i : ℕ) (hi : i%2=0) :
    pair (seq i) (seq (i+1)) = seq (i/2) := by
  have e := recover_pair (i/2)
  rwa [show 2*(i/2)=i by omega] at e

theorem neighbour_right {i j : ℕ} (e : i%4=j%4) (p : i%2=0) (h : seq i = seq j) :
    seq (i+1) = seq (j+1) := by
  let a := i/2
  let b := j/2
  have pa : i=2*a := by unfold a;omega
  have pb : j=2*b := by unfold b;omega
  have x := congrArg Fin.val h
  rw [pa,pb,low,low] at x
  apply Fin.ext
  rw [pa,pb,high,high]
  omega

theorem neighbour_left {i j : ℕ} (e : i%4=j%4) (p : i%2=1) (h : seq i = seq j) :
    seq (i-1) = seq (j-1) := by
  let a := i/2
  let b := j/2
  have pa : i=2*a+1 := by unfold a;omega
  have pb : j=2*b+1 := by unfold b;omega
  have x := congrArg Fin.val h
  rw [pa,pb,high,high] at x
  apply Fin.ext
  rw [show i-1=2*a by omega,show j-1=2*b by omega,low,low]
  omega

theorem parity_of_equal {i j : ℕ} (he : seq i=seq j) : i%2=j%2 := by
  rw [← tag_eq,← tag_eq j,he]

theorem locate_pair {i j : ℕ} (p : i%2=0) (e : seq i=seq j) (r : seq (i+1)=seq (j+1)) :
    i%4=j%4 := by
  have pj := parity_of_equal e
  have a := recover_from i p
  rw [e,r,recover_from j (by omega)] at a
  have := parity_of_equal a
  omega

theorem same_start {u : Block} {i j : ℕ} (len : 3 ≤ u.length)
    (a : Reads seq i u) (b : Reads seq j u) : i%4=j%4 := by
  have h (t : ℕ) (lt : t < u.length) : seq (i+t)=seq (j+t) := (a t lt).trans (b t lt).symm
  by_cases p : i%2=0
  · exact locate_pair p (h 0 (by omega)) (h 1 (by omega))
  have e := locate_pair (i:=i+1) (j:=j+1) (by omega) (h 1 (by omega)) (h 2 (by omega))
  omega

theorem last_same {u : Block} {i j : ℕ} (len : 0 < u.length)
    (a : Reads seq i u) (b : Reads seq j u) :
    seq (i+u.length-1)=seq (j+u.length-1) := by
  rw [Nat.add_sub_assoc len,Nat.add_sub_assoc len]
  exact (a _ (by omega)).trans (b _ (by omega)).symm

end BinaryMarkers

/- Aligning odd blocks with their mirror images. -/
namespace BinaryMarkers
open TernaryMarkers

def side (C i : ℕ) : Tile := if C%4=1 then seq i else seq (i-1)
def gate (C i j : ℕ) : Tile := if i%2=1 then side C i else side C j
def bit (u : Block) : ℕ := (u.headD 0).val/2
def slot (C i : ℕ) : ℕ := if C%4=1 then (i+1)/2 else i/2

theorem read_bit {i : ℕ} {u : Block} (h : Reads seq i u) (hp : 0 < u.length) :
    bit u = i%2 := by
  have e : seq i = u.headD 0 := by
    cases u with
    | nil => simp at hp
    | cons => exact h 0 (by simp)
  rw [bit,← e,tag_eq]

theorem locator {u : Block} {C i j : ℕ} (a : Reads seq i u) (b : Reads seq j u)
    (ho : u.length%2 = 1) (e : C=i+j+u.length) :
    i%2=j%2 ∧ C%2=1 ∧
    ((C%4=1 ∧ i%2=0 ∨ C%4=3 ∧ i%2=1) → i%4=j%4 ∧ u.length%4=1) ∧
    ((C%4=1 ∧ i%2=1 ∨ C%4=3 ∧ i%2=0) → u.length=1 ∨ u.length%4=3) := by
  have same := (read_bit a (by omega)).symm.trans (read_bit b (by omega))
  have alt : u.length=1 ∨ i%4=j%4 := by
    by_cases one : u.length=1
    · exact Or.inl one
    · exact Or.inr (same_start (by omega) a b)
  omega

theorem mirror_gate {u : Block} {C i j : ℕ}
    (a : Reads seq i u) (b : Reads seq j u)
    (ho : u.length%2 = 1) (e : C=i+j+u.length) :
    gate C i (j+u.length) = gate C (i+u.length) j := by
  obtain ⟨same,odd,loc,_⟩ := locator a b ho e
  have len : 0 < u.length := by omega
  have fst : seq i = seq j := (a 0 len).trans (b 0 len).symm
  have lst := last_same len a b
  unfold gate side
  by_cases hi : i%2=1
  · rw [if_pos hi,if_neg (by omega : (i+u.length)%2≠1)]
    by_cases h : C%4=1
    · simpa only [if_pos h] using fst
    · rw [if_neg h,if_neg h]
      exact neighbour_left (loc (by omega)).1 hi fst
  · rw [if_neg hi,if_pos (by omega : (i+u.length)%2=1)]
    by_cases h : C%4=1
    · rw [if_pos h,if_pos h]
      have t := (loc (by omega)).1
      have he := neighbour_right (by omega) (by omega) lst
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i+u.length),
        Nat.sub_add_cancel (by omega : 1 ≤ j+u.length),eq_comm] at he
    · rw [if_neg h,if_neg h]
      exact lst.symm

def patch (C : ℕ) (c : Tile) (u : Block) : Block :=
  if C%4=1 then
    if bit u=0 then u ++ [c] else u.tail
  else
    if bit u=1 then c::u else u.dropLast

theorem read_patch {u : Block} {C i j : ℕ} {c : Tile} (a : Reads seq i u) (b : Reads seq j u)
    (ho : u.length%2 = 1) (e : C=i+j+u.length) (anchor : gate C i (j+u.length) = c) :
    Reads seq (2*slot C i) (patch C c u) := by
  have pos : 0 < u.length := by omega
  have next := (mirror_gate a b ho e).symm.trans anchor
  rw [patch,read_bit a pos]
  unfold slot
  by_cases dir : C%4=1
  · rw [if_pos dir,if_pos dir]
    by_cases ph : i%2=0
    · rw [if_pos ph,show 2*((i+1)/2)=i by omega]
      have last : seq (i+u.length) = c := by
        simpa only [gate,if_pos (by omega : (i+u.length)%2=1),side,if_pos dir] using next
      apply a.append
      intro t ht
      obtain rfl : t=0 := by simp at ht;omega
      exact last
    · rw [if_neg ph,show 2*((i+1)/2)=i+1 by omega]
      cases u with
      | nil => contradiction
      | cons x xs => exact (show Reads seq i ([x]++xs) from a).right
  · rw [if_neg dir,if_neg dir]
    by_cases ph : i%2=1
    · rw [if_pos ph,show 2*(i/2)=i-1 by omega]
      have first : seq (i-1) = c := by simpa only [gate,if_pos ph,side,if_neg dir] using anchor
      change Reads seq (i-1) ([c]++u)
      apply Reads.append
      · intro t ht
        obtain rfl : t=0 := by simp at ht;omega
        exact first
      · rwa [show i-1+[c].length=i by simp;omega]
    · rw [if_neg ph,show 2*(i/2)=i by omega]
      have ne : u ≠ [] := List.length_pos_iff.mp pos
      exact (show Reads seq i (u.dropLast ++ [u.getLast ne]) by
        rwa [List.dropLast_append_getLast]).left

end BinaryMarkers

/- A block-aligned read at the preceding scale. -/
namespace BinaryMarkers
open TernaryMarkers

def halve : Block → Block
  | [] => []
  | [_] => []
  | a::b::u => pair a b :: halve u

theorem half_len (u : Block) : (halve u).length = u.length / 2 := by
  induction u using halve.induct with
  | case1 => rfl
  | case2 => simp [halve]
  | case3 a b l ih => simp only [halve,List.length_cons,ih];omega

theorem read_down {i : ℕ} {u : Block} (r : Reads seq (2*i) u) :
    Reads seq i (halve u) := by
  induction u using halve.induct generalizing i with
  | case1 => simp [Reads,halve]
  | case2 => simp [Reads,halve]
  | case3 a b u ih =>
    have ha : seq (2*i) = a := r 0 (by simp)
    have hb : seq (2*i+1) = b := r 1 (by simp)
    have rest : Reads seq (2*(i+1)) u := by
      rw [show 2*(i+1)=2*i+2 by omega]
      exact (show Reads seq (2*i) ([a,b]++u) from r).right
    rw [halve]
    intro j hj
    cases j with
    | zero =>
      have x := recover_pair i
      rw [ha,hb] at x
      exact x.symm
    | succ j =>
      have e := ih rest j (by simpa using hj)
      rwa [show i+1+j=i+(j+1) by omega] at e

def donor (C : ℕ) (u : Block) : Bool :=
  if C%4=1 then decide (bit u=1) else decide (bit u=0)

def fold (C : ℕ) (c : Tile) (u : Block) := halve (patch C c u)

theorem patched_lengths {u : Block} {C i j : ℕ} (c : Tile) (a : Reads seq i u)
    (b : Reads seq j u) (ho : u.length%2 = 1) (e : C=i+j+u.length) :
    slot C i + (fold C c u).length = slot C (i+u.length) ∧
    ((fold C c u).length%2 = 1 ∨ (fold C c u = [] ∧ donor C u = true)) := by
  obtain ⟨_,hC,ha,hb⟩ := locator a b ho e
  have bit0 := read_bit a (by omega)
  have len : (fold C c u).length = (patch C c u).length / 2 := half_len _
  rw [← List.length_eq_zero_iff (l := fold C c u),len]
  unfold patch slot donor
  rw [bit0]
  split_ifs <;>
    simp only [List.length_dropLast,List.length_tail,List.length_append,List.length_cons,
      List.length_nil,decide_eq_true_eq] <;> omega

theorem reverse_len {α : Type} (p : Pattern) (f : ℕ → List α) :
    (p.reverse.flatMap f).length = (p.flatMap f).length := by
  induction p with
  | nil => simp
  | cons a l ih => simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,
     List.length_append,List.flatMap_nil,List.length_nil,ih];omega

theorem relay (C : ℕ) {f : ℕ → Block} (p : Pattern) {i : ℕ}
    (r : Reads seq i (p.flatMap f))
    (ho : ∀ x ∈ p, (f x).length%2=1) :
    List.IsChain (fun x y => (!donor C (f x)) = donor C (f y)) p := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b l =>
      rw [List.flatMap_cons] at r
      apply List.IsChain.cons_cons
      · have rest := r.right
        rw [List.flatMap_cons] at rest
        have oa := ho a (by simp)
        have ob := ho b (by simp)
        have ba := read_bit r.left (by omega)
        have bb := read_bit rest.left (by omega)
        have cases : (bit (f a) = 0 ∧ bit (f b) = 1) ∨
            (bit (f a) = 1 ∧ bit (f b) = 0) := by omega
        rcases cases with ⟨t,u⟩|⟨t,u⟩ <;> unfold donor <;> rw [t,u] <;> split <;> decide
      · exact ih r.right (fun x hx => ho x (List.mem_cons_of_mem _ hx))

theorem slide {f : ℕ → Block} (p : Pattern) {C i j : ℕ} {c : Tile}
    (a : Reads seq i (p.flatMap f)) (b : Reads seq j (p.reverse.flatMap f))
    (ho : ∀ x ∈ p, (f x).length%2=1)
    (e : C=i+j+(p.flatMap f).length)
    (init : gate C i (j+(p.flatMap f).length)=c) :
    let g := fun x => fold C c (f x)
    Reads seq (slot C i) (p.flatMap g) ∧
    slot C i+(p.flatMap g).length = slot C (i+(p.flatMap f).length) ∧
    (∀ x ∈ p, (g x).length%2=1 ∨ (g x=[] ∧ donor C (f x))) := by
  intro g
  induction p generalizing i j with
  | nil => simp [Reads]
  | cons x p ih =>
    rw [List.flatMap_cons] at a
    rw [List.reverse_cons,List.flatMap_append] at b
    have r₁ := a.left
    have r₂ : Reads seq (j+(p.flatMap f).length) (f x) := by
      have r := b.right
      rwa [reverse_len,List.flatMap_cons,List.flatMap_nil,List.append_nil] at r
    have h := ho x (by simp)
    rw [List.flatMap_cons,List.length_append] at e init
    have ec : C = i+(j+(p.flatMap f).length)+(f x).length := by omega
    rw [show j+((f x).length+(p.flatMap f).length)=
      j+(p.flatMap f).length+(f x).length by omega] at init
    have next := (mirror_gate r₁ r₂ h ec).symm.trans init
    have head : Reads seq (slot C i) (g x) := read_down (read_patch r₁ r₂ h ec init)
    obtain ⟨len,hl⟩ := patched_lengths c r₁ r₂ h ec
    obtain ⟨r,l,t⟩ := ih a.right b.left (fun y hy => ho y (List.mem_cons_of_mem _ hy))
      (by omega) next
    change slot C i+(g x).length = slot C (i+(f x).length) at len
    change Reads seq _ (g x ++ p.flatMap g) ∧ _ ∧ _
    constructor
    · exact head.append (by rw [len]; exact r)
    constructor
    · change slot C i + (g x ++ p.flatMap g).length = slot C (i+(f x ++ p.flatMap f).length)
      rw [List.length_append,List.length_append,← Nat.add_assoc,len,← Nat.add_assoc,l]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hh
      · exact hl
      · exact t y hh

end BinaryMarkers

/- Odd block occurrences satisfy the Zimin condition. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

theorem lose_empty {α : Type} (p : Pattern) (g : ℕ → List α) :
    (p.filter fun x => !(g x).isEmpty).flatMap g = p.flatMap g := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases e : g a = []
    · simp [e,ih]
    · simp [e,ih]

theorem one_letter (p : Pattern) (hp : p.length ≤ 1) : Inside p := by
  cases p with
  | nil => exact ⟨0,fun _ => [],by simp [Nonerasing],⟨[],[],rfl⟩⟩
  | cons a l =>
    have e : l = [] := by simpa using hp
    subst l
    exact ⟨1,fun _ => [0],by simp [Nonerasing],⟨[],[],rfl⟩⟩

theorem lower_length {α : Type} (p : Pattern) (f : ℕ → List α)
    (ne : Nonerasing p f) : p.length ≤ (p.flatMap f).length := by
  induction p with
  | nil => simp
  | cons x l ih =>
    have a := List.length_pos_iff.mpr (ne x (by simp))
    have b := ih (fun y hy => ne y (List.mem_cons_of_mem x hy))
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem odd_descent (m : ℕ) :
    ∀ (p : Pattern) (f : ℕ → Block) (i : ℕ), p.reverse = p →
      (∀ x ∈ p, (f x).length%2=1) →
      Reads seq i (p.flatMap f) → (p.flatMap f).length ≤ m → Inside p := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p f i pal odd r le
    have ne : Nonerasing p f := by
      intro x hx h
      have ho := odd x hx
      simp [h] at ho
    by_cases tiny : (p.flatMap f).length ≤ 1
    · exact one_letter p ((lower_length p f ne).trans tiny)
    let C := i+i+(p.flatMap f).length
    let t := gate C i (i+(p.flatMap f).length)
    let g (x : ℕ) := fold C t (f x)
    let keep (x : ℕ) := !(g x).isEmpty
    have rev : Reads seq i (p.reverse.flatMap f) := by rwa [pal]
    obtain ⟨read,sz,yes⟩ := slide (C:=C) (c:=t) p r rev odd rfl rfl
    change Reads seq (slot C i) (p.flatMap g) at read
    change slot C i+(p.flatMap g).length = slot C (i+(p.flatMap f).length) at sz
    have lt : (p.flatMap g).length < m := by
      unfold slot at sz
      split at sz <;> omega
    have rem : Inside (p.filter keep) := by
      have equal : (p.filter keep).flatMap g=p.flatMap g := lose_empty p g
      apply ih (p.flatMap g).length lt _ g (slot C i)
      · rw [← List.filter_reverse,pal]
      · intro x hx
        obtain ⟨mem,nz⟩ := List.mem_filter.mp hx
        have nx : g x ≠ [] := by simpa [keep] using nz
        exact (yes x mem).resolve_right fun e => nx e.1
      · rwa [equal]
      · rw [equal]
    apply lift_inside p keep (fun x => donor C (f x)) (fun x => !donor C (f x))
      (relay C p r odd) _ rem
    intro x hx hk
    have hnil : g x = [] := by simpa [keep] using hk
    have zero : (fold C t (f x)).length = 0 := List.length_eq_zero_iff.mpr hnil
    have d := ((yes x hx).resolve_left (by rw [zero];decide)).2
    exact ⟨d,by simp [d]⟩

end BinaryMarkers

/- Any surviving occurrence has even block lengths and can be chosen
to start on the second symbol of a substituted pair. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

def follow (f : ℕ → Block) (x y : ℕ) : Prop :=
  (bit (f x) + (f x).length)%2 = bit (f y)

theorem transitions {p : Pattern} {i : ℕ} {f : ℕ → Block}
    (ne : Nonerasing p f) (r : Reads seq i (p.flatMap f)) :
    List.IsChain (follow f) p := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b l =>
      rw [List.flatMap_cons] at r
      have tail := r.right
      rw [List.flatMap_cons] at tail
      apply List.IsChain.cons_cons
      · unfold follow
        rw [read_bit r.left (List.length_pos_iff.mpr (ne a (by simp))),
          read_bit tail.left (List.length_pos_iff.mpr (ne b (by simp)))]
        omega
      exact ih (fun x hx => ne x (List.mem_cons_of_mem _ hx)) r.right

theorem shared_parity (p : Pattern) (f : ℕ → Block) (pal : p.reverse=p)
    (chain : List.IsChain (follow f) p) :
    ∀ x ∈ p, ∀ y ∈ p, (f x).length%2=(f y).length%2 := by
  have rev := List.isChain_reverse.mp (show List.IsChain (follow f) p.reverse by rwa [pal])
  intro x hx y hy
  have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  have atIndex (i : ℕ) (hi : i < p.length) : (f p[i]).length%2=(f p[0]).length%2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a : follow f p[i] p[i+1] := List.isChain_iff_getElem.mp chain i hi
      have b : follow f p[i+1] p[i] := List.isChain_iff_getElem.mp rev i hi
      unfold follow at a b
      have l := ih (by omega)
      omega
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  exact (atIndex _ hi).trans (atIndex _ hj).symm

theorem halve_join (u v : Block) (even : u.length%2=0) :
    halve (u++v) = halve u ++ halve v := by
  induction u using halve.induct with
  | case1 => rfl
  | case2 => simp at even
  | case3 a b l ih =>
    simp only [List.length_cons] at even
    simp only [List.cons_append,halve,ih (by omega)]

theorem halve_even (p : Pattern) (f : ℕ → Block) (even : ∀ x ∈ p, (f x).length%2=0) :
    halve (p.flatMap f) = p.flatMap (fun x => halve (f x)) := by
  induction p with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,halve_join _ _ (even x (by simp))]
    rw [ih (fun y hy => even y (List.mem_cons_of_mem x hy))]

end BinaryMarkers

/- Indexing shifted occurrences by their cuts in the pattern. -/
namespace BinaryMarkers
open TernaryMarkers

def Sep (p : Pattern) : Prop :=
  ∀ i j : ℕ, ∀ (hi : i < p.length) (hj : j < p.length),
    p[i]=p[j] → i%2=j%2

def EvenBlocks (f : ℕ → Block) (p : Pattern) : Prop :=
  ∀ x ∈ p, (f x).length%2=0

theorem EvenBlocks.total {p : Pattern} {f : ℕ → Block} (e : EvenBlocks f p) :
    (p.flatMap f).length%2 = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have h := e x (by simp)
    have l := ih (fun y hy => e y (List.mem_cons_of_mem x hy))
    rw [List.flatMap_cons,List.length_append]
    omega

def Visit (p : Pattern) (f : ℕ → Block) (s x k a : ℕ) : Prop :=
  ∃ l r : Pattern, p=l ++ x::r ∧ k=l.length ∧ a=s+(l.flatMap f).length/2

theorem Visit.mem {p f s x k a} (h : Visit p f s x k a) : x ∈ p := by
  obtain ⟨l,r,rfl,_,_⟩ := h
  simp

theorem Visit.get {p f s x k a} (h : Visit p f s x k a) : ∃ hk : k < p.length, p[k] = x := by
  obtain ⟨l,r,rfl,rfl,_⟩ := h
  refine ⟨by simp,?_⟩
  rw [List.getElem_append_right (by omega)]
  simp

theorem Visit.same_index {p f s x k a l b} (h : Visit p f s x k a) (e : Visit p f s x l b)
    (sep : Sep p) : k%2=l%2 := by
  obtain ⟨hk,he⟩ := h.get
  obtain ⟨hl,he'⟩ := e.get
  exact sep k l hk hl (he.trans he'.symm)

theorem at_site {p f s x k a} (h : Visit p f s x k a) (pal : p.reverse=p)
    (even : EvenBlocks f p) (read : Reads seq (2*s+1) (p.flatMap f)) :
    ∃ b, Reads seq (2*a+1) (f x) ∧ Reads seq (2*b+1) (f x) ∧
      a+b+(f x).length/2=2*s+(p.flatMap f).length/2 := by
  obtain ⟨l,r,rfl,_,rfl⟩ := h
  have ll : EvenBlocks f l := fun y hy => even y (List.mem_append_left _ hy)
  have rr : EvenBlocks f r := fun y hy =>
    even y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have lx := even x (by simp)
  have le := ll.total
  have re := rr.total
  have rev : Reads seq (2*s+1) ((l++x::r).reverse.flatMap f) := by rwa [pal]
  rw [List.flatMap_append,List.flatMap_cons] at read ⊢
  rw [List.reverse_append,List.reverse_cons,List.flatMap_append,List.flatMap_append] at rev
  refine ⟨s+(r.flatMap f).length/2,?_,?_,?_⟩
  · rw [show 2*(s+(l.flatMap f).length/2)+1=2*s+1+(l.flatMap f).length by omega]
    exact read.right.left
  · have z := rev.left.right
    rw [reverse_len,List.flatMap_cons,List.flatMap_nil,List.append_nil] at z
    rwa [show 2*(s+(r.flatMap f).length/2)+1=2*s+1+(r.flatMap f).length by omega]
  · rw [List.length_append,List.length_append]
    omega

theorem same_low (a b : ℕ) (same : a%2=b%2)
    (ha : seq (2*a)=seq (2*b)) : seq a=seq b := by
  have v := congrArg Fin.val ha
  rw [low,low] at v
  apply Fin.ext
  simp only [seq]
  omega

theorem same_high (a b : ℕ) (same : a%2=b%2)
    (ha : seq (2*a+1)=seq (2*b+1)) : seq a=seq b := by
  have v := congrArg Fin.val ha
  rw [high,high] at v
  apply Fin.ext
  simp only [seq]
  omega

/-- The two endpoint symbols supply the missing halves of the two pairs
as soon as the starting parity at the parent scale is known. -/
theorem span_eq {u : Block} {a b m : ℕ} (hp : 0 < m) (len : u.length = 2*m)
    (h : Reads seq (2*a+1) u) (g : Reads seq (2*b+1) u) (same : a%2=b%2) :
    ∀ j ≤ m, seq (a+j)=seq (b+j) := by
  intro j hj
  by_cases lt : j < m
  · apply same_high _ _ (by omega)
    rw [show 2*(a+j)+1=2*a+1+2*j by omega,show 2*(b+j)+1=2*b+1+2*j by omega]
    exact (h _ (by omega)).trans (g _ (by omega)).symm
  · apply same_low _ _ (by omega)
    have x := last_same (by omega) h g
    rwa [show 2*a+1+u.length-1=2*(a+j) by omega,
      show 2*b+1+u.length-1=2*(b+j) by omega] at x

theorem long_shift {u : Block} {a b m : ℕ} (hp : 2 ≤ m) (len : u.length = 2*m)
    (h : Reads seq (2*a+1) u) (g : Reads seq (2*b+1) u) : a%4=b%4 := by
  have x := same_start (by omega) h g
  have e := span_eq (by omega) len h g (by omega)
  by_cases ha : a%2=0
  · exact locate_pair ha (e 0 (by omega)) (e 1 (by omega))
  have t := locate_pair (i:=a+1) (j:=b+1) (by omega) (e 1 (by omega)) (e 2 (by omega))
  omega

end BinaryMarkers

/- Moving all cuts to the boundaries of pairs. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

abbrev Schedule := ℕ → ℕ → ℕ

def piece (D : Schedule) (u : Block) (k a : ℕ) : Block :=
  List.ofFn fun j : Fin (D (k+1) (a+u.length/2) - D k a) => seq (D k a + j.val)

theorem segment_length (D : Schedule) (u : Block) (k a : ℕ) :
    (piece D u k a).length = D (k+1) (a+u.length/2)-D k a := List.length_ofFn

theorem index_color {p : Pattern} (sep : Sep p) (k : ℕ) (hk : k < p.length) :
    p.idxOf p[k]%2=k%2 := by
  have lt := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  exact sep _ _ lt hk (List.getElem_idxOf _)

theorem same_piece {D : Schedule} {u : Block} {k a l b d : ℕ}
    (hk : D (k+1) (a+u.length/2)-D k a=d)
    (hl : D (l+1) (b+u.length/2)-D l b=d)
    (h : ∀ j < d, seq (D k a+j)=seq (D l b+j)) :
    piece D u k a = piece D u l b := by
  apply List.ext_getElem
  · rw [segment_length,segment_length,hk,hl]
  intro j hj hj'
  have r : Reads seq (D k a) (piece D u k a) := Reads.window _ _ _
  have t : Reads seq (D l b) (piece D u l b) := Reads.window _ _ _
  have lt : j < d := by rwa [segment_length,hk] at hj
  exact (r _ hj).symm.trans ((h j lt).trans (t _ hj'))

theorem lift_visit {p f s x k a y} (h : Visit p f (s+(f y).length/2) x k a)
    (ev : (f y).length%2=0) : Visit (y::p) f s x (k+1) a := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := h
  refine ⟨y::l,r,rfl,rfl,?_⟩
  rw [List.flatMap_cons,List.length_append]
  omega

theorem glue (p : Pattern) (D : Schedule) (f g : ℕ → Block) (i s : ℕ) (ev : EvenBlocks f p)
    (ok : ∀ x k a, Visit p f s x k a →
      D (i+k) a ≤ D (i+k+1) (a+(f x).length/2) ∧ g x = piece D (f x) (i+k) a) :
    Reads seq (D i s) (p.flatMap g) ∧
      D i s + (p.flatMap g).length = D (i+p.length) (s+(p.flatMap f).length/2) := by
  induction p generalizing i s with
  | nil => simp [Reads]
  | cons x p ih =>
    have he := ev x (by simp)
    have ht : EvenBlocks f p := fun y hy => ev y (List.mem_cons_of_mem x hy)
    obtain ⟨lo,eq⟩ := ok x 0 s ⟨[],p,rfl,rfl,by simp⟩
    rw [Nat.add_zero] at lo eq
    have head : Reads seq (D i s) (g x) := by rw [eq]; exact Reads.window _ _ _
    have l : D i s + (g x).length = D (i+1) (s+(f x).length/2) := by
      rw [eq,segment_length,Nat.add_sub_of_le lo]
    obtain ⟨r,t⟩ := ih (i+1) (s+(f x).length/2) ht (by
      intro y k a hv
      rw [show i+1+k=i+(k+1) by omega]
      exact ok _ _ _ (lift_visit hv he))
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,List.length_cons]
    refine ⟨head.append (by rw [l];exact r),?_⟩
    rw [← Nat.add_assoc,l,t]
    congr 1 <;> omega

theorem can_erase (p : Pattern) (sep : Sep p) :
    List.IsChain (fun x y => (!(decide (p.idxOf x % 2 = 0))) = decide (p.idxOf y % 2 = 0)) p := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have a := index_color sep i (by omega)
  have b := index_color sep (i+1) hi
  rw [a,b]
  rcases (show (i%2=0 ∧ (i+1)%2=1) ∨ (i%2=1 ∧ (i+1)%2=0) by omega) with
    ⟨e,t⟩|⟨e,t⟩ <;> rw [e,t] <;> decide

theorem site_exists {p : Pattern} (f : ℕ → Block) (s : ℕ) {x : ℕ} (hx : x ∈ p) :
    ∃ k a, Visit p f s x k a := by
  induction p generalizing s with
  | nil => simp at hx
  | cons y p ih =>
    rcases List.mem_cons.mp hx with rfl|hh
    · exact ⟨0,s,[],p,rfl,rfl,by simp⟩
    obtain ⟨k,a,l,r,e,t,z⟩ := ih s hh
    exact ⟨(y::l).length,s+((y::l).flatMap f).length/2,y::l,r,by rw [e];rfl,rfl,rfl⟩

theorem by_schedule {p : Pattern} {f : ℕ → Block} {s : ℕ} (sep : Sep p)
    (pal : p.reverse=p) (ev : EvenBlocks f p) (D : Schedule)
    (congruent : ∀ x k a l b, Visit p f s x k a → Visit p f s x l b →
      piece D (f x) k a = piece D (f x) l b)
    (valid : ∀ x k a, Visit p f s x k a →
      D k a ≤ D (k+1) (a+(f x).length/2) ∧
      ((piece D (f x) k a).length%2=1 ∨ (piece D (f x) k a=[] ∧ k%2=0))) :
    Inside p := by
  classical
  have ex (x : ℕ) : ∃ v : Block, ∀ k a, Visit p f s x k a → v = piece D (f x) k a := by
    by_cases hx : x ∈ p
    · obtain ⟨k,a,h⟩ := site_exists f s hx
      exact ⟨_,fun l b e => congruent x k a l b h e⟩
    · exact ⟨[],fun _ _ e => (hx e.mem).elim⟩
  choose g hg using ex
  have read := (glue p D f g 0 s ev (by
    intro x k a pt
    rw [Nat.zero_add]
    exact ⟨(valid x k a pt).1,hg x k a pt⟩)).1
  let keep (x : ℕ) := !(g x).isEmpty
  let col (x : ℕ) := decide (p.idxOf x%2=0)
  have eq : (p.filter keep).flatMap g = p.flatMap g := lose_empty p g
  have odd (x) (hx : x ∈ p.filter keep) : (g x).length%2=1 := by
    obtain ⟨h,nz⟩ := List.mem_filter.mp hx
    obtain ⟨k,a,pt⟩ := site_exists f s h
    have non : g x ≠ [] := by simpa [keep] using nz
    rw [hg x k a pt] at non ⊢
    exact (valid x k a pt).2.resolve_right (fun e => non e.1)
  have embedded : Inside (p.filter keep) := by
    have rev : (p.filter keep).reverse = p.filter keep := by rw [← List.filter_reverse,pal]
    exact odd_descent _ _ g (D 0 s) rev odd (by rwa [eq]) le_rfl
  apply lift_inside p keep col (fun x => !col x) (can_erase p sep) _ embedded
  intro x hx empty
  obtain ⟨k,a,pt⟩ := site_exists f s hx
  have gone : piece D (f x) k a = [] := by rw [← hg x k a pt]; simpa [keep] using empty
  have h := ((valid x k a pt).2.resolve_left (by simp [gone])).2
  obtain ⟨hk,ex⟩ := pt.get
  have key := index_color sep k hk
  rw [ex,h] at key
  simp [col,key]

end BinaryMarkers

/- Restrictions on a second-scale occurrence. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

def total (p : Pattern) (f : ℕ → Block) (s : ℕ) : ℕ := 2*s+(p.flatMap f).length/2

theorem positive_half {u : Block} (ne : u ≠ []) (ev : u.length%2=0) :
    1 ≤ u.length/2 ∧ u.length = 2*(u.length/2) := by
  have t := List.length_pos_iff.mpr ne
  omega

theorem reflect {p f s x k a} (pt : Visit p f s x k a)
    (pal : p.reverse=p) (ev : EvenBlocks f p) (rr : Reads seq (2*s+1) (p.flatMap f))
    (long : 2 ≤ (f x).length/2) :
    (2*a + (f x).length/2)%4 = total p f s % 4 := by
  obtain ⟨b,h,g,e⟩ := at_site pt pal ev rr
  have ep := ev x pt.mem
  have same := long_shift long (by omega) h g
  unfold total
  omega

theorem size_mod (p : Pattern) (f : ℕ → Block)
    (hp : ∀ x ∈ p, (f x).length%4=2) :
    (p.flatMap f).length % 4 = 2*(p.length%2) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have lt := hp x (by simp)
    have t := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem odd_location {p f s x k a} (pt : Visit p f s x k a)
    (ho : ∀ y ∈ p, (f y).length%4=2) : a%2=(s+k)%2 := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := pt
  have h := size_mod l f (fun y hy => ho y (List.mem_append_left _ hy))
  omega

theorem odd_half {p : Pattern} {f : ℕ → Block} {s : ℕ}
    (pal : p.reverse=p) (sep : Sep p) (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (rr : Reads seq (2*s+1) (p.flatMap f)) (ho : total p f s % 2 = 1) : Inside p := by
  have mod (x) (hx : x ∈ p) : (f x).length%4=2 := by
    obtain ⟨k,a,pt⟩ := site_exists f s hx
    have t := positive_half (ne x hx) (ev x hx)
    by_cases long : 2 ≤ (f x).length/2
    · have h := reflect pt pal ev rr long
      omega
    omega
  refine by_schedule (s:=s) sep pal ev (fun _ a => a) ?_ ?_
  · intro x k a l b ha hb
    obtain ⟨_,ra,_,_⟩ := at_site ha pal ev rr
    obtain ⟨_,rb,_,_⟩ := at_site hb pal ev rr
    have ea := odd_location ha mod
    have eb := odd_location hb mod
    have er := ha.same_index hb sep
    have t := positive_half (ne x ha.mem) (ev x ha.mem)
    have align := span_eq t.1 t.2 ra rb (by omega)
    exact same_piece (d:=(f x).length/2) (by simp) (by simp) (fun i hi => align i hi.le)
  · intro x k a h
    have t := mod x h.mem
    refine ⟨by omega,Or.inl ?_⟩
    rw [segment_length]
    omega

end BinaryMarkers

/- A boundary shift for the even second-scale case with matching endpoint parity. -/
namespace BinaryMarkers
open TernaryMarkers

def shade (u : Block) : ℕ := ((u.headD 0).val+(u.getD (u.length-1) 0).val)%2

theorem edge_value {u : Block} {a m : ℕ} (h : Reads seq (2*a+1) u)
    (len : u.length=2*m) (pos : 0 < m) :
    shade u = (sig a + (a+m) + sig (a+m))%2 := by
  have h0 : seq (2*a+1) = u.headD 0 := by
    cases u with
    | nil => simp at len;omega
    | cons => exact h 0 (by simp)
  have hn : seq (2*(a+m)) = u.getD (u.length-1) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega : u.length-1 < u.length),
      show 2*(a+m) = 2*a+1+(u.length-1) by omega]
    exact h _ _
  rw [shade,← h0,← hn,high,low]
  omega

theorem phase_signal (a : ℕ) (ha : a%2=0) :
    (sig a + sig (a+1))%2 = a/2%2 := by
  have e : ((seq a).val+(seq (a+1)).val)%2 = a/2%2 := by
    let k := a/2
    have eq : a = 2*k := by unfold k;omega
    rw [eq,low,high]
    omega
  simp only [seq] at e
  omega

theorem short_even {u : Block} {a d : ℕ} (h : Reads seq (2*a+1) u)
    (len : u.length=2) (dval : shade u=d) (ha : a%2=0) : a%4=2-2*d := by
  have e := edge_value (m:=1) h len (by decide)
  have j := phase_signal a ha
  omega

theorem short_location {p f s x k a} (pt : Visit p f s x k a)
    (pal : p.reverse=p) (ev : EvenBlocks f p) (rr : Reads seq (2*s+1) (p.flatMap f))
    (len : (f x).length = 2) (d : ℕ) (he : total p f s % 4 = 2*d)
    (dval : shade (f x) = d) : a%4=1-d ∨ a%4=2-d := by
  obtain ⟨b,h,g,e⟩ := at_site pt pal ev rr
  unfold total at he
  by_cases hd : a%2=0
  · have t := short_even h len dval hd
    omega
  · have t := short_even g len dval (by omega)
    omega

def move (d k a : ℕ) : ℕ :=
  if a%4=1-d then 1 else if a%4=3-d then 0 else if k%2=0 then 1 else 0

def adjust (d : ℕ) (k a : ℕ) := a + move d k a

theorem move_le (d k a : ℕ) : move d k a ≤ 1 := by
  unfold move
  split_ifs <;> decide

theorem long_move {k a m d : ℕ} (e : (2*a+m)%4=2*d) (pos : 2 ≤ m) :
    adjust d k a ≤ adjust d (k+1) (a+m) ∧
    (adjust d (k+1) (a+m)-adjust d k a)%2=1 := by
  have hd : d=0 ∨ d=1 := by omega
  unfold adjust move
  rcases hd with rfl | rfl <;> split_ifs <;> omega

theorem short_move {k a d : ℕ} (hd : d<2) (pos : a%4=1-d ∨ a%4=2-d) :
    (k%2=0 ∧ adjust d (k+1) (a+1)=adjust d k a) ∨
    (k%2=1 ∧ adjust d (k+1) (a+1)=adjust d k a+1 ∧ adjust d k a%2=d) := by
  have cases : d=0 ∨ d=1 := by omega
  unfold adjust move
  rcases cases with rfl | rfl <;> split_ifs <;> omega

theorem retained {u : Block} {a d z : ℕ} (h : Reads seq (2*a+1) u) (len : u.length=2)
    (dval : shade u=d) (lo : a≤z) (hi : z≤a+1) (tag : z%2=d) :
    (seq z).val=2*d+(u.headD 0).val%2 := by
  have e := edge_value (m:=1) h len (by decide)
  have first : u.headD 0 = seq (2*a+1) := by
    cases u with
    | nil => simp at len
    | cons => exact (h 0 (by simp)).symm
  rw [first,high]
  change 2*(z%2)+sig z%2 = _
  rcases (show z=a ∨ z=a+1 by omega) with rfl|rfl <;> omega

end BinaryMarkers

/- The matching endpoint case descends to odd blocks. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

theorem same_long_piece {u : Block} {a b k l d : ℕ}
    (h : Reads seq (2*a+1) u) (g : Reads seq (2*b+1) u) (k_eq : k%2=l%2)
    (long : 2 ≤ u.length/2) (len : u.length=2*(u.length/2)) :
    piece (adjust d) u k a = piece (adjust d) u l b := by
  have hm := long_shift long len h g
  have head : move d k a = move d l b := by unfold move;rw [hm,k_eq]
  have tail : move d (k+1) (a+u.length/2) = move d (l+1) (b+u.length/2) := by
    have e : (a+u.length/2)%4=(b+u.length/2)%4 := by omega
    have f : (k+1)%2=(l+1)%2 := by omega
    unfold move
    rw [e,f]
  have hl := move_le d k a
  have he := move_le d (k+1) (a+u.length/2)
  apply same_piece (d:=adjust d (k+1) (a+u.length/2)-adjust d k a) rfl
  · unfold adjust;omega
  intro j hj
  unfold adjust at hj ⊢
  rw [← head,Nat.add_assoc,Nat.add_assoc b]
  exact span_eq (by omega) len h g (by omega) _ (by omega)

theorem same_short_piece {u : Block} {a b k l d : ℕ}
    (h : Reads seq (2*a+1) u) (g : Reads seq (2*b+1) u) (k_eq : k%2=l%2)
    (len : u.length=2) (hd : d<2) (dval : shade u=d)
    (la : a%4=1-d ∨ a%4=2-d) (lb : b%4=1-d ∨ b%4=2-d) :
    piece (adjust d) u k a = piece (adjust d) u l b := by
  have t := short_move (k:=k) hd la
  have w := short_move (k:=l) hd lb
  have el : u.length/2=1 := by omega
  by_cases ph : k%2=0
  · exact same_piece (d:=0) (by rw [el];omega) (by rw [el];omega) (by intro j hj;omega)
  · apply same_piece (d:=1) (by rw [el];omega) (by rw [el];omega)
    intro j hj
    obtain rfl : j=0 := by omega
    rw [add_zero,add_zero]
    have pa := move_le d k a
    have pb := move_le d l b
    have v := retained (z:=adjust d k a) h len dval
      (by unfold adjust;omega) (by unfold adjust;omega) (by omega)
    have u' := retained (z:=adjust d l b) g len dval
      (by unfold adjust;omega) (by unfold adjust;omega) (by omega)
    exact Fin.ext (v.trans u'.symm)

theorem matching_case {p : Pattern} {f : ℕ → Block} {s : ℕ} (pal : p.reverse=p)
    (sep : Sep p) (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (rr : Reads seq (2*s+1) (p.flatMap f)) (d : ℕ) (he : total p f s % 4=2*d)
    (agrees : ∀ x ∈ p, (f x).length=2 → shade (f x)=d) : Inside p := by
  have hd : d < 2 := by omega
  apply by_schedule (s:=s) sep pal ev (adjust d)
  · intro x k a l b pt pt'
    have hx := pt.mem
    obtain ⟨_,h,_,_⟩ := at_site pt pal ev rr
    obtain ⟨_,g,_,_⟩ := at_site pt' pal ev rr
    have lo := positive_half (ne x hx) (ev x hx)
    by_cases long : 2 ≤ (f x).length/2
    · exact same_long_piece h g (pt.same_index pt' sep) long lo.2
    · have len : (f x).length = 2 := by omega
      have val := agrees x hx len
      exact same_short_piece h g (pt.same_index pt' sep) len hd val
        (short_location pt pal ev rr len d he val) (short_location pt' pal ev rr len d he val)
  · intro x k a pt
    have hx := pt.mem
    have lo := positive_half (ne x hx) (ev x hx)
    rw [← List.length_eq_zero_iff (l := piece (adjust d) (f x) k a),segment_length]
    by_cases long : 2 ≤ (f x).length/2
    · have g := long_move (k:=k) ((reflect pt pal ev rr long).trans he) long
      exact ⟨g.1,Or.inl g.2⟩
    · have len : (f x).length = 2 := by omega
      have ps := short_location pt pal ev rr len d he (agrees _ hx len)
      have h := short_move (k:=k) hd ps
      rw [show (f x).length/2=1 by omega]
      omega

end BinaryMarkers

/- Both mirrored contacts determine the same endpoint parity. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

def last (u : Block) := u.getD (u.length-1) 0

theorem read_first {i : ℕ} {u : Block} (r : Reads seq i u) (ne : u ≠ []) :
    u.headD 0 = seq i := by
  cases u with
  | nil => contradiction
  | cons => exact (r 0 (by simp)).symm

theorem read_last {i : ℕ} {u : Block} (r : Reads seq i u) (ne : u ≠ []) :
    last u = seq (i+u.length-1) := by
  have h := List.length_pos_iff.mpr ne
  rw [last,List.getD_eq_getElem _ _ (by omega : u.length-1 < u.length),Nat.add_sub_assoc h]
  exact (r _ _).symm

theorem joint (v : ℕ) (odd : v%2=1) :
    ((seq (v-1)).val+(seq v).val)%2=v/2%2 := by
  let k := v/2
  have a : v-1=2*k := by unfold k;omega
  have b : v=2*k+1 := by unfold k;omega
  rw [a,b,low,high]
  omega

theorem contact {a b : Block} {s : ℕ}
    (r : Reads seq s a) (t : Reads seq (s+a.length) b)
    (ha : a ≠ []) (hb : b ≠ []) (odd : (s+a.length)%2=1) :
    ((last a).val + (b.headD 0).val)%2=(s+a.length)/2%2 := by
  rw [read_first t hb,read_last r ha]
  exact joint _ odd

theorem constant_chain {f : ℕ → Block} (p : Pattern) {i j : ℕ}
    (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (r : Reads seq i (p.flatMap f)) (z : Reads seq j (p.reverse.flatMap f))
    (odd : i%2=1) (sum : (i+j+(p.flatMap f).length)%4=2) :
    List.IsChain (fun x y => shade (f x) = shade (f y)) p := by
  induction p generalizing i j with
  | nil => simp
  | cons x p ih =>
    have ex := ev x (by simp)
    have ix : (i+(f x).length)%2=1 := by omega
    rw [List.flatMap_cons] at r sum
    rw [List.length_append] at sum
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] at z
    have tail := ih (fun y hy => ne y (List.mem_cons_of_mem x hy))
      (fun y hy => ev y (List.mem_cons_of_mem x hy)) r.right z.left ix (by omega)
    cases p with
    | nil => simp
    | cons y l =>
      apply List.IsChain.cons_cons _ tail
      have x0 := ne x (by simp)
      have y0 := ne y (by simp)
      have a := r.right
      rw [List.flatMap_cons] at a
      have b := z.left
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil] at b
      have xr := z.right
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,← Nat.add_assoc] at xr
      rw [List.flatMap_cons,List.length_append] at sum
      have ep := contact r.left a.left x0 y0 ix
      have mid : (j+(l.reverse.flatMap f).length+(f y).length)%2=1 := by
        rw [reverse_len]; omega
      have et := contact b.right xr y0 x0 mid
      rw [reverse_len] at et
      change (((f x).headD 0).val + (last (f x)).val)%2 =
        (((f y).headD 0).val + (last (f y)).val)%2
      omega

theorem constant_endpoints {p : Pattern} {f : ℕ → Block} {s : ℕ}
    (pal : p.reverse=p) (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (read : Reads seq (2*s+1) (p.flatMap f)) (t : total p f s%2=0) :
    ∀ x ∈ p, ∀ y ∈ p, shade (f x)=shade (f y) := by
  have odd : (2*s+1)%2=1 := by omega
  have h := ev.total
  unfold total at t
  have chain := constant_chain (j:=2*s+1) p ne ev read (by rwa [pal]) odd (by omega)
  have flat (q : Pattern) (r : List.IsChain (fun x y => shade (f x) = shade (f y)) q) :
      ∀ x ∈ q, ∀ y ∈ q, shade (f x)=shade (f y) := by
    induction q with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
        obtain ⟨e,rs⟩ := List.isChain_cons_cons.mp r
        have shared (x) (hx : x ∈ a::b::l) : shade (f x)=shade (f b) := by
          rcases List.mem_cons.mp hx with rfl|h'
          · exact e
          · exact ih rs _ h' _ (by simp)
        exact fun x hx y hy => (shared _ hx).trans (shared _ hy).symm
  exact flat p chain

end BinaryMarkers

/- The two possible short-block residues at an exceptional shift. -/
namespace BinaryMarkers
open TernaryMarkers

def leading (u : Block) := (u.headD 0).val%2

def tone (d a : ℕ) : ℕ := (sig a + if a%4=d then 1 else 0)%2

theorem short_bad {p f s x k a} (pt : Visit p f s x k a)
    (pal : p.reverse=p) (ev : EvenBlocks f p) (rr : Reads seq (2*s+1) (p.flatMap f))
    (len : (f x).length=2) (d : ℕ) (off : total p f s%4 + 2*d=2)
    (dval : shade (f x)=d) : a%4=2-2*d ∨ a%4=3 := by
  obtain ⟨b,h,g,e⟩ := at_site pt pal ev rr
  unfold total at off
  by_cases hd : a%2=0
  · exact Or.inl (short_even h len dval hd)
  · have t := short_even g len dval (by omega)
    omega

end BinaryMarkers

namespace BinaryMarkers
open TernaryMarkers

theorem even_outside (p : Pattern) (pal : p.reverse=p) (outside : ¬Inside p)
    {i : ℕ} {f : ℕ → Block} (ne : Nonerasing p f) (r : Reads seq i (p.flatMap f)) :
    ∀ x ∈ p, (f x).length%2=0 := by
  intro x hx
  by_contra odd
  have u := shared_parity p f pal (transitions ne r) x hx
  apply outside
  apply odd_descent _ p f i pal _ r le_rfl
  intro y hy
  rw [← u y hy]
  omega

theorem colors_outside {p : Pattern} {f : ℕ → Block} {s : ℕ}
    (pal : p.reverse=p) (sep : Sep p) (outside : ¬Inside p)
    (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (rr : Reads seq (2*s+1) (p.flatMap f)) :
    ∃ d : ℕ, total p f s%4+2*d=2 ∧ (∀ y ∈ p, shade (f y)=d) ∧
       ∃ x ∈ p, (f x).length=2 := by
  have even : total p f s%2=0 := by
    by_contra ht
    exact outside (odd_half pal sep ne ev rr (by omega))
  let d := 1-(total p f s/2)%2
  have off : total p f s%4+2*d=2 := by unfold d;omega
  have mismatch : ∃ x ∈ p, (f x).length=2 ∧ shade (f x)=d := by
    by_contra! h
    refine outside (matching_case pal sep ne ev rr (total p f s/2%2) (by omega) ?_)
    intro x hx tx
    have no := h x hx tx
    have ht : shade (f x)<2 := Nat.mod_lt _ (by decide)
    unfold d at no
    omega
  obtain ⟨x,hx,sz,e⟩ := mismatch
  have uniform (y) (hy : y ∈ p) : shade (f y)=d :=
    (constant_endpoints pal ne ev rr even y hy x hx).trans e
  exact ⟨d,off,uniform,x,hx,sz⟩

end BinaryMarkers

/- Reversal followed by a letter permutation exchanges the two exceptional residues. -/
namespace BinaryMarkers
open TernaryMarkers

def rho (x : Tile) : Tile :=
  ⟨2*(1-x.val/2)+(x.val/2+x.val)%2,by omega⟩

theorem rho_pair {a b : ℕ} (h : seq b=rho (seq a)) :
    seq (2*b+1) = rho (seq (2*a)) ∧ seq (2*b)=rho (seq (2*a+1)) := by
  have hr := congrArg Fin.val h
  have ha := tag_eq a
  have hb := tag_eq b
  change 2*(b%2)+sig b%2=2*(1-(seq a).val/2)+((seq a).val/2+(seq a).val)%2 at hr
  rw [ha] at hr
  have ev : (seq a).val=2*(a%2)+sig a%2 := rfl
  rw [ev] at hr
  constructor
  · apply Fin.ext
    simp only [rho,high,low]
    omega
  · apply Fin.ext
    simp only [rho,high,low]
    omega

theorem rho_prefix (n i j : ℕ) (e : i+j+1=2^n) :
    seq (2^n+j) = rho (seq i) := by
  induction n generalizing i j with
  | zero =>
    rw [show i=0 by omega,show j=0 by omega]
    have a : sig 0=0 := by rw [sig,if_pos rfl]
    have b : sig 1=0 := by rw [sig,if_neg (by decide),if_neg (by decide)];exact a
    apply Fin.ext
    norm_num [rho,seq,a,b]
  | succ n ih =>
    rw [pow_succ] at e ⊢
    have t := rho_pair (ih (i/2) (j/2) (by omega))
    by_cases h : i%2=0
    · rw [show 2^n*2+j=2*(2^n+j/2)+1 by omega,show i=2*(i/2) by omega]
      exact t.1
    · rw [show 2^n*2+j=2*(2^n+j/2) by omega,show i=2*(i/2)+1 by omega]
      exact t.2

def reflected (u : Block) : Block := u.reverse.map rho

theorem rho_read {i : ℕ} {u : Block} (r : Reads seq i u)
    (n : ℕ) (size : i+u.length ≤ 2^n) :
    Reads seq (2^n+(2^n-(i+u.length))) (reflected u) := by
  intro j hj
  have hj' : j < u.length := by simpa [reflected] using hj
  unfold reflected at hj ⊢
  rw [List.getElem_map,List.getElem_reverse]
  rw [← r _ (by omega)]
  rw [Nat.add_assoc]
  apply rho_prefix
  omega

theorem reflect_all (p : Pattern) (f : ℕ → Block) :
    reflected (p.flatMap f) = p.reverse.flatMap (fun x => reflected (f x)) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [reflected,List.flatMap_cons,List.reverse_append,List.reverse_cons,
      List.map_append,List.flatMap_append,List.flatMap_nil,List.append_nil] at ih ⊢
    rw [ih]

theorem switch_origin {p : Pattern} {s : ℕ} {f : ℕ → Block}
    (pal : p.reverse=p) (ne : Nonerasing p f) (ev : EvenBlocks f p)
    (r : Reads seq (2*s+1) (p.flatMap f)) (off : total p f s%4=2) :
    ∃ (t : ℕ) (g : ℕ → Block), Nonerasing p g ∧ Reads seq (2*t+1) (p.flatMap g) ∧
      (p.flatMap g).length=(p.flatMap f).length ∧ total p g t%4=0 := by
  let n := 2*s+1+(p.flatMap f).length
  have size : 2*s+1+(p.flatMap f).length ≤ 2^(n+1) := by
    exact le_trans (Nat.le_succ n) (Nat.lt_two_pow_self (n:=n+1)).le
  have hit := rho_read r (n+1) size
  let g := fun x => reflected (f x)
  rw [reflect_all,pal] at hit
  have eq : (p.flatMap g).length=(p.flatMap f).length := by
    have e := reflect_all p f
    rw [pal] at e
    change (reflected (p.flatMap f))=p.flatMap g at e
    rw [← e,reflected,List.length_map,List.length_reverse]
  have len := ev.total
  let y := 2^(n+1)+(2^(n+1)-(2*s+1+(p.flatMap f).length))
  have ep : 2^(n+1)%2=0 := by rw [pow_succ];omega
  have odd : y%2=1 := by unfold y;omega
  refine ⟨y/2,g,?_,?_,eq,?_⟩
  · intro x hx
    simpa [g,reflected] using ne x hx
  · rw [show 2*(y/2)+1=y by omega]
    exact hit
  · unfold total at off ⊢
    unfold y
    omega

end BinaryMarkers

/- Tracking parity through a sequence of erasures. -/
namespace BinaryMarkers
open TernaryMarkers

def Spot (p l : Pattern) (x : ℕ) : Prop := ∃ r : Pattern, p=l++x::r

theorem Spot.mem {p l x} (v : Spot p l x) : x ∈ p := by
  obtain ⟨r,rfl⟩ := v
  simp

theorem some_spot {p : Pattern} {x : ℕ} (hx : x ∈ p) : ∃ l, Spot p l x := by
  obtain ⟨_,_,l,r,h,_,_⟩ := site_exists (fun _ => []) 0 hx
  exact ⟨l,r,h⟩

theorem prefix_induction {p : Pattern} (A : Pattern → Prop)
    (init : A []) (step : ∀ l x, Spot p l x → A l → A (l++[x]))
    (l r : Pattern) (e : p=l++r) : A l := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact init
  | append_singleton l x ih =>
    rw [List.append_assoc] at e
    exact step l x ⟨_,e⟩ (ih _ e)

theorem assign_at {α : Type} [Inhabited α] {p : Pattern} (D : Pattern → ℕ → α)
    (well : ∀ l x m, Spot p l x → Spot p m x → D l x = D m x) :
    ∃ f : ℕ → α, ∀ l x, Spot p l x → f x=D l x := by
  classical
  have ex (x : ℕ) : ∃ y : α, ∀ l, Spot p l x → y=D l x := by
    by_cases h : x ∈ p
    · obtain ⟨l,hl⟩ := some_spot h
      exact ⟨D l x, fun m hm => well l x m hl hm⟩
    · exact ⟨default,fun l hl => (h hl.mem).elim⟩
  choose f hf using ex
  exact ⟨f,fun l x => hf x l⟩

def Liftable (p : Pattern) (keep : ℕ → Bool) : Prop :=
  Inside (p.filter keep) → Inside p

def Tints (p : Pattern) (keep : ℕ → Bool) (b : Pattern → ℕ) : Prop :=
  (∀ l x, Spot p l x →
    if keep x then b l + b (l++[x])=1 else b l=b (l++[x])) ∧
  (∀ l x m, Spot p l x → Spot p m x → keep x=true → b l=b m)

theorem Tints.position {p keep b} (colors : Tints p keep b)
    (l r : Pattern) (e : p=l++r) :
    (b l + (l.filter keep).length)%2=b []%2 := by
  apply prefix_induction (p:=p) (fun l => (b l + (l.filter keep).length)%2=b []%2)
    (by simp) _ l r e
  intro a x v ih
  have h := colors.1 a x v
  cases k : keep x <;> simp [k] at h ⊢ <;> omega

theorem Tints.at_index {p keep b} (colors : Tints p keep b)
    (i : ℕ) (hi : i < (p.filter keep).length) :
    ∃ l, Spot p l (p.filter keep)[i] ∧ keep (p.filter keep)[i]=true ∧
      b l < 2 ∧ (b l+i)%2=b []%2 := by
  let x := (p.filter keep)[i]
  have hx : x ∈ p.filter keep := List.getElem_mem hi
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hx
  have find (a : Pattern) (k : ℕ) (hk : k < (a.filter keep).length)
      (eq : (a.filter keep)[k]=x) :
      ∃ l r, a=l++x::r ∧ (l.filter keep).length=k := by
    induction a generalizing k with
    | nil => simp at hk
    | cons y ys ih =>
      by_cases e : keep y=true
      · cases k with
        | zero =>
          have z : y=x := by simpa [e] using eq
          exact ⟨[],ys,by simp [z],by simp⟩
        | succ k =>
          obtain ⟨l,r,hl,he⟩ := ih k (by simpa [e] using hk) (by simpa [e] using eq)
          exact ⟨y::l,r,by simp [hl],by simp [e,he]⟩
      · obtain ⟨l,r,hl,he⟩ := ih k (by simpa [e] using hk) (by simpa [e] using eq)
        exact ⟨y::l,r,by simp [hl],by simp [e,he]⟩
  obtain ⟨l,r,hl,hi'⟩ := find p i hi rfl
  have pt : Spot p l x := ⟨r,hl⟩
  have step := colors.1 _ _ pt
  rw [if_pos hk] at step
  refine ⟨l,pt,hk,by omega,?_⟩
  rw [← hi']
  exact colors.position _ _ hl

theorem Tints.separated {p keep b} (colors : Tints p keep b) : Sep (p.filter keep) := by
  intro i j hi hj eq
  obtain ⟨l,vl,hk,_,hl⟩ := colors.at_index i hi
  obtain ⟨m,vm,_,_,hm⟩ := colors.at_index j hj
  rw [← eq] at vm
  rw [colors.2 _ _ _ vl vm hk] at hl
  omega

theorem Liftable.more {p : Pattern} {keep : ℕ → Bool} {b : Pattern → ℕ}
    (prev : Liftable p keep) (colors : Tints p keep b)
    (next : ℕ → Bool) (z : ℕ)
    (sub : ∀ x, next x=true → keep x=true)
    (lock : ∀ l x, Spot p l x → keep x=true → next x=false → b l=z) :
    Liftable p next := by
  intro small
  apply prev
  let q := p.filter keep
  let left (x : ℕ) := decide ((z + q.idxOf x)%2=b []%2)
  apply lift_inside q next left (fun x => !left x)
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h : Sep q := colors.separated
    have a := index_color h i (by omega)
    have t := index_color h (i+1) hi
    unfold left
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · intro x hx gone
    obtain ⟨i,hi,ex⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨l,v,hk,_,h⟩ := colors.at_index i hi
    change q[i]=x at ex
    rw [ex] at v hk
    rw [lock l x v hk gone] at h
    have t := index_color colors.separated i hi
    change q.idxOf q[i]%2=i%2 at t
    rw [ex] at t
    have on : left x=true := decide_eq_true (by omega)
    exact ⟨on,by simp [on]⟩
  · have eq : q.filter next = p.filter next := by
      unfold q
      rw [List.filter_filter]
      congr 1
      funext x
      have := sub x
      cases e : next x <;> simp_all
    rwa [eq]

end BinaryMarkers

/- Consistent words assigned at pattern cuts, possibly of length zero. -/
namespace BinaryMarkers
open TernaryMarkers

def Walk (p : Pattern) (g : ℕ → Block) (pos : Pattern → ℕ) : Prop :=
  ∀ l x, Spot p l x → pos (l++[x])=pos l+(g x).length ∧ Reads seq (pos l) (g x)

theorem Walk.reach {p g pos} (w : Walk p g pos)
    (l r : Pattern) (e : p=l++r) :
    pos l=pos []+(l.flatMap g).length ∧ Reads seq (pos []) (l.flatMap g) := by
  apply prefix_induction (p:=p) (fun l =>
    pos l=pos []+(l.flatMap g).length ∧ Reads seq (pos []) (l.flatMap g))
    (by simp [Reads]) _ l r e
  intro a x v ih
  obtain ⟨step,rr⟩ := w _ _ v
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine ⟨by rw [step,ih.1,List.length_append,add_assoc],ih.2.append ?_⟩
  rwa [← ih.1]

theorem Walk.whole {p g pos} (w : Walk p g pos) :
    Reads seq (pos []) (p.flatMap g) := (w.reach p [] (by simp)).2

def overall (p : Pattern) (g : ℕ → Block) (pos : Pattern → ℕ) :=
  2*pos []+(p.flatMap g).length

theorem reflect_spot {p l r : Pattern} {x : ℕ} (pal : p.reverse=p) (e : p=l++x::r) :
    p=r.reverse++x::l.reverse := by
  conv_lhs => rw [← pal,e,List.reverse_append,List.reverse_cons,List.append_assoc]
  rfl

theorem Walk.mirror {p g pos} (w : Walk p g pos) (pal : p.reverse=p)
    {l r : Pattern} {x : ℕ} (e : p=l++x::r) :
    pos l+pos r.reverse+(g x).length=overall p g pos := by
  rw [(w.reach _ _ e).1,(w.reach _ _ (reflect_spot pal e)).1,reverse_len]
  unfold overall
  rw [e,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
  omega

theorem Walk.constant {p g pos} (w : Walk p g pos) (pal : p.reverse=p)
    {l r : Pattern} {x : ℕ} (e : p=l++x::r) (ne : g x ≠ []) :
    pos l%2=pos r.reverse%2 := by
  have a := (w l x ⟨r,e⟩).2
  have b := (w r.reverse x ⟨_,reflect_spot pal e⟩).2
  exact parity_of_equal ((a 0 (List.length_pos_iff.mpr ne)).trans
    (b 0 (List.length_pos_iff.mpr ne)).symm)

theorem Walk.parities {p g pos} (w : Walk p g pos) (pal : p.reverse=p)
    (x : ℕ) (hx : x ∈ p) :
    (g x).length=0 ∨ (g x).length%2=overall p g pos%2 := by
  obtain ⟨l,r,e⟩ := some_spot hx
  by_cases ne : g x=[]
  · simp [ne]
  have a := w.constant pal e ne
  have b := w.mirror pal e
  omega

theorem Walk.uniform {p g pos} (w : Walk p g pos) (ev : EvenBlocks g p)
    {l : Pattern} {x : ℕ} (v : Spot p l x) :
    pos l%2=pos []%2 := by
  obtain ⟨r,e⟩ := v
  have le : EvenBlocks g l := fun y hy => ev y (by rw [e];exact List.mem_append_left _ hy)
  rw [(w.reach _ _ e).1]
  have := le.total
  omega

def window (a b : ℕ) : Block := List.ofFn fun t : Fin (b-a) => seq (a+t)

theorem window_length (a b : ℕ) : (window a b).length=b-a := List.length_ofFn

theorem win_eq {a b c d : ℕ} (h : b-a=d-c)
    (same : ∀ j, j < b-a → seq (a+j)=seq (c+j)) : window a b=window c d := by
  apply List.ext_getElem
  · simpa only [window_length] using h
  intro j hj hj'
  have r : Reads seq a (window a b) := Reads.window _ _ _
  have t : Reads seq c (window c d) := Reads.window _ _ _
  have lt : j < b-a := by rwa [window_length] at hj
  exact (r _ hj).symm.trans ((same j lt).trans (t _ hj'))

theorem window_walk {p : Pattern} (D : Pattern → ℕ)
    (ordered : ∀ l x, Spot p l x → D l ≤ D (l++[x]))
    (same : ∀ l x m, Spot p l x → Spot p m x →
      window (D l) (D (l++[x]))=window (D m) (D (m++[x]))) :
    ∃ g, Walk p g D := by
  obtain ⟨g,h⟩ := assign_at (fun l x => window (D l) (D (l++[x]))) same
  refine ⟨g,?_⟩
  intro l x v
  rw [h l x v]
  exact ⟨by rw [window_length,Nat.add_sub_of_le (ordered l x v)],Reads.window _ _ _⟩

theorem filtered_image {p : Pattern} {g : ℕ → Block} {keep : ℕ → Bool}
    (valid : ∀ x ∈ p, keep x=false → g x=[]) :
    (p.filter keep).flatMap g=p.flatMap g := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have t := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    cases e : keep x
    · simp [e,t,valid x (by simp) e]
    · simp [e,t]

theorem use_odd {p g pos} {keep : ℕ → Bool} (pal : p.reverse=p)
    (lift : Liftable p keep) (w : Walk p g pos)
    (valid : ∀ x ∈ p, if keep x then (g x).length%2=1 else (g x).length=0) :
    Inside p := by
  have eq : (p.filter keep).flatMap g=p.flatMap g := by
    apply filtered_image
    intro x hx he
    have h := valid x hx
    rw [if_neg (by simp [he])] at h
    exact List.length_eq_zero_iff.mp h
  apply lift
  apply odd_descent _ _ g (pos [])
  · rw [← List.filter_reverse,pal]
  · intro x hx
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hx
    simpa only [if_pos hk] using valid x hm
  · rw [eq]
    exact w.whole
  · exact le_rfl

end BinaryMarkers

/- A smaller occurrence with two types of empty blocks. A position j on
this grid represents the three possible cuts 4j-1, 4j, 4j+1. -/
namespace BinaryMarkers
open TernaryMarkers

def front (i : ℕ) := (i + sig i)%2
def back (i : ℕ) := sig (i-1)%2

theorem front_lt (i : ℕ) : front i < 2 := Nat.mod_lt _ (by decide)
theorem back_lt (i : ℕ) : back i < 2 := Nat.mod_lt _ (by decide)

/-- Kinds 0, 1, 2 and 3 stand for a short, an inward block, a middle
block and an outward block. Only kinds 0 and 3 can have zero length. -/
def Route (k t a b i j : ℕ) : Prop :=
  t<2 ∧ (
    (k=0 ∧ i=j ∧
       ((a=3 ∧ b=0 ∧ 0 < i ∧ back i=t ∧ front i≠t) ∨ (a=0 ∧ b=1 ∧ front i=t))) ∨
    (k=1 ∧ a=1 ∧ b=3 ∧ i<j ∧ front i=t ∧ back j=t) ∨
    (k=2 ∧ a=0 ∧ b=0 ∧ i<j ∧ front i=t ∧ front j≠t) ∨
    (k=3 ∧ a=3 ∧ b=1 ∧ 0 < i ∧ i≤j ∧ back i=t ∧ front j=t))

structure Chart (p : Pattern) where
  kind : ℕ → ℕ
  toneOf : ℕ → ℕ
  tag : Pattern → ℕ
  pos : Pattern → ℕ
  g : ℕ → Block
  walk : Walk p g pos
  route : ∀ l x, Spot p l x →
    Route (kind x) (toneOf x) (tag l) (tag (l++[x])) (pos l) (pos (l++[x]))
  dual : ∀ l x r, p=l++x::r → kind x=0 → tag l+tag r.reverse=3

def paintA (a i : ℕ) := if a=3 then back i else if a=1 then 1-front i else front i
def paintB (a i : ℕ) := if a=3 then 1 else if a=1 then 0 else front i
def paintC (a i : ℕ) := if a=3 then back i else 1-front i

def keepB (k t : ℕ) := decide (k≠0 ∨ t≠0)
def keepC (k : ℕ) := decide (k≠0)

theorem route_ink {k t a b i j : ℕ} (h : Route k t a b i j) :
    (paintA a i = (if k=1 then 1-t else t) ∧ paintA a i + paintA b j=1) ∧
    (paintB a i = (if k=1 then 0 else if k=3 then 1 else t) ∨ keepB k t=false) ∧
    (if keepB k t then paintB a i + paintB b j=1 else paintB a i=paintB b j) ∧
    (paintC a i = (if k=3 then t else 1-t) ∨ keepC k=false) ∧
    (if keepC k then paintC a i + paintC b j=1 else paintC a i=paintC b j) := by
  have h₁ := front_lt i
  have h₂ := front_lt j
  rcases h with ⟨ht,(⟨rfl,rfl,⟨rfl,rfl,hp,he,hn⟩|⟨rfl,rfl,he⟩⟩ |
    ⟨rfl,rfl,rfl,_,he,hn⟩ | ⟨rfl,rfl,rfl,_,he,hn⟩ | ⟨rfl,rfl,rfl,_,_,he,hn⟩)⟩
  all_goals (simp [paintA,paintB,paintC,keepB,keepC]; try split_ifs) <;> omega

namespace Chart

variable {p : Pattern} (f : Chart p)

def firstPass (x : ℕ) := keepB (f.kind x) (f.toneOf x)
def longOnly (x : ℕ) := keepC (f.kind x)

theorem tintA : Tints p (fun _ => true) (fun l => paintA (f.tag l) (f.pos l)) := by
  constructor
  · intro l x v
    exact (route_ink (f.route l x v)).1.2
  · intro l x m u v _
    exact (route_ink (f.route l x u)).1.1.trans (route_ink (f.route m x v)).1.1.symm

theorem tintB : Tints p f.firstPass (fun l => paintB (f.tag l) (f.pos l)) := by
  constructor
  · intro l x v
    exact (route_ink (f.route l x v)).2.2.1
  · intro l x m u v hk
    have no : keepB (f.kind x) (f.toneOf x) ≠ false := by
      change f.firstPass x ≠ false
      simp [hk]
    exact ((route_ink (f.route l x u)).2.1.resolve_right no).trans
      ((route_ink (f.route m x v)).2.1.resolve_right no).symm

theorem tintC : Tints p f.longOnly (fun l => paintC (f.tag l) (f.pos l)) := by
  constructor
  · intro l x v
    exact (route_ink (f.route l x v)).2.2.2.2
  · intro l x m u v hk
    have no : keepC (f.kind x) ≠ false := by
      change f.longOnly x ≠ false
      simp [hk]
    exact ((route_ink (f.route l x u)).2.2.2.1.resolve_right no).trans
      ((route_ink (f.route m x v)).2.2.2.1.resolve_right no).symm

theorem erase_shorts : Liftable p f.longOnly := by
  have init : Liftable p (fun _ => true) := by simp [Liftable]
  have first : Liftable p f.firstPass := by
    apply init.more f.tintA _ 0 (by simp)
    intro l x v _ h
    simp [firstPass,keepB] at h
    rw [(route_ink (f.route _ _ v)).1.1]
    simp [h]
  apply first.more f.tintB _ 1
  · intro x h
    simp [firstPass,keepB,longOnly,keepC] at h ⊢
    exact Or.inl h
  intro l x v h g
  have no : keepB (f.kind x) (f.toneOf x) ≠ false := by
    change f.firstPass x ≠ false
    simp [h]
  rw [((route_ink (f.route l x v)).2.1.resolve_right no)]
  have := (f.route l x v).1
  simp [firstPass,keepB,longOnly,keepC] at h g
  split_ifs <;> omega

end Chart
end BinaryMarkers

/- Reading from the grid of four parent positions. -/
namespace BinaryMarkers
open TernaryMarkers

theorem sig_pair_even (j : ℕ) : sig (2*j)%2=front j := by
  have t := low j
  simp only [seq] at t
  unfold front
  omega

theorem sig_pair_odd (j : ℕ) : sig (2*j+1)%2=sig j%2 := by
  have t := high j
  simp only [seq] at t
  omega

theorem front_even (j : ℕ) : front (2*j)=front j := by
  have t := sig_pair_even j
  unfold front at t ⊢
  omega

theorem back_even (j : ℕ) (pos : 0 < j) : back (2*j)=back j := by
  unfold back
  rw [show 2*j-1=2*(j-1)+1 by omega,sig_pair_odd]

theorem front_odd (j : ℕ) : front (2*j+1)=1-sig j%2 := by
  have t := sig_pair_odd j
  unfold front
  omega

theorem back_odd (j : ℕ) : back (2*j+1)=front j := by
  rw [back,Nat.add_sub_cancel,sig_pair_even]

def snap (a : ℕ) := (a+1)/4

theorem signal_zero {a : ℕ} (h : a%4=0) : sig a%2=front (snap a) := by
  have t := sig_pair_even (2*snap a)
  rw [front_even,show 2*(2*snap a)=a by unfold snap;omega] at t
  exact t

theorem signal_one {a : ℕ} (h : a%4=1) : sig a%2=front (snap a) := by
  have t := sig_pair_odd (2*snap a)
  rw [sig_pair_even,show 2*(2*snap a)+1=a by unfold snap;omega] at t
  exact t

theorem signal_three {a : ℕ} (h : a%4=3) : sig a%2=back (snap a) := by
  have t := sig_pair_odd (2*(snap a-1)+1)
  rw [show 2*(2*(snap a-1)+1)+1=a by unfold snap;omega,sig_pair_odd] at t
  exact t

theorem grid_decode (j : ℕ) :
    pair (seq (4*j+1)) (seq (4*j+3)) = seq j := by
  have a := signal_one (a:=4*j+1) (by omega)
  have b := signal_three (a:=4*j+3) (by omega)
  rw [show snap (4*j+1)=j by unfold snap;omega,front] at a
  rw [show snap (4*j+3)=j+1 by unfold snap;omega,back,Nat.add_sub_cancel] at b
  apply Fin.ext
  simp only [pair,seq]
  omega

theorem same_grid {a b m : ℕ} (ha : a%4≠2) (e : a%4=b%4)
    (last : (a+m)%4≠2)
    (same : ∀ j ≤ m, seq (a+j)=seq (b+j)) :
    window (snap a) (snap (a+m)) = window (snap b) (snap (b+m)) := by
  apply win_eq (by unfold snap;omega)
  intro j hj
  rw [← grid_decode (snap a+j),← grid_decode (snap b+j)]
  have eq (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 3) :
      seq (4*(snap a+j)+t)=seq (4*(snap b+j)+t) := by
    unfold snap at hj ⊢
    have r := same (4*((a+1)/4+j)+t-a) (by omega)
    rwa [show a+(4*((a+1)/4+j)+t-a)=4*((a+1)/4+j)+t by omega,
      show b+(4*((a+1)/4+j)+t-a)=4*((b+1)/4+j)+t by omega] at r
  rw [eq 1 (by decide) (by decide),eq 3 (by decide) (by decide)]

def groupIndex (a m : ℕ) := if m=1 then 0 else if a%4=0 then 2 else a%4

theorem grid_route (a m t : ℕ) (ne : 0 < m) (ht : t=sig a%2) (res : a%4≠2)
    (shade1 : (sig a+(a+m)+sig (a+m))%2=1)
    (shape : m=1 ∧ (a%4=0 ∨ a%4=3) ∨ 2 ≤ m ∧ (2*a+m)%4=0) :
    Route (groupIndex a m) t (a%4) ((a+m)%4) (snap a) (snap (a+m)) := by
  refine ⟨by omega,?_⟩
  rcases shape with ⟨rfl,h|h⟩ | ⟨big,rel⟩
  · have v := signal_zero h
    have e : snap a=snap (a+1) := by unfold snap;omega
    exact Or.inl ⟨by simp [groupIndex],e,Or.inr ⟨h,by omega,by omega⟩⟩
  · have u := signal_three h
    have v := signal_zero (a:=a+1) (by omega)
    have e : snap a=snap (a+1) := by unfold snap;omega
    rw [← e] at v
    exact Or.inl ⟨by simp [groupIndex],e,
      Or.inl ⟨h,by omega,by unfold snap;omega,by omega,by omega⟩⟩
  · rcases (show a%4=0 ∨ a%4=1 ∨ a%4=3 by omega) with h|h|h
    · have u := signal_zero h
      have v := signal_zero (a:=a+m) (by omega)
      exact Or.inr <| Or.inr <| Or.inl
        ⟨by simp [groupIndex,h,show m≠1 by omega],h,by omega,by unfold snap;omega,by omega,by omega⟩
    · have u := signal_one h
      have v := signal_three (a:=a+m) (by omega)
      exact Or.inr <| Or.inl
        ⟨by simp [groupIndex,h,show m≠1 by omega],h,by omega,by unfold snap;omega,by omega,by omega⟩
    · have u := signal_three h
      have v := signal_one (a:=a+m) (by omega)
      exact Or.inr <| Or.inr <| Or.inr
        ⟨by simp [groupIndex,h,show m≠1 by omega],h,by omega,by unfold snap;omega,
          by unfold snap;omega,by omega,by omega⟩

end BinaryMarkers

/- A normalized shifted occurrence and its rescaled cuts. -/
namespace BinaryMarkers
open TernaryMarkers

structure Layout (p : Pattern) where
  f : ℕ → Block
  s : ℕ
  pal : p.reverse=p
  ne : Nonerasing p f
  ev : EvenBlocks f p
  rr : Reads seq (2*s+1) (p.flatMap f)
  mode : total p f s%4=0
  shades : ∀ x ∈ p, shade (f x)=1
  short : ∃ x ∈ p, (f x).length=2

namespace Layout
variable {p : Pattern} (d : Layout p)

def loc (l : Pattern) := d.s + (l.flatMap d.f).length/2
def size (x : ℕ) := (d.f x).length/2

theorem site {l x} (v : Spot p l x) : Visit p d.f d.s x l.length (d.loc l) := by
  obtain ⟨r,e⟩ := v
  exact ⟨l,r,e,rfl,rfl⟩

theorem length_at {l x} (v : Spot p l x) :
    1 ≤ d.size x ∧ (d.f x).length=2*d.size x :=
  positive_half (d.ne x v.mem) (d.ev x v.mem)

theorem next {l x} (v : Spot p l x) : d.loc (l++[x])=d.loc l+d.size x := by
  have le : EvenBlocks d.f l := by
    obtain ⟨r,e⟩ := v
    intro y hy
    exact d.ev y (by rw [e];exact List.mem_append_left _ hy)
  have := le.total
  unfold loc size
  rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
  omega

theorem read_at {l x} (v : Spot p l x) : Reads seq (2*d.loc l+1) (d.f x) := by
  obtain ⟨_,r,_,_⟩ := at_site (d.site v) d.pal d.ev d.rr
  exact r

theorem shape {l x} (v : Spot p l x) :
    d.size x=1 ∧ (d.loc l%4=0 ∨ d.loc l%4=3) ∨
    2 ≤ d.size x ∧ (2*d.loc l+d.size x)%4=0 := by
  obtain ⟨pos,len⟩ := d.length_at v
  by_cases h : 2 ≤ d.size x
  · exact Or.inr ⟨h,(reflect (d.site v) d.pal d.ev d.rr h).trans d.mode⟩
  · have t := short_bad (d.site v) d.pal d.ev d.rr (by omega) 1 (by rw [d.mode]) (d.shades _ v.mem)
    exact Or.inl ⟨by omega,t⟩

theorem no_two {l x} (v : Spot p l x) : d.loc l%4≠2 := by
  have eq (a : Pattern) (y : ℕ) (h : Spot p a y) :
      (d.loc a%4=2 ↔ d.loc (a++[y])%4=2) := by
    have t := d.shape h
    rw [d.next h]
    omega
  have prop (a : Pattern) (y : ℕ) (h : Spot p a y) : d.loc a%4=2 ↔ d.loc []%4=2 := by
    obtain ⟨r,e⟩ := h
    exact prefix_induction (p:=p) (fun b => d.loc b%4=2 ↔ d.loc []%4=2)
      Iff.rfl (fun b z u ih => (eq b z u).symm.trans ih) a _ e
  obtain ⟨y,hy,h2⟩ := d.short
  obtain ⟨a,h⟩ := some_spot hy
  have link := (prop l x v).trans (prop a y h).symm
  have s := d.shape h
  have len := (d.length_at h).2
  omega

theorem no_last {l x} (v : Spot p l x) : (d.loc l+d.size x)%4≠2 := by
  have t := d.no_two v
  have q := d.shape v
  omega

theorem common {l x m} (v : Spot p l x) (u : Spot p m x) (long : 2 ≤ d.size x) :
    d.loc l%4=d.loc m%4 :=
  long_shift long (d.length_at v).2 (d.read_at v) (d.read_at u)

theorem common_kind {l x m} (v : Spot p l x) (u : Spot p m x) :
    groupIndex (d.loc l) (d.size x) = groupIndex (d.loc m) (d.size x) := by
  by_cases h : 2 ≤ d.size x
  · simp only [groupIndex,d.common v u h]
  · have t := (d.length_at v).1
    simp [groupIndex,show d.size x=1 by omega]

theorem common_grid {l x m} (v : Spot p l x) (u : Spot p m x) :
    window (snap (d.loc l)) (snap (d.loc (l++[x]))) =
      window (snap (d.loc m)) (snap (d.loc (m++[x]))) := by
  rw [d.next v,d.next u]
  by_cases h : 2 ≤ d.size x
  · have sp := d.common v u h
    exact same_grid (d.no_two v) sp (d.no_last v)
      (span_eq (d.length_at v).1 (d.length_at v).2 (d.read_at v) (d.read_at u) (by omega))
  have s₁ := d.shape v
  have s₂ := d.shape u
  apply win_eq
  · unfold snap
    omega
  · intro j hj
    unfold snap at hj
    omega

theorem mark_at {l x} (v : Spot p l x) :
    Route (groupIndex (d.loc l) (d.size x)) (leading (d.f x)) (d.loc l%4)
      (d.loc (l++[x])%4) (snap (d.loc l)) (snap (d.loc (l++[x]))) := by
  obtain ⟨pos,len⟩ := d.length_at v
  have r := d.read_at v
  have leading_eq : leading (d.f x)=sig (d.loc l)%2 := by
    rw [leading,read_first r (d.ne _ v.mem),high]
    omega
  have h := (edge_value r len pos).symm.trans (d.shades x v.mem)
  rw [d.next v]
  exact grid_route _ _ _ pos leading_eq (d.no_two v) h (d.shape v)

end Layout
end BinaryMarkers

/- A projected factor of strictly smaller total length. -/
namespace BinaryMarkers
open TernaryMarkers

namespace Layout
variable {p : Pattern} (d : Layout p)

theorem swap_short {l r : Pattern} {x : ℕ} (e : p=l++x::r)
    (h : groupIndex (d.loc l) (d.size x)=0) : d.loc l%4+d.loc r.reverse%4=3 := by
  have v : Spot p l x := ⟨r,e⟩
  have u : Spot p r.reverse x := ⟨_,reflect_spot d.pal e⟩
  have tiny : d.size x=1 := by
    unfold groupIndex at h
    split_ifs at h <;> omega
  have a := d.shape v
  have b := d.shape u
  have evl : EvenBlocks d.f l := fun y hy => d.ev y (by rw [e];exact List.mem_append_left _ hy)
  have evr : EvenBlocks d.f r := fun y hy => d.ev y (by
    rw [e];exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have le := evl.total
  have re := evr.total
  have len := (d.length_at v).2
  have total_eq : d.loc l+d.loc r.reverse+d.size x=total p d.f d.s := by
    unfold loc total
    rw [reverse_len]
    have he : (p.flatMap d.f).length =
        (l.flatMap d.f).length+((d.f x).length+(r.flatMap d.f).length) := by
      have eq := congrArg (fun z => (List.flatMap d.f z).length) e
      simpa only [List.flatMap_append,List.flatMap_cons,List.length_append] using eq
    omega
  have := d.mode
  omega

theorem to_chart : ∃ c : Chart p, (p.flatMap c.g).length < (p.flatMap d.f).length := by
  let pos := fun l => snap (d.loc l)
  obtain ⟨kind,k⟩ := assign_at (p:=p) (fun l x => groupIndex (d.loc l) (d.size x))
    (fun _ _ _ v u => d.common_kind v u)
  obtain ⟨g,w⟩ := window_walk (p:=p) pos (by
    intro l x v
    unfold pos
    rw [d.next v]
    unfold snap
    omega) (fun _ _ _ v u => d.common_grid v u)
  have h : ∀ l x, Spot p l x → Route (kind x) (leading (d.f x))
      (d.loc l%4) (d.loc (l++[x])%4) (pos l) (pos (l++[x])) := by
    intro l x v
    rw [k l x v]
    exact d.mark_at v
  have mir : ∀ l x r, p=l++x::r → kind x=0 → d.loc l%4+d.loc r.reverse%4=3 := by
    intro l x r e zero
    rw [k l x ⟨r,e⟩] at zero
    exact d.swap_short e zero
  refine ⟨⟨kind,fun x => leading (d.f x),fun l => d.loc l%4,pos,g,w,h,mir⟩,?_⟩
  change (p.flatMap g).length < (p.flatMap d.f).length
  obtain ⟨x,hx,_⟩ := d.short
  have hp := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
  have low := lower_length p d.f d.ne
  have total := (w.reach p [] (by simp)).1
  unfold pos snap loc at total
  simp only [List.flatMap_nil,List.length_nil] at total
  omega

end Layout
end BinaryMarkers

/- Positive blocks, zero outward blocks, and smaller instances. -/
namespace BinaryMarkers
open TernaryMarkers

def Below (N : ℕ) : Prop :=
  ∀ p : Pattern, ∀ f : ℕ → Block, ∀ i : ℕ, p.reverse=p → Sep p →
    Nonerasing p f → Reads seq i (p.flatMap f) → (p.flatMap f).length < N → Inside p

theorem use_smaller {N : ℕ} {p : Pattern} {g pos} {keep : ℕ → Bool}
    (ih : Below N) (pal : p.reverse=p) (sep : Sep (p.filter keep))
    (lift : Liftable p keep) (w : Walk p g pos)
    (valid : ∀ x ∈ p, keep x=true ↔ g x≠[]) (lt : (p.flatMap g).length < N) :
    Inside p := by
  have eq : (p.filter keep).flatMap g=p.flatMap g := by
    apply filtered_image
    intro x hx he
    by_contra hn
    have t := (valid x hx).mpr hn
    simp [t] at he
  apply lift
  apply ih _ g (pos []) _ sep
  · intro x hx
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hx
    exact (valid _ hm).mp hk
  · rw [eq]
    exact w.whole
  · rwa [eq]
  · rw [← List.filter_reverse,pal]

namespace Chart
variable {p : Pattern} (f : Chart p)

def live (x : ℕ) := !(f.g x).isEmpty
def Blank (x : ℕ) := f.kind x=3 ∧ (f.g x).length=0

theorem live_iff (x : ℕ) : f.live x=true ↔ f.g x≠[] := by simp [live]

theorem basic {x} (hx : x ∈ p) :
    (f.kind x=0 → (f.g x).length=0) ∧
    ((f.g x).length=0 → f.kind x=0 ∨ f.kind x=3) ∧ f.toneOf x<2 := by
  obtain ⟨l,v⟩ := some_spot hx
  have h := f.route l x v
  have t := (f.walk _ _ v).1
  unfold Route at h
  omega

theorem live_sub {x} (hx : x ∈ p) (he : f.live x=true) : f.longOnly x=true := by
  have ne := List.length_pos_iff.mpr ((f.live_iff x).mp he)
  have t := (f.basic hx).1
  simp [longOnly,keepC]
  omega

theorem empty_long {x} (hx : x ∈ p) (h : f.longOnly x=true) (g : f.live x=false) :
    f.Blank x := by
  have e : f.g x=[] := by simpa [live] using g
  have a : (f.g x).length=0 := by simp [e]
  have b := (f.basic hx).2.1 a
  simp [longOnly,keepC] at h
  exact ⟨b.resolve_left h,a⟩

theorem blank_data {l x} (v : Spot p l x) (h : f.Blank x) :
    f.tag l=3 ∧ f.tag (l++[x])=1 ∧ 0 < f.pos l ∧
      back (f.pos l)=f.toneOf x ∧ front (f.pos l)=f.toneOf x := by
  have t := (f.walk l x v).1
  rw [h.2,Nat.add_zero] at t
  have r := f.route l x v
  rw [t] at r
  unfold Route at r
  have := h.1
  omega

theorem blank_ink {l x} (v : Spot p l x) (h : f.Blank x) :
    paintC (f.tag l) (f.pos l)=f.toneOf x := by
  have data := f.blank_data v h
  rw [paintC,if_pos data.1]
  exact data.2.2.2.1

theorem to_live (z : ℕ) (same : ∀ x ∈ p, f.Blank x → f.toneOf x=z) :
    Liftable p f.live := by
  let pick (x : ℕ) := f.longOnly x && f.live x
  have eq : p.filter f.live=p.filter pick := by
    apply List.filter_congr
    intro x hx
    unfold pick
    cases h : f.live x
    · simp
    · simp [f.live_sub hx h]
  have next : Liftable p pick := by
    apply f.erase_shorts.more f.tintC _ z
    · intro x hx
      exact (Bool.and_eq_true _ _ |>.mp hx).1
    intro l x v h g
    have b := f.empty_long v.mem h (by simpa [pick,h] using g)
    exact (f.blank_ink v b).trans (same _ v.mem b)
  intro inside
  rw [eq] at inside
  exact next inside

theorem no_blank {N : ℕ} (ih : Below N) (pal : p.reverse=p)
    (lt : (p.flatMap f.g).length < N)
    (none : ∀ x ∈ p, ¬ f.Blank x) : Inside p := by
  refine use_smaller ih pal f.tintC.separated f.erase_shorts f.walk ?_ lt
  intro x hx
  rw [← f.live_iff]
  constructor
  · intro h
    cases a : f.live x
    · exact (none x hx (f.empty_long hx h a)).elim
    · rfl
  · exact f.live_sub hx

theorem inward_exists (pal : p.reverse=p) (len : 1 < p.length)
    (has : ∃ x ∈ p, f.Blank x) : ∃ x ∈ p, f.kind x=1 := by
  have enough {l r x} (e : p=l++x::r) (b : f.Blank x) (nonempty : l ≠ []) :
      ∃ y ∈ p, f.kind y=1 := by
    have hl := (f.blank_data (l:=l) ⟨_,e⟩ b).1
    cases l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton a y =>
      rw [List.append_assoc] at e
      have v : Spot p a y := ⟨x::r,e⟩
      have h := f.route a y v
      unfold Route at h
      exact ⟨y,v.mem,by omega⟩
  obtain ⟨x,hx,b⟩ := has
  obtain ⟨l,r,e⟩ := some_spot hx
  by_cases h : l=[]
  · apply enough (reflect_spot pal e) b
    intro bad
    have rr : r=[] := by simpa using bad
    simp [e,h,rr] at len
  · exact enough e b h

end Chart
end BinaryMarkers

/- When positive projections have odd length, all zero outward
blocks share the same label, and can be erased together. -/
namespace BinaryMarkers
open TernaryMarkers

theorem gate_everywhere {p g pos} (w : Walk p g pos) (pal : p.reverse=p)
    {J : ℕ} (defJ : J=overall p g pos) (odd : J%2=1) {l x}
    (v : Spot p l x) :
    gate J (pos l) (J-pos l)=gate J (pos []) (J-pos []) := by
  obtain ⟨r,e⟩ := v
  apply prefix_induction (p:=p)
    (fun a => gate J (pos a) (J-pos a)=gate J (pos []) (J-pos [])) rfl _ l _ e
  intro a y u ih
  obtain ⟨step,read⟩ := w a y u
  have len := w.parities pal y u.mem
  rcases len with empty|h
  · rwa [step,empty,Nat.add_zero]
  obtain ⟨b,hb⟩ := u
  have alt := (w b.reverse y ⟨_,reflect_spot pal hb⟩).2
  have key := w.mirror pal hb
  have ho : (g y).length%2=1 := by omega
  have eq := mirror_gate (C:=J) read alt ho (by omega)
  rw [step,show J-(pos a+(g y).length)=pos b.reverse by omega,← eq]
  rwa [show J-pos a=pos b.reverse+(g y).length by omega] at ih

def gate_label (J : ℕ) (t : Tile) :=
  if J%4=1 then 1-t.val%2 else t.val%2

theorem side_label {J i : ℕ} (hi : i%2=1) {t : ℕ} (h : back i=t) (g : front i=t) :
    gate_label J (side J i)=t := by
  unfold gate_label side
  unfold back at h
  unfold front at g
  split_ifs <;> simp only [seq] <;> omega

namespace Chart
variable {p : Pattern} (f : Chart p)

theorem blank_label (pal : p.reverse=p)
    {J : ℕ} (defJ : J=overall p f.g f.pos) (odd : J%2=1)
    (x : ℕ) (hx : x ∈ p) (b : f.Blank x) :
    f.toneOf x=gate_label J (gate J (f.pos []) (J-f.pos [])) := by
  obtain ⟨l,v⟩ := some_spot hx
  rw [← gate_everywhere f.walk pal defJ odd v,gate]
  obtain ⟨_,_,_,h₁,h₂⟩ := f.blank_data v b
  obtain ⟨r,e⟩ := v
  have hit := f.walk.mirror pal e
  have hz := b.2
  split
  · exact (side_label (by assumption) h₁ h₂).symm
  · rw [show J-f.pos l=f.pos r.reverse by omega]
    obtain ⟨_,_,_,t₁,t₂⟩ := f.blank_data (l:=r.reverse) ⟨_,reflect_spot pal e⟩ b
    exact (side_label (by omega) t₁ t₂).symm

theorem odd_projection (pal : p.reverse=p) (odd : overall p f.g f.pos%2=1) :
    Inside p := by
  have lift := f.to_live _ (f.blank_label pal rfl odd)
  apply use_odd pal lift f.walk
  intro x hx
  have h := f.walk.parities pal x hx
  have valid := f.live_iff x
  rw [List.ne_nil_iff_length_pos] at valid
  split
  · rename_i b
    have := valid.mp b
    omega
  · rename_i b
    have := mt valid.mpr b
    omega

end Chart
end BinaryMarkers

/- Aligned even projections give a smaller chart of the same kind. -/
namespace BinaryMarkers
open TernaryMarkers

theorem route_down {k t a b i j : ℕ} (h : Route k t a b (2*i) (2*j)) :
    Route k t a b i j := by
  have be (n) : back (2*n)=back n := by
    by_cases z : n=0
    · rw [z]
    exact back_even n (by omega)
  unfold Route at h ⊢
  rw [front_even,front_even,be,be,
    show 2*i=2*j ↔ i=j by omega,show 0 < 2*i ↔ 0 < i by omega,
    show 2*i < 2*j ↔ i < j by omega,show 2*i ≤ 2*j ↔ i ≤ j by omega] at h
  exact h

namespace Chart
variable {p : Pattern} (f : Chart p)

theorem even_of_total (pal : p.reverse=p) (e : overall p f.g f.pos%2=0) :
    EvenBlocks f.g p := by
  intro x hx
  have t := f.walk.parities pal x hx
  omega

theorem reduce_chart (ev : EvenBlocks f.g p) (first : f.pos []%2=0)
    (pos : 0 < (p.flatMap f.g).length) :
    ∃ u : Chart p, (p.flatMap u.g).length < (p.flatMap f.g).length := by
  let d := fun l => f.pos l/2
  let h := fun x => halve (f.g x)
  have both (l x) (v : Spot p l x) :
      f.pos l=2*d l ∧ f.pos (l++[x])=2*d (l++[x]) := by
    have a := f.walk.uniform ev v
    have b := ev x v.mem
    have c := (f.walk _ _ v).1
    unfold d
    omega
  have w : Walk p h d := by
    intro l x v
    obtain ⟨len,read⟩ := f.walk l x v
    obtain ⟨ha,hb⟩ := both _ _ v
    constructor
    · unfold h
      rw [half_len]
      omega
    · apply read_down
      rwa [← ha]
  have rt (l x) (v : Spot p l x) :
      Route (f.kind x) (f.toneOf x) (f.tag l) (f.tag (l++[x])) (d l) (d (l++[x])) := by
    obtain ⟨ha,hb⟩ := both _ _ v
    apply route_down
    rw [← ha,← hb]
    exact f.route l x v
  refine ⟨⟨f.kind,f.toneOf,f.tag,d,h,w,rt,f.dual⟩,?_⟩
  change (p.flatMap fun x => halve (f.g x)).length < (p.flatMap f.g).length
  rw [← halve_even p f.g ev,half_len]
  omega

theorem positive_projection (pal : p.reverse=p) (len : 1 < p.length)
    (has : ∃ x ∈ p, f.Blank x) : 0 < (p.flatMap f.g).length := by
  obtain ⟨x,hx,kind⟩ := f.inward_exists pal len has
  have t := (f.basic hx).2.1
  apply List.length_pos_iff.mpr
  intro h
  have z := List.length_eq_zero_iff.mpr (List.flatMap_eq_nil_iff.mp h x hx)
  omega

end Chart
end BinaryMarkers

/- Coordinates of the second shifted occurrence. -/
namespace BinaryMarkers
open TernaryMarkers

namespace Chart
variable {p : Pattern} (f : Chart p)

def idx (l : Pattern) := f.pos l/2
def span (x : ℕ) := (f.g x).length/2
def axis := total p f.g (f.idx [])

end Chart

structure Tilt {p : Pattern} (f : Chart p) : Prop where
  pal : p.reverse=p
  len : 1 < p.length
  has : ∃ x ∈ p, f.Blank x
  ev : EvenBlocks f.g p
  odd : f.pos []%2=1

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem at_cut (w : Tilt f) {l x} (v : Spot p l x) : f.pos l=2*f.idx l+1 := by
  have t := f.walk.uniform w.ev v
  have e := w.odd
  unfold Chart.idx
  omega

theorem block_size (w : Tilt f) {l x} (v : Spot p l x) : (f.g x).length=2*f.span x := by
  have e := w.ev x v.mem
  unfold Chart.span
  omega

theorem advance (w : Tilt f) {l x} (v : Spot p l x) :
    f.idx (l++[x])=f.idx l+f.span x ∧ f.pos (l++[x])=2*f.idx (l++[x])+1 := by
  have e := (f.walk _ _ v).1
  have a := w.at_cut v
  have b := w.block_size v
  unfold Chart.idx at *
  omega

theorem read (w : Tilt f) {l x} (v : Spot p l x) : Reads seq (2*f.idx l+1) (f.g x) := by
  rw [← w.at_cut v]
  exact (f.walk l x v).2

theorem mirror (w : Tilt f) {l r : Pattern} {x : ℕ} (e : p=l++x::r) :
    f.idx l+f.idx r.reverse+f.span x=f.axis := by
  have u := f.walk.mirror w.pal e
  have hl := w.at_cut (l:=l) (x:=x) ⟨r,e⟩
  have hr := w.at_cut (l:=r.reverse) (x:=x) ⟨_,reflect_spot w.pal e⟩
  have ex := w.block_size (l:=l) (x:=x) ⟨r,e⟩
  have st : f.pos []=2*f.idx []+1 := by have := w.odd;unfold Chart.idx;omega
  unfold overall at u
  unfold Chart.axis total
  omega

theorem at_route (w : Tilt f) {l x} (v : Spot p l x) :
    Route (f.kind x) (f.toneOf x) (f.tag l) (f.tag (l++[x]))
      (2*f.idx l+1) (2*f.idx (l++[x])+1) := by
  rw [← w.at_cut v,← (w.advance v).2]
  exact f.route _ _ v

theorem blank_index (w : Tilt f) {l x} (v : Spot p l x) (h : f.Blank x) :
    f.idx l%2=1 := by
  obtain ⟨_,_,_,a,b⟩ := f.blank_data v h
  rw [w.at_cut v,back_odd,front] at a
  rw [w.at_cut v,front_odd] at b
  omega

theorem even (w : Tilt f) : f.axis%2=0 := by
  obtain ⟨x,hx,b⟩ := w.has
  obtain ⟨l,r,e⟩ := some_spot hx
  have a := w.blank_index (l:=l) ⟨r,e⟩ b
  have c := w.blank_index (l:=r.reverse) ⟨_,reflect_spot w.pal e⟩ b
  have z : f.span x=0 := by rw [Chart.span,b.2]
  have m := w.mirror e
  omega

theorem long_start (w : Tilt f) {l x r} (a : Spot p l x) (b : Spot p r x) (big : 2 ≤ f.span x) :
    f.idx l%4=f.idx r%4 := long_shift big (w.block_size a) (w.read a) (w.read b)

theorem long_rule (w : Tilt f) {l x} (v : Spot p l x) (big : 2 ≤ f.span x) :
    (f.idx l+f.idx (l++[x]))%4=f.axis%4 := by
  have step := (w.advance v).1
  obtain ⟨r,e⟩ := v
  have rev := w.mirror e
  have t := w.long_start (l:=l) (x:=x) (r:=r.reverse) ⟨r,e⟩ ⟨_,reflect_spot w.pal e⟩ big
  omega

end Tilt
end BinaryMarkers

/- At this second shift a blank fixes the parity of the axis, and
an inward block fixes the common shade of the positive blocks. -/
namespace BinaryMarkers
open TernaryMarkers

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem value (w : Tilt f) {l x} (v : Spot p l x) (pos : 0 < f.span x) :
    shade (f.g x) =
      (sig (f.idx l)+f.idx (l++[x])+sig (f.idx (l++[x])))%2 := by
  rw [(w.advance v).1]
  exact edge_value (w.read v) (w.block_size v) pos

theorem inward_value (w : Tilt f) {l x} (v : Spot p l x) (k : f.kind x=1) :
    0 < f.span x ∧ shade (f.g x)=1 := by
  have r := w.at_route v
  rw [Route,k] at r
  simp only [front_odd,back_odd] at r
  unfold front at r
  have step := (w.advance v).1
  have z : 0 < f.span x := by omega
  refine ⟨z,?_⟩
  rw [w.value v z]
  omega

theorem all_shades (w : Tilt f) (x : ℕ) (hx : x ∈ p) (pos : 0 < f.span x) :
    shade (f.g x)=1 := by
  obtain ⟨y,hy,k⟩ := f.inward_exists w.pal w.len w.has
  obtain ⟨l,u⟩ := some_spot hy
  obtain ⟨py,vy⟩ := w.inward_value u k
  let q := p.filter f.live
  have mem (z : ℕ) (hz : z ∈ p) (h : 0 < f.span z) : z ∈ q := by
    apply List.mem_filter.mpr
    refine ⟨hz,(f.live_iff z).mpr (List.length_pos_iff.mp ?_)⟩
    unfold Chart.span at h
    omega
  have ne : Nonerasing q f.g := fun z hz => (f.live_iff z).mp (List.mem_filter.mp hz).2
  have ev : EvenBlocks f.g q := fun z hz => w.ev z (List.mem_filter.mp hz).1
  have rev : q.reverse=q := by
    unfold q
    rw [← List.filter_reverse,w.pal]
  have img : q.flatMap f.g=p.flatMap f.g := lose_empty p f.g
  have r : Reads seq (2*f.idx []+1) (q.flatMap f.g) := by
    have e : f.pos []=2*f.idx []+1 := by have := w.odd;unfold Chart.idx;omega
    rw [img,← e]
    exact f.walk.whole
  have tot : total q f.g (f.idx [])%2=0 := by
    unfold total
    rw [img]
    exact w.even
  exact (constant_endpoints rev ne ev r tot _ (mem x hx pos) _ (mem y hy py)).trans vy

theorem tiny_inward (w : Tilt f) {l x} (v : Spot p l x) (tiny : f.span x=1) :
    f.kind x=1 := by
  have same : ∀ a, Spot p a x → f.kind x=1 ∨ f.kind x=2 ∧ f.idx a%2=1 := by
    intro a u
    have r := w.at_route u
    have h := (w.advance u).1
    have eq := (w.value u (by omega)).symm.trans (w.all_shades x u.mem (by omega))
    unfold Route at r
    simp only [front_odd,back_odd] at r
    unfold front at r
    omega
  have t := same l v
  obtain ⟨r,e⟩ := v
  have h := same r.reverse ⟨_,reflect_spot w.pal e⟩
  have m := w.mirror e
  have := w.even
  omega

theorem tiny_rule (w : Tilt f) {l x} (v : Spot p l x) (tiny : f.span x=1) :
    f.idx l%4=0 ∨ (f.idx l+1)%4=f.axis%4 ∧ f.idx l%2=1 := by
  have rule : ∀ a, Spot p a x → f.idx a%2=0 → f.idx a%4=0 := by
    intro a u h
    exact short_even (w.read u) (by rw [w.block_size u,tiny])
      (w.all_shades x u.mem (by omega)) h
  have i := rule l v
  obtain ⟨r,e⟩ := v
  have j := rule r.reverse ⟨_,reflect_spot w.pal e⟩
  have h := w.mirror e
  have := w.even
  omega

theorem short_index (w : Tilt f) {l x} (v : Spot p l x) (short : f.kind x=0) :
    f.idx l%2=0 := by
  have rule : ∀ a, Spot p a x → f.tag a=3 → f.idx a%2=0 := by
    intro a u h
    have r := w.at_route u
    rw [Route,short,h] at r
    simp only [front_odd,back_odd] at r
    unfold front at r
    omega
  have a := rule l v
  have t := f.route _ _ v
  have z : f.span x=0 := by rw [Chart.span,(f.basic v.mem).1 short]
  obtain ⟨r,e⟩ := v
  have b := rule r.reverse ⟨_,reflect_spot w.pal e⟩
  have d := f.dual _ _ _ e short
  have h := w.mirror e
  have := w.even
  unfold Route at t
  omega

end Tilt
end BinaryMarkers

/- The complete local alternatives at the second shift. -/
namespace BinaryMarkers
open TernaryMarkers

def Across (a b i : ℕ) : Prop :=
  (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) ∨ (a=0 ∧ b=0 ∧ i%2=0)

def Arc (M k t m a b i j : ℕ) : Prop :=
  (k=0 ∧ m=0 ∧ i=j ∧ i%2=0) ∨
  (k=3 ∧ m=0 ∧ i=j ∧ i%2=1 ∧ a=3 ∧ b=1 ∧ t=1-sig i%2) ∨
  (k=1 ∧ m=1 ∧ j=i+1 ∧ a=1 ∧ b=3 ∧ t=1-sig i%2 ∧
    (i%4=0 ∨ (i+1)%4=M%4 ∧ i%2=1)) ∨
  (k≠0 ∧ 2 ≤ m ∧ j=i+m ∧ (i+j)%4=M%4 ∧ (sig i+j+sig j)%2=1 ∧ Across a b i)

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem arc (w : Tilt f) {l x} (v : Spot p l x) :
    Arc f.axis (f.kind x) (f.toneOf x) (f.span x) (f.tag l) (f.tag (l++[x]))
      (f.idx l) (f.idx (l++[x])) := by
  have eq := (w.advance v).1
  have h := w.at_route v
  have z := w.block_size v
  have cls := f.basic v.mem
  by_cases s : f.kind x=0
  · exact Or.inl ⟨s,by omega,by omega,w.short_index v s⟩
  by_cases e : f.span x=0
  · have b : f.Blank x := ⟨by omega,by omega⟩
    have a := f.blank_data v b
    have t := a.2.2.2.2
    rw [w.at_cut v,front_odd] at t
    exact Or.inr <| Or.inl ⟨b.1,e,by omega,w.blank_index v b,a.1,a.2.1,t.symm⟩
  by_cases tiny : f.span x=1
  · have k := w.tiny_inward v tiny
    have t := w.tiny_rule v tiny
    rw [Route,k] at h
    simp only [front_odd] at h
    exact Or.inr <| Or.inr <| Or.inl ⟨k,tiny,by omega,by omega,by omega,by omega,t⟩
  have big : 2 ≤ f.span x := by omega
  have rel := w.long_rule v big
  have sh := (w.value v (by omega)).symm.trans (w.all_shades x v.mem (by omega))
  refine Or.inr <| Or.inr <| Or.inr ⟨s,big,eq,rel,sh,?_⟩
  have he := w.even
  unfold Route at h
  simp only [front_odd] at h
  unfold Across
  omega

theorem common_signal (w : Tilt f) {l x u} (a : Spot p l x) (b : Spot p u x)
    (pos : 0 < f.span x) : sig (f.idx l)%2=sig (f.idx u)%2 := by
  have len := w.block_size a
  have first := congrArg Fin.val (((w.read a) 0 (by omega)).trans ((w.read b) 0 (by omega)).symm)
  simp only [Nat.add_zero,high] at first
  omega

theorem long_tags (w : Tilt f) {l x u} (a : Spot p l x) (b : Spot p u x)
    (big : 2 ≤ f.span x) :
    f.tag l=f.tag u ∧ f.tag (l++[x])=f.tag (u++[x]) := by
  have r := f.route _ _ a
  have t := f.route _ _ b
  have z := w.block_size a
  have h := (f.basic a.mem).1
  unfold Route at r t
  omega

end Tilt
end BinaryMarkers

/- Intermediate colours permit erasing the two labels successively.
At residue zero the disappearing blocks are the blanks. At residue two
they are the inward blocks of span one. -/
namespace BinaryMarkers
open TernaryMarkers

def midPaint (r a i : ℕ) : ℕ :=
  if r=0 then
    if i%4=1 then (if a=1 then 0 else 1-sig i%2)
    else if i%4=3 then (if a=1 then sig i%2 else 1)
    else sig i%2
  else if i%4=0 then 1 else if i%4=2 then 0 else
    if a=1 then sig i%2 else 1-sig i%2

def middle (r k t m : ℕ) := decide (k≠0 ∧ (m≠r ∨ t≠r))
def remain (r k m : ℕ) := decide (k≠0 ∧ m≠r)

theorem long_ink {r a b i j : ℕ} (ac : Across a b i)
    (m : (i+j)%4=2*r) (v : (sig i+j+sig j)%2=1) :
    midPaint r a i + midPaint r b j=1 := by
  have hr : r=0 ∨ r=1 := by omega
  unfold midPaint
  rcases hr with rfl|rfl <;> rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩
  all_goals (simp; split_ifs) <;> omega

theorem mid_turn {r M k t m a b i j : ℕ} (axis : M%4=2*r)
    (h : Arc M k t m a b i j) (tiny : m=1 → (sig i+j+sig j)%2=1) :
    if middle r k t m then midPaint r a i + midPaint r b j=1
    else midPaint r a i=midPaint r b j := by
  have hr : r=0 ∨ r=1 := by omega
  rcases h with ⟨rfl,rfl,rfl,e⟩|⟨rfl,rfl,rfl,e,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,h,rfl,rfl,rfl,loc⟩|⟨k0,big,_,rel,val,ac⟩
  · simp [middle]
    unfold midPaint
    split_ifs <;> omega
  · rcases hr with rfl|rfl
    all_goals (simp [middle,midPaint]; try split_ifs) <;> omega
  · rcases hr with rfl|rfl
    all_goals (simp [middle,midPaint]; try split_ifs) <;> omega
  · have yes : middle r k t m=true := by simp [middle,k0,show m≠r by omega]
    rw [if_pos yes]
    exact long_ink ac (rel.trans axis) val

theorem mid_small {r M k t m a b i j : ℕ} (axis : M%4=2*r)
    (h : Arc M k t m a b i j) (survive : middle r k t m=true) (small : m < 2) :
    midPaint r a i=(if m=0 then t else 1-t) := by
  have hr : r=0 ∨ r=1 := by omega
  simp only [middle,decide_eq_true_eq] at survive
  rcases h with ⟨h,_⟩|⟨rfl,rfl,rfl,e,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,h,rfl,rfl,rfl,loc⟩|⟨_,big,_⟩
  · omega
  · rcases hr with rfl|rfl
    all_goals (simp [midPaint]; try split_ifs) <;> omega
  · rcases hr with rfl|rfl
    all_goals (simp [midPaint]; try split_ifs) <;> omega
  · omega

theorem same_mid {r a i j : ℕ} (e : i%4=j%4) (bit : sig i%2=sig j%2) :
    midPaint r a i=midPaint r a j := by
  unfold midPaint
  rw [e,bit]

end BinaryMarkers

/- Select which of the two zero or small spans to remove. -/
namespace BinaryMarkers
open TernaryMarkers

namespace Chart
variable {p : Pattern} (f : Chart p)

def middlePass (r x : ℕ) := middle r (f.kind x) (f.toneOf x) (f.span x)
def remainPass (r x : ℕ) := remain r (f.kind x) (f.span x)

end Chart

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem mid_color (w : Tilt f) (r : ℕ) (axis : f.axis%4=2*r) :
    Tints p (f.middlePass r) (fun l => midPaint r (f.tag l) (f.idx l)) := by
  constructor
  · intro l x v
    apply mid_turn axis (w.arc v)
    intro h
    exact (w.value v (by omega)).symm.trans (w.all_shades x v.mem (by omega))
  intro l x u v t keep
  by_cases small : f.span x < 2
  · exact (mid_small axis (w.arc v) keep small).trans (mid_small axis (w.arc t) keep small).symm
  · have big : 2 ≤ f.span x := by omega
    change midPaint r (f.tag l) (f.idx l)=midPaint r (f.tag u) (f.idx u)
    rw [(w.long_tags v t big).1]
    exact same_mid (w.long_start v t big) (w.common_signal v t (by omega))

theorem remove_small (w : Tilt f) (r : ℕ) (axis : f.axis%4=2*r) :
    Liftable p (f.remainPass r) := by
  have hr : r<2 := by omega
  have lift : Liftable p (f.middlePass r) := by
    apply f.erase_shorts.more f.tintC _ 0
    · intro x h
      simp only [Chart.middlePass,middle,decide_eq_true_eq] at h
      exact decide_eq_true h.1
    intro l x v h g
    have data := w.arc v
    have no : keepC (f.kind x) ≠ false := by
      change f.longOnly x≠false
      simp [h]
    rw [((route_ink (f.route l x v)).2.2.2.1.resolve_right no)]
    simp [Chart.middlePass,middle,Chart.longOnly,keepC] at h g
    unfold Arc at data
    split_ifs <;> omega
  apply lift.more (w.mid_color r axis) _ 1
  · intro x h
    simp only [Chart.remainPass,remain,Chart.middlePass,middle,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,Or.inl h.2⟩
  intro l x v h g
  have k := h
  simp [Chart.middlePass,middle,Chart.remainPass,remain] at k g
  have sz : f.span x=r := by omega
  rw [mid_small axis (w.arc v) h (by omega)]
  have ht := (f.basic v.mem).2.2
  split <;> omega

end Tilt
end BinaryMarkers

/- In the matching residue, the next cuts yield an odd realization
once the short and the span-one variables have been erased. -/
namespace BinaryMarkers
open TernaryMarkers

def offset (a i : ℕ) :=
  if i%4=0 then 1 else if i%4=2 then 0 else if a=1 then 1 else 0

def moved (a i : ℕ) := i+offset a i

theorem offset_le (a i : ℕ) : offset a i ≤ 1 := by
  unfold offset
  split_ifs <;> decide

theorem moved_long {a b i j : ℕ} (ac : Across a b i)
    (diff : i+2 ≤ j) (res : (i+j)%4=2) :
    moved a i ≤ moved b j ∧ (moved b j-moved a i)%2=1 := by
  unfold moved offset
  rcases ac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,_⟩
  all_goals (simp; split_ifs) <;> omega

theorem moved_arc {M k t m a b i j : ℕ} (axis : M%4=2)
    (h : Arc M k t m a b i j) :
    moved a i ≤ moved b j ∧
      (if remain 1 k m then (moved b j-moved a i)%2=1 else moved b j=moved a i) := by
  rcases h with ⟨rfl,rfl,rfl,e⟩|⟨rfl,rfl,rfl,e,rfl,rfl,_⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,_,loc⟩|⟨k0,big,eq,rel,_,ac⟩
  · simp [remain,moved,offset]
    split_ifs <;> omega
  · simp [remain,moved,offset,show i%4≠0 by omega,show i%4≠2 by omega]
  · simp [remain,moved,offset]
    split_ifs <;> omega
  · have h : remain 1 k m=true := by simp [remain,k0,show m≠1 by omega]
    rw [if_pos h]
    exact moved_long ac (by omega) (by omega)

theorem moved_blank {M k t a b i j : ℕ} (h : Arc M k t 0 a b i j)
    (ne : k≠0) :
    moved a i=i ∧ moved b j=i+1 ∧ i%2=1 ∧ t=1-sig i%2 := by
  rcases h with ⟨h,_⟩|⟨rfl,_,rfl,e,rfl,rfl,ht⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · contradiction
  · simp [moved,offset,show i%4≠0 by omega,show i%4≠2 by omega,e,ht]
  · omega
  · omega

theorem blank_eq {a b c d i j u v M k t : ℕ}
    (h : Arc M k t 0 a b i j) (g : Arc M k t 0 c d u v) (ne : k≠0) :
    window (moved a i) (moved b j)=window (moved c u) (moved d v) := by
  obtain ⟨ha,hb,ei,ti⟩ := moved_blank h ne
  obtain ⟨hc,hd,eu,tu⟩ := moved_blank g ne
  rw [ha,hb,hc,hd]
  apply win_eq (by omega)
  intro l hl
  have z : l=0 := by omega
  subst l
  apply Fin.ext
  simp only [seq,Nat.add_zero]
  omega

theorem long_eq {a b i u m : ℕ} {v : Block}
    (h : Reads seq (2*i+1) v) (g : Reads seq (2*u+1) v)
    (long : 2 ≤ m) (len : v.length=2*m) :
    window (moved a i) (moved b (i+m))=window (moved a u) (moved b (u+m)) := by
  have loc := long_shift long len h g
  have span := span_eq (by omega) len h g (by omega)
  have front : offset a i=offset a u := by unfold offset;rw [loc]
  have back : offset b (i+m)=offset b (u+m) := by
    unfold offset
    rw [show (i+m)%4=(u+m)%4 by omega]
  unfold moved
  rw [front,back]
  apply win_eq (by omega)
  intro l hl
  have bound := offset_le b (u+m)
  rw [Nat.add_assoc,Nat.add_assoc u]
  exact span _ (by omega)

end BinaryMarkers

/- At axis zero modulo four the surviving positive blocks are already separated. -/
namespace BinaryMarkers
open TernaryMarkers

theorem arc_sign {M k t m a b i j : ℕ} (axis : M%4=0)
    (h : Arc M k t m a b i j) (tiny : m=1 → (sig i+j+sig j)%2=1) :
    if remain 0 k m then tone 1 i+tone 1 j=1 else tone 1 i=tone 1 j := by
  rcases h with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|
    ⟨rfl,rfl,rfl,_,_,_,loc⟩|⟨k0,big,_,rel,val,_⟩
  · simp [remain]
  · simp [remain]
  · simp [remain,tone]
    split_ifs <;> omega
  · rw [if_pos (by simp [remain,k0,show m≠0 by omega])]
    unfold tone
    split_ifs <;> omega

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem positive_tints (w : Tilt f) (axis : f.axis%4=0) :
    Tints p (f.remainPass 0) (fun l => tone 1 (f.idx l)) := by
  constructor
  · intro l x v
    apply arc_sign axis (w.arc v)
    intro t
    exact (w.value v (by omega)).symm.trans (w.all_shades x v.mem (by omega))
  intro l x u v h hk
  simp only [Chart.remainPass,remain,decide_eq_true_eq] at hk
  have pos : 0 < f.span x := by omega
  have s := w.common_signal v h pos
  change tone 1 (f.idx l)=tone 1 (f.idx u)
  by_cases big : 2 ≤ f.span x
  · have e := w.long_start v h big
    unfold tone
    rw [e]
    split_ifs <;> omega
  have t := w.tiny_rule v (by omega)
  have b := w.tiny_rule h (by omega)
  unfold tone
  split_ifs <;> omega

theorem smaller_case (w : Tilt f) (axis : f.axis%4=0)
    {N : ℕ} (ih : Below N) (lt : (p.flatMap f.g).length < N) : Inside p := by
  refine use_smaller ih w.pal (w.positive_tints axis).separated
    (w.remove_small 0 axis) f.walk ?_ lt
  intro x hx
  have h := (f.basic hx).1
  obtain ⟨l,v⟩ := some_spot hx
  have len := w.block_size v
  simp only [Chart.remainPass,remain,decide_eq_true_eq,List.ne_nil_iff_length_pos]
  omega

end Tilt
end BinaryMarkers

/- At axis two modulo four the adjusted cuts give odd block lengths. -/
namespace BinaryMarkers
open TernaryMarkers

namespace Chart
variable {p : Pattern} (f : Chart p)
def aim (l : Pattern) := moved (f.tag l) (f.idx l)
end Chart

namespace Tilt
variable {p : Pattern} {f : Chart p}

theorem aim_same (w : Tilt f) (axis : f.axis%4=2) {l x u}
    (v : Spot p l x) (h : Spot p u x) :
    window (f.aim l) (f.aim (l++[x])) = window (f.aim u) (f.aim (u++[x])) := by
  have a := w.arc v
  have b := w.arc h
  unfold Chart.aim
  by_cases keep : remain 1 (f.kind x) (f.span x)=true
  · have kn := keep
    simp [remain] at kn
    by_cases empty : f.span x=0
    · rw [empty] at a b
      exact blank_eq a b kn.1
    have big : 2 ≤ f.span x := by omega
    obtain ⟨z,t⟩ := w.long_tags v h big
    rw [(w.advance v).1,(w.advance h).1,z,t]
    exact long_eq (w.read v) (w.read h) big (w.block_size v)
  have c := (moved_arc axis a).2
  have d := (moved_arc axis b).2
  rw [if_neg keep] at c d
  rw [c,d]
  exact win_eq (by omega) (by intro j hj;omega)

theorem odd_case (w : Tilt f) (axis : f.axis%4=2) : Inside p := by
  obtain ⟨g,t⟩ := window_walk f.aim (fun _ _ v => (moved_arc axis (w.arc v)).1)
    (fun _ _ _ v h => w.aim_same axis v h)
  apply use_odd w.pal (w.remove_small 1 axis) t
  intro x hx
  obtain ⟨l,v⟩ := some_spot hx
  have eq := (t l x v).1
  have cond := (moved_arc axis (w.arc v)).2
  unfold Chart.aim at eq
  unfold Chart.remainPass
  split_ifs at cond ⊢ <;> omega

end Tilt
end BinaryMarkers

/- Double descent, first in the original occurrence and then on the
length of its projection. The pattern may change at the outer step. -/
namespace BinaryMarkers
open TernaryMarkers OMA.S_arxiv_2005_05505

theorem close_chart {p : Pattern} (pal : p.reverse=p) {N : ℕ} (ih : Below N)
    (f : Chart p) (lt : (p.flatMap f.g).length < N) : Inside p := by
  by_cases tiny : p.length ≤ 1
  · exact one_letter p tiny
  have inner (n : ℕ) :
      ∀ c : Chart p, (p.flatMap c.g).length=n → n < N → Inside p := by
    induction n using Nat.strong_induction_on with
    | h n sub =>
      intro c eq small
      by_cases has : ∃ x ∈ p, c.Blank x
      · by_cases odd : overall p c.g c.pos%2=1
        · exact c.odd_projection pal odd
        have ev := c.even_of_total pal (by omega)
        by_cases first : c.pos []%2=0
        · obtain ⟨d,less⟩ := c.reduce_chart ev first (c.positive_projection pal (by omega) has)
          exact sub _ (show (p.flatMap d.g).length < n by omega) d rfl (by omega)
        have w : Tilt c := ⟨pal,by omega,has,ev,by omega⟩
        have a := w.even
        by_cases zero : c.axis%4=0
        · exact w.smaller_case zero ih (by omega)
        · exact w.odd_case (by omega)
      · exact c.no_blank ih pal (by omega) fun x hx h => has ⟨x,hx,h⟩
  exact inner _ f rfl lt

theorem aligned_exit {N : ℕ} (ih : Below N) (p : Pattern) (pal : p.reverse=p)
    (sep : Sep p) (outside : ¬ Inside p) (f : ℕ → Block) (s : ℕ)
    (ne : Nonerasing p f) (rr : Reads seq (2*s+1) (p.flatMap f))
    (size : (p.flatMap f).length=N) (mode : total p f s%4=0) : Inside p := by
  have ev := even_outside p pal outside ne rr
  obtain ⟨d,off,h,short⟩ := colors_outside pal sep outside ne ev rr
  have one : d=1 := by omega
  obtain ⟨x,hx,len⟩ := short
  let source : Layout p := ⟨f,s,pal,ne,ev,rr,mode,fun y hy => (h y hy).trans one,⟨x,hx,len⟩⟩
  obtain ⟨c,small⟩ := source.to_chart
  exact close_chart pal ih c (small.trans_eq size)

theorem descend_four (n : ℕ) : ∀ p : Pattern, ∀ f : ℕ → Block, ∀ i : ℕ,
    p.reverse=p → Sep p → Nonerasing p f → Reads seq i (p.flatMap f) →
    (p.flatMap f).length=n → Inside p := by
  induction n using Nat.strong_induction_on with
  | h n sub =>
    intro p f i pal sep ne rr size
    have ih : Below n := fun q g j rev sp nz r lt => sub _ lt q g j rev sp nz r rfl
    by_cases yes : Inside p
    · exact yes
    have pn : p ≠ [] := by
      intro h
      exact yes (one_letter p (by simp [h]))
    have pos := (List.length_pos_iff.mpr pn).trans_le (lower_length p f ne)
    have ev := even_outside p pal yes ne rr
    by_cases start : i%2=0
    · have down : Reads seq (i/2) (halve (p.flatMap f)) :=
        read_down (by rwa [show 2*(i/2)=i by omega])
      rw [halve_even p f ev] at down
      apply ih p _ _ pal sep _ down
      · rw [← halve_even p f ev,half_len]
        omega
      · intro x hx
        have z := List.length_pos_iff.mpr (ne x hx)
        have t := ev x hx
        exact List.length_pos_iff.mp (by rw [half_len];omega)
    let s := i/2
    have shifted : Reads seq (2*s+1) (p.flatMap f) := by
      rwa [show 2*s+1=i by unfold s;omega]
    by_cases mode : total p f s%4=0
    · exact aligned_exit ih p pal sep yes f s ne shifted size mode
    obtain ⟨d,h,_,_⟩ := colors_outside pal sep yes ne ev shifted
    obtain ⟨t,g,ng,rg,sz,e⟩ := switch_origin pal ne ev shifted (by omega)
    exact aligned_exit ih p pal sep yes g t ng rg (sz.trans size) e

theorem four_separated (p : Pattern) (pal : p.reverse=p) (sep : Sep p)
    (avoid : Avoidable p) : ¬ Occurs p seq := by
  rintro ⟨f,ne,i,h⟩
  exact (descend_four _ p f i pal sep ne ((reads_iff seq _ _).mpr h) rfl).unavoidable avoid

end BinaryMarkers

theorem result : OMA.R_arxiv_2005_05505_R1.H3 := by
  intro p isolated sep _ avoid
  obtain ⟨a,x,e,_⟩ := isolated
  have pal : p.reverse=p := by simp [e,List.append_assoc]
  exact ⟨BinaryMarkers.seq,BinaryMarkers.four_separated p pal sep avoid⟩

end OMACompose1309Child2

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05505.main :=
  OMA.R_arxiv_2005_05505_R1.main OMACompose1309Child0.result OMACompose1309Child1.result OMACompose1309Child2.result
