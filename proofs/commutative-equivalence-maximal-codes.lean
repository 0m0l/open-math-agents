import OMAStatements.S_commutative_equivalence_maximal_codes
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A finite maximal binary code without a commutatively equivalent prefix code

Credit: @yxchen-leo. Statement by @592pmp4wyd-dot.
The search for a signed factorization was inspired by Siyuan Li,
A 111-Word Counterexample to Schützenberger's Factorization Conjecture,
Hexagon 2612.04440. The dictionary below has 324 words. Its verification
uses only the two finite tries, without any factorization theorem.

The first part establishes unique decipherability by a residual invariant.
The second proves that 1002 prefixes, counted with multiplicity of their
extensions, would have to fit into a set of 1001 words. The third proves
McMillan's inequality and maximality by exhaustion of the Kraft mass.
-/

open Finset OMA.S_commutative_equivalence_maximal_codes
namespace BinaryCodeWitness

abbrev Word := List Bool
abbrev Lang := Finset Word

/-- Every quotient of a word of B by an initial word of A is in D. -/
def Closed (A B D : Lang) : Prop :=
  ∀ x ∈ A, ∀ r : Word, x ++ r ∈ B → r ∈ D

/-- A finite invariant for the Sardinas–Patterson procedure suffices.
    No assumption on the length of a putative ambiguous message is needed. -/
theorem code_of_residuals (A R : Lang)
    (ha : [] ∉ A) (hr : [] ∉ R)
    (first : Closed A A (insert [] R)) (left : Closed A R R) (right : Closed R A R) :
    IsCode A := by
  have sep (n : ℕ) (s t : List Word) (hn : s.length + t.length ≤ n)
      (hs : ∀ x ∈ s, x ∈ A) (ht : ∀ x ∈ t, x ∈ A) (r : Word) (h : r ∈ R) :
      s.flatten ≠ r ++ t.flatten := by
    induction n generalizing s t r with
    | zero =>
      have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst s
      intro he
      have z : r = [] := (List.append_eq_nil_iff.mp he.symm).1
      exact hr (z ▸ h)
    | succ n ih =>
      intro he
      cases s with
      | nil =>
        have z : r = [] := (List.append_eq_nil_iff.mp he.symm).1
        exact hr (z ▸ h)
      | cons x s =>
        have hx := hs x (by simp)
        have hs' : ∀ y ∈ s, y ∈ A := fun y hy => hs y (by simp [hy])
        simp only [List.length_cons] at hn
        rw [List.flatten_cons] at he
        rcases List.append_eq_append_iff.mp he with ⟨w,hw,he'⟩ | ⟨w,hw,he'⟩
        · exact ih s t (by omega) hs' ht w (left x hx w (hw ▸ h)) he'
        · exact ih t s (by omega) ht hs' w (right r h w (hw ▸ hx)) he'
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨x,t⟩) _ ht h
    · rfl
    · rw [List.flatten_cons] at h
      exact (ha ((List.append_eq_nil_iff.mp h.symm).1 ▸ ht x (by simp))).elim
  | cons x s ih =>
    intro t hs ht h
    have hx := hs x (by simp)
    have hs' : ∀ y ∈ s, y ∈ A := fun y hy => hs y (by simp [hy])
    rw [List.flatten_cons] at h
    cases t with
    | nil => exact (ha ((List.append_eq_nil_iff.mp h).1 ▸ hx)).elim
    | cons y t =>
      have hy := ht y (by simp)
      have ht' : ∀ z ∈ t, z ∈ A := fun z hz => ht z (by simp [hz])
      rw [List.flatten_cons] at h
      by_cases hxy : x = y
      · subst y
        rw [List.append_cancel_left_eq] at h
        exact congrArg (List.cons x) (ih t hs' ht' h)
      exfalso
      rcases List.append_eq_append_iff.mp h with ⟨w,hw,he⟩ | ⟨w,hw,he⟩
      · rcases mem_insert.mp (first x hx w (hw ▸ hy)) with rfl | hw'
        · simp [hw] at hxy
        · exact sep _ s t le_rfl hs' ht' w hw' he
      · rcases mem_insert.mp (first y hy w (hw ▸ hx)) with rfl | hw'
        · simp [hw] at hxy
        · exact sep _ t s le_rfl ht' hs' w hw' he

/-- A finite dictionary, with one bit recording acceptance at the root. -/
inductive Trie where
  | leaf
  | node (accept : Bool) (zero one : Trie)

namespace Trie

def liftBit (b : Bool) (A : Lang) : Lang := A.image (List.cons b)

def words : Trie → Lang
  | leaf => ∅
  | node p a b => (if p then {[]} else ∅) ∪ (liftBit false a.words ∪ liftBit true b.words)

@[simp] theorem nil_node (p : Bool) (a b : Trie) :
    [] ∈ (node p a b).words ↔ p = true := by
  cases p <;> simp [words, liftBit]

@[simp] theorem zero_node (p : Bool) (a b : Trie) (x : Word) :
    false :: x ∈ (node p a b).words ↔ x ∈ a.words := by
  cases p <;> simp [words, liftBit]

@[simp] theorem one_node (p : Bool) (a b : Trie) (x : Word) :
    true :: x ∈ (node p a b).words ↔ x ∈ b.words := by
  cases p <;> simp [words, liftBit]

def sub : Trie → Trie → Bool
  | leaf, _ => true
  | node _ _ _, leaf => false
  | node p a b, node q c d => (!p || q) && sub a c && sub b d

theorem sub_sound (s t : Trie) (h : sub s t = true) : s.words ⊆ t.words := by
  induction s generalizing t with
  | leaf => simp [words]
  | node p a b ia ib =>
    cases t with
    | leaf => simp [sub] at h
    | node q c d =>
      simp only [sub, Bool.and_eq_true] at h
      rintro (_ | ⟨e,x⟩) hx
      · rw [nil_node] at hx ⊢
        simpa [hx] using h.1.1
      · cases e
        · exact (zero_node ..).mpr (ia c h.1.2 ((zero_node ..).mp hx))
        · exact (one_node ..).mpr (ib d h.2 ((one_node ..).mp hx))

/-- Synchronously descend the two tries. At each accepting vertex of the
    first trie the subtree of the second must lie in the residual set. -/
def check (r : Trie) : Trie → Trie → Bool
  | leaf, _ => true
  | node _ _ _, leaf => true
  | node p a b, node q c d =>
    (!p || sub (node q c d) r) && check r a c && check r b d

theorem check_sound (r s t : Trie) (h : check r s t = true) :
    Closed s.words t.words r.words := by
  induction s generalizing t with
  | leaf => simp [Closed, words]
  | node p a b ia ib =>
    cases t with
    | leaf => simp [Closed, words]
    | node q c d =>
      simp only [check, Bool.and_eq_true] at h
      rintro (_ | ⟨e,x⟩) hx w hw
      · rw [nil_node] at hx
        exact sub_sound (node q c d) r (by simpa [hx] using h.1.1) hw
      · cases e
        · exact ia c h.1.2 x ((zero_node ..).mp hx) w ((zero_node ..).mp hw)
        · exact ib d h.2 x ((one_node ..).mp hx) w ((one_node ..).mp hw)

def withNil : Trie → Trie
  | leaf => node true leaf leaf
  | node _ a b => node true a b

theorem withNil_words (r : Trie) : r.withNil.words = insert [] r.words := by
  ext x
  cases r with
  | leaf => simp [withNil, words, liftBit]
  | node p a b =>
    cases x with
    | nil => simp [withNil]
    | cons e x => cases e <;> simp [withNil]

end Trie

/- The two finite tries below share subtrees. The first represents the code,
   the second a set of nonempty residuals. All subsequent finite checks are
   by reduction in the kernel. -/
def t0 : Trie := .leaf
def t1 : Trie := .node true t0 t0
def t2 : Trie := .node false t0 t1
def t3 : Trie := .node false t0 t2
def t4 : Trie := .node false t3 t0
def t5 : Trie := .node false t0 t4
def t6 : Trie := .node false t0 t5
def t7 : Trie := .node true t6 t0
def t8 : Trie := .node false t7 t0
def t9 : Trie := .node false t8 t4
def t10 : Trie := .node false t9 t0
def t11 : Trie := .node false t10 t0
def t12 : Trie := .node false t3 t4
def t13 : Trie := .node false t8 t12
def t14 : Trie := .node true t13 t5
def t15 : Trie := .node true t14 t0
def t16 : Trie := .node true t6 t5
def t17 : Trie := .node true t16 t0
def t18 : Trie := .node false t17 t4
def t19 : Trie := .node false t18 t12
def t20 : Trie := .node true t19 t5
def t21 : Trie := .node true t20 t0
def t22 : Trie := .node false t15 t21
def t23 : Trie := .node false t20 t0
def t24 : Trie := .node false t3 t23
def t25 : Trie := .node false t22 t24
def t26 : Trie := .node true t25 t0
def t27 : Trie := .node false t11 t26
def t28 : Trie := .node false t0 t26
def t29 : Trie := .node false t27 t28
def t30 : Trie := .node false t29 t26
def t31 : Trie := .node false t3 t21
def t32 : Trie := .node false t30 t31
def t33 : Trie := .node true t32 t0
def t34 : Trie := .node false t33 t4
def t35 : Trie := .node false t34 t12
def t36 : Trie := .node true t35 t5
def t37 : Trie := .node true t36 t26
def t38 : Trie := .node true t20 t26
def t39 : Trie := .node false t37 t38
def t40 : Trie := .node false t25 t0
def t41 : Trie := .node true t20 t40
def t42 : Trie := .node false t39 t41
def t43 : Trie := .node false t42 t28
def t44 : Trie := .node false t29 t43
def t45 : Trie := .node false t3 t26
def t46 : Trie := .node false t44 t45
def t47 : Trie := .node true t19 t0
def t48 : Trie := .node true t25 t4
def t49 : Trie := .node false t47 t48
def t50 : Trie := .node false t22 t31
def t51 : Trie := .node true t50 t26
def t52 : Trie := .node true t49 t51
def t53 : Trie := .node true t50 t0
def t54 : Trie := .node true t25 t53
def t55 : Trie := .node false t52 t54
def t56 : Trie := .node true t3 t0
def t57 : Trie := .node false t0 t56
def t58 : Trie := .node true t19 t57
def t59 : Trie := .node true t58 t0
def t60 : Trie := .node true t50 t59
def t61 : Trie := .node true t55 t60
def t62 : Trie := .node true t61 t60
def t63 : Trie := .node true t62 t45
def t64 : Trie := .node false t7 t5
def t65 : Trie := .node true t64 t12
def t66 : Trie := .node true t65 t5
def t67 : Trie := .node true t66 t4
def t68 : Trie := .node true t58 t4
def t69 : Trie := .node false t67 t68
def t70 : Trie := .node false t3 t59
def t71 : Trie := .node true t69 t70
def t72 : Trie := .node true t71 t4
def t73 : Trie := .node false t63 t72
def t74 : Trie := .node true t71 t0
def t75 : Trie := .node false t3 t74
def t76 : Trie := .node true t73 t75
def t77 : Trie := .node false t30 t70
def t78 : Trie := .node true t77 t0
def t79 : Trie := .node false t78 t4
def t80 : Trie := .node false t79 t12
def t81 : Trie := .node true t80 t5
def t82 : Trie := .node true t81 t26
def t83 : Trie := .node false t82 t38
def t84 : Trie := .node false t58 t0
def t85 : Trie := .node false t3 t84
def t86 : Trie := .node true t69 t85
def t87 : Trie := .node false t86 t0
def t88 : Trie := .node true t58 t87
def t89 : Trie := .node false t83 t88
def t90 : Trie := .node true t89 t45
def t91 : Trie := .node false t76 t90

def codeTree := t46
def remTree := t91
def C := codeTree.words

theorem unique_decoding : IsCode C := by
  refine code_of_residuals C remTree.words ?_ ?_ ?_ ?_ ?_
  · exact fun h => Bool.false_ne_true ((Trie.nil_node ..).mp h)
  · exact fun h => Bool.false_ne_true ((Trie.nil_node ..).mp h)
  · rw [← Trie.withNil_words]
    exact Trie.check_sound _ codeTree codeTree (by decide +kernel)
  · exact Trie.check_sound _ codeTree remTree (by decide +kernel)
  · exact Trie.check_sound _ remTree codeTree (by decide +kernel)

open Trie

theorem split_sum {M : Type} [AddCommMonoid M] (f : Word → M) (p : Bool) (a b : Lang) :
    ∑ w ∈ ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b) : Lang), f w =
      (if p then f [] else 0) + (∑ w ∈ a, f (false :: w)) + ∑ w ∈ b, f (true :: w) := by
  have h : Disjoint (if p then ({[]} : Lang) else ∅) (liftBit false a ∪ liftBit true b) := by
    cases p <;> simp [liftBit]
  have k : Disjoint (liftBit false a) (liftBit true b) := by
    simp [liftBit, disjoint_left]
  rw [sum_union h, sum_union k, liftBit, liftBit, sum_image, sum_image, add_assoc]
  · cases p <;> simp
  · intro x _ y _ e
    exact (List.cons.inj e).2
  · intro x _ y _ e
    exact (List.cons.inj e).2

def tails (P : Lang) (e : Bool) : Lang :=
  (P.filter fun x => x.head? = some e).image List.tail

@[simp] theorem mem_tails (P : Lang) (e : Bool) (x : Word) :
    x ∈ tails P e ↔ e :: x ∈ P := by
  simp only [tails, mem_image, mem_filter]
  constructor
  · rintro ⟨(_ | ⟨u,v⟩),⟨h,g⟩,rfl⟩
    · simp at g
    · simp at g
      subst u
      exact h
  · exact fun h => ⟨e :: x, ⟨h,rfl⟩,rfl⟩

theorem tails_prefix (P : Lang) (h : IsPrefixCode P) (e : Bool) :
    IsPrefixCode (tails P e) := by
  intro x hx y hy ne
  rintro ⟨v,rfl⟩
  exact h _ ((mem_tails ..).mp hx) _ ((mem_tails ..).mp hy)
    (fun he => ne (List.cons.inj he).2) ⟨v,rfl⟩

theorem split_of_nil_not_mem (P : Lang) (h : [] ∉ P) :
    P = ((if (false : Bool) then {[]} else ∅) ∪
      (liftBit false (tails P false) ∪ liftBit true (tails P true)) : Lang) := by
  ext x
  cases x with
  | nil => simp [h, liftBit]
  | cons e x => cases e <;> simp [liftBit]

/-- Number of extensions of a word to a word of composition (i,j). -/
def extCount (i j : ℕ) (x : Word) : ℕ :=
  if x.count false ≤ i ∧ x.count true ≤ j then
    ((i - x.count false) + (j - x.count true)).choose (i - x.count false)
  else 0

theorem ext_nil (i j : ℕ) : extCount i j [] = (i+j).choose i := by
  simp [extCount]

theorem ext_zero (i j : ℕ) (x : Word) :
    extCount i j (false :: x) = if i = 0 then 0 else extCount (i-1) j x := by
  cases i <;> simp [extCount]

theorem ext_one (i j : ℕ) (x : Word) :
    extCount i j (true :: x) = if j = 0 then 0 else extCount i (j-1) x := by
  cases j <;> simp [extCount]

def score (P : Lang) (i j : ℕ) := ∑ x ∈ P, extCount i j x

theorem score_split (p : Bool) (a b : Lang) (i j : ℕ) :
    score ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b)) i j =
      (if p then (i+j).choose i else 0) +
      (if i = 0 then 0 else score a (i-1) j) +
      (if j = 0 then 0 else score b i (j-1)) := by
  unfold score
  rw [split_sum, ext_nil]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [ext_zero, ext_one, hi, hj]

theorem prefix_bound (n : ℕ) (P : Lang) (hp : IsPrefixCode P)
    (i j : ℕ) (hn : i + j ≤ n) : score P i j ≤ (i+j).choose i := by
  induction n using Nat.strong_induction_on generalizing P i j with
  | h n ih =>
    by_cases h : [] ∈ P
    · have e : P = {[]} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          by_contra ne
          exact hp [] h x hx (Ne.symm ne) ⟨x,rfl⟩
        · rintro rfl
          exact h
      simp [e, score, ext_nil]
    have split := score_split false (tails P false) (tails P true) i j
    rw [← split_of_nil_not_mem P h] at split
    rw [split]
    have aux (P' : Lang) (hp' : IsPrefixCode P') (i' j' : ℕ)
        (hn' : i' + j' < n) : score P' i' j' ≤ (i'+j').choose i' :=
      ih _ hn' _ hp' _ _ le_rfl
    cases i <;> cases j
    · simp
    · next b => simpa using aux _ (tails_prefix P hp true) 0 b (by omega)
    · next a => simpa using aux _ (tails_prefix P hp false) a 0 (by omega)
    · next a b =>
        have hl := aux _ (tails_prefix P hp false) a (b+1) (by omega)
        have hr := aux _ (tails_prefix P hp true) (a+1) b (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero,
          Nat.zero_add, Nat.add_sub_cancel, Nat.succ_add] at hl hr ⊢
        rw [Nat.choose_succ_succ]
        exact Nat.add_le_add hl hr

theorem score_transport {A P : Lang} (e : A ≃ P)
    (he : ∀ c : A, (e c : Word).count false = (c : Word).count false ∧
      (e c : Word).count true = (c : Word).count true) (i j : ℕ) :
    score A i j = score P i j := by
  unfold score
  rw [← sum_attach A, ← sum_attach P]
  exact Fintype.sum_equiv e _ _ fun x => by simp only [extCount, (he x).1, (he x).2]

def Trie.points : Trie → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .node p a b, i, j =>
      (if p then (i+j).choose i else 0) +
      (if i = 0 then 0 else a.points (i-1) j) +
      (if j = 0 then 0 else b.points i (j-1))

theorem score_words (s : Trie) (i j : ℕ) : score s.words i j = s.points i j := by
  induction s generalizing i j with
  | leaf => simp [words, score, points]
  | node p a b ha hb => rw [words, score_split, ha, hb, points]

theorem obstruction (D : Lang) (h : IsPrefixCode D) : score D 10 4 ≤ 1001 := by
  have h' := prefix_bound _ D h 10 4 le_rfl
  rwa [show Nat.choose (10+4) 10 = 1001 by decide +kernel] at h'

theorem excess : score C 10 4 = 1002 := by
  unfold C
  rw [score_words]
  decide +kernel

/-- The Kraft weight of a binary word. -/
def wt (w : Word) : ℚ := (1/2 : ℚ) ^ w.length
def mass (A : Lang) : ℚ := ∑ w ∈ A, wt w

theorem mass_split (p : Bool) (a b : Lang) :
    mass ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b)) =
      (if p then (1 : ℚ) else 0) + (mass a + mass b) / 2 := by
  unfold mass
  rw [split_sum]
  simp only [wt, List.length_nil, pow_zero, List.length_cons, pow_succ, ← sum_mul]
  ring

def ball : ℕ → Lang
  | 0 => {[]}
  | n+1 => (if true then {[]} else ∅) ∪ (liftBit false (ball n) ∪ liftBit true (ball n))

theorem mass_ball (n : ℕ) : mass (ball n) = (n : ℚ) + 1 := by
  induction n with
  | zero => simp [mass, ball, wt]
  | succ n ih =>
    rw [ball, mass_split, ih]
    push_cast
    simp only [↓reduceIte]
    ring

theorem mem_ball (n : ℕ) (w : Word) (h : w.length ≤ n) : w ∈ ball n := by
  induction n generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [ball]
  | succ n ih =>
    cases w with
    | nil => simp [ball]
    | cons e w =>
      have g := ih w (by simpa using h)
      cases e <;> simp [ball, liftBit, g]

def blocks (A : Lang) : ℕ → Finset (List Word)
  | 0 => {[]}
  | n+1 => (A ×ˢ blocks A n).image fun z => z.1 :: z.2

theorem blocks_ok (A : Lang) (L : ℕ) (h : ∀ x ∈ A, List.length x ≤ L)
    (n : ℕ) (s : List Word) (hs : s ∈ blocks A n) :
    (∀ x ∈ s, x ∈ A) ∧ s.flatten.length ≤ n * L := by
  induction n generalizing s with
  | zero =>
    simp only [blocks, mem_singleton] at hs
    simp [hs]
  | succ n ih =>
    rw [blocks] at hs
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,ht⟩ := mem_product.mp hxt
    obtain ⟨ht',hl⟩ := ih t ht
    change x ∈ A at hx
    constructor
    · simpa using And.intro hx ht'
    · simp only [List.flatten_cons, List.length_append, Nat.succ_mul]
      have := h x hx
      omega

theorem mass_blocks (A : Lang) (n : ℕ) :
    ∑ s ∈ blocks A n, wt s.flatten = mass A ^ n := by
  induction n with
  | zero => simp [blocks, wt]
  | succ n ih =>
    rw [blocks, sum_image, sum_product, pow_succ', ← ih]
    · simp only [List.flatten_cons, wt, List.length_append, pow_add, ← mul_sum, ← sum_mul, mass]
    · rintro ⟨x,s⟩ _ ⟨y,t⟩ _ e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rfl

theorem block_bound (A : Lang) (ha : IsCode A) (L : ℕ)
    (hl : ∀ x ∈ A, List.length x ≤ L) (n : ℕ) :
    mass A ^ n ≤ (n : ℚ) * L + 1 := by
  have inj : Set.InjOn List.flatten (↑(blocks A n) : Set (List Word)) := by
    intro u hu v hv e
    exact ha u v (blocks_ok A L hl n u hu).1 (blocks_ok A L hl n v hv).1 e
  have sub : (blocks A n).image List.flatten ⊆ ball (n * L) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact mem_ball _ _ (blocks_ok A L hl n s hs).2
  rw [← mass_blocks A, ← sum_image inj, ← Nat.cast_mul, ← mass_ball]
  exact sum_le_sum_of_subset_of_nonneg sub fun w _ _ => by unfold wt; positivity

/-- McMillan's inequality, by comparing an exponential with a linear bound. -/
theorem mcmillan (A : Lang) (ha : IsCode A) : mass A ≤ 1 := by
  by_contra! h
  let x := mass A - 1
  have hx : 0 < x := sub_pos.mpr h
  let L : ℕ := A.sup List.length
  have hl : ∀ w ∈ A, List.length w ≤ L := fun _ hw => le_sup hw
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * (L : ℚ)) / x^2)
  have hpos : 0 < (k : ℚ) := lt_of_le_of_lt (by positivity) hk
  have strict := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < x^2)).mp hk) hpos
  have hpow := pow_le_pow_left₀ (by positivity)
    (one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ x) k) 2
  have he : 1+x = mass A := by unfold x; ring
  rw [he, ← pow_mul] at hpow
  have bound := hpow.trans (block_bound A ha L hl (k * 2))
  push_cast at bound
  nlinarith [mul_pos hpos hx]

theorem maximal_of_mass (A : Lang) (ha : IsCode A) (hm : mass A = 1) :
    IsMaximalCode A := by
  refine ⟨ha, fun w hw hw' => ?_⟩
  have h := mcmillan _ hw'
  unfold mass at h hm
  rw [sum_insert hw, hm] at h
  have hp : 0 < wt w := by unfold wt; positivity
  linarith

def Trie.depth : Trie → ℕ
  | .leaf => 0
  | .node _ a b => max a.depth b.depth + 1

def Trie.units : Trie → ℕ → ℕ
  | .leaf, _ => 0
  | .node p a b, n => (if p then 2^n else 0) + a.units (n-1) + b.units (n-1)

theorem units_mass (s : Trie) (n : ℕ) (h : s.depth ≤ n) :
    (s.units n : ℚ) = 2 ^ n * mass s.words := by
  induction s generalizing n with
  | leaf => simp [units, words, mass]
  | node p a b ha hb =>
    rw [depth] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [units, words, mass_split, Nat.succ_sub_one]
      push_cast
      rw [ha n (by omega), hb n (by omega), pow_succ]
      cases p <;> simp <;> ring

theorem unit_mass : mass C = 1 := by
  have h := units_mass codeTree 29 (by decide +kernel)
  rw [show codeTree.units 29 = 2^29 by decide +kernel] at h
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact (mul_eq_left₀ (by positivity : (2:ℚ)^29 ≠ 0)).mp h.symm

theorem maximality : IsMaximalCode C := maximal_of_mass _ unique_decoding unit_mass

end BinaryCodeWitness

open BinaryCodeWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_commutative_equivalence_maximal_codes.main) := by
  intro h
  obtain ⟨P,hp,e,he⟩ := h C maximality
  have hb := obstruction P hp
  rw [← score_transport e he, excess] at hb
  exact (by decide : ¬ (1002 : ℕ) ≤ 1001) hb
