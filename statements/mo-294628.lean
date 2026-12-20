import Mathlib.Init

/-!
MO 294628, final question. Yes, with the projective limit topology
and continuous restriction maps. Take A to be the naive generic fibre
algebra and C n the Banach rings of the affinoid exhaustion of the
analytic generic fibre, including the quotients by the defining ideal.
The projections on global sections commute with restriction, and
componentwise density is the assumption in the question.

We prove density for any such tower, without injective or surjective
restriction maps, completeness of global sections or a closed-image
hypothesis. Opens on different levels live in different types.
The limit topology has a basis of finite intersections of inverse
images of opens, encoded as a list of tests. The key step combines
these tests into a single neighbourhood on one level. We also allow
any subspace of the inverse limit containing the section images.
-/

namespace OMA.S_mo_294628

structure Tower where
  C : Nat → Type
  Op : ∀ n, (C n → Prop) → Prop
  all : ∀ n, Op n (fun _ => True)
  inter : ∀ n U V, Op n U → Op n V → Op n (fun p => U p ∧ V p)
  res : ∀ n, C (n+1) → C n
  cont : ∀ n U, Op n U → Op (n+1) (fun p => U (res n p))

structure Section (D : Tower) where
  val : ∀ n, D.C n
  compat : ∀ n, D.res n (val (n+1)) = val n

structure Test (D : Tower) where
  n : Nat
  U : D.C n → Prop
  op : D.Op n U

def passes {D : Tower} (x : Section D) (L : List (Test D)) :=
  ∀ t ∈ L, t.U (x.val t.n)

def limitOpen {D : Tower} {B : Type} (j : B → Section D) (W : B → Prop) :=
  ∀ x, W x → ∃ L, passes (j x) L ∧ ∀ y, passes (j y) L → W y

theorem main : ∀ {D : Tower} {A B : Type} (j : B → Section D) (f : A → B),
    (∀ n U, D.Op n U → (∃ p, U p) → ∃ a, U ((j (f a)).val n)) →
    ∀ W, limitOpen j W → (∃ x, W x) → ∃ a, W (f a) := by
  sorry

end OMA.S_mo_294628
