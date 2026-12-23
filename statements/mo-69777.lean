import Mathlib

/-!
# A finite stopping rule for implicit equations of a rational image

Source: https://mathoverflow.net/questions/69777 (gio)
Credit: @Cameron-Lyons (Codex)

For the map given by forms f₀,…,f_N of the same degree d, the degree-t
part of the image ideal consists of the homogeneous equations that vanish
on the image, equivalently on its closure. The first assertion identifies
these equations by substitution on the domain of definition. The field
can be any infinite field, in particular ℂ. No assumption on common factors
is required. For d = 0 evaluation at the origin gives the same tuple as at
any nonzero source vector.

Two answers to "until what t?" are given. For a specific system use the
finite row-reduction test 'stop' below. Independently of the coefficients
one may use 2^L, where L is found by a terminating finite-branching search.
The second bound is intended for certainty, not efficiency.

For uniformity including degree zero use X₀ fᵢ in the auxiliary graph.
On homogeneous target forms of degree t this just multiplies the pullback
by X₀^t. Give X weight 1 and Y weight D = d+1, and order all X before Y.
-/

namespace OMA.S_mo_69777

open MvPolynomial

/-- At level L enumerate the finite lists in the indicated boxes.
Stop when every list has a componentwise increasing pair. -/
def barrier (V : Type) (D L : ℕ) : Prop :=
  ∀ a : (i : Fin L) → V → Fin (D * 2 ^ (i.val + 1) + 1),
    ∃ i j : Fin L, i < j ∧ ∀ v, (a i v).val ≤ (a j v).val

variable {k : Type} [Field k] {V : Type}

/-- Weighted homogeneous relations up to a given weight. -/
def slice (w : V → ℕ) (I : Ideal (MvPolynomial V k)) (B : ℕ)
    (p : MvPolynomial V k) : Prop :=
  p ∈ I ∧ ∃ t ≤ B, IsWeightedHomogeneous w p t

/-- Compare the pivot monomials of the kernels in weights through B
and through 2B. Every higher pivot must be divisible by a lower one.
Here ≤ on exponents is componentwise, not lexicographic. -/
def stable (m : MonomialOrder V) (w : V → ℕ) (I : Ideal (MvPolynomial V k))
    (B : ℕ) : Prop :=
  ∀ p, slice w I (2 * B) p → p ≠ 0 →
    ∃ q, slice w I B q ∧ m.Monic q ∧ m.degree q ≤ m.degree p

variable {n N : ℕ}

/-- Coordinates of the source followed by coordinates of the target. -/
abbrev Vars (n N : ℕ) := Fin (n+1) ⊕ₗ Fin (N+1)

def weights (n N D : ℕ) (i : Vars n N) : ℕ :=
  Sum.elim (fun _ => 1) (fun _ => D) (ofLex i)

noncomputable def graph (f : Fin (N+1) → MvPolynomial (Fin (n+1)) k) :
    Ideal (MvPolynomial (Vars n N) k) :=
  RingHom.ker (aeval (fun i : Vars n N =>
    Sum.elim X (fun j => X 0 * f j) (ofLex i))).toRingHom

/-- Only finite coefficient matrices are involved. In each weight, take
the kernel of the map evaluating Yᵢ at X₀ fᵢ and leaving the X's fixed.
Use descending lexicographic column order to read off all possible leads. -/
def stop (d : ℕ) (f : Fin (N+1) → MvPolynomial (Fin (n+1)) k) (b : ℕ) : Prop :=
  stable MonomialOrder.lex (weights n N (d+1)) (graph f) ((d+1) * b)

/-- The pieces in positive degrees through b generate every positive piece. -/
def enough (f : Fin (N+1) → MvPolynomial (Fin (n+1)) k) (b : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ p : MvPolynomial (Fin (N+1)) k,
    p.IsHomogeneous t → aeval f p = 0 →
    p ∈ Ideal.span {q | aeval f q = 0 ∧ ∃ s : ℕ, 0 < s ∧ s ≤ b ∧ q.IsHomogeneous s}

theorem main :
    ∀ n N d : ℕ, (∃ L, barrier (Vars n N) (d+1) L) ∧
      ∀ (k : Type) [Field k] [Infinite k] (f : Fin (N+1) → MvPolynomial (Fin (n+1)) k),
        (∀ i, (f i).IsHomogeneous d) →
        (∀ (t : ℕ), 0 < t → ∀ p : MvPolynomial (Fin (N+1)) k, p.IsHomogeneous t →
          (aeval f p = 0 ↔ ∀ x : Fin (n+1) → k, (∃ i, eval x (f i) ≠ 0) →
            eval (fun i => eval x (f i)) p = 0)) ∧
        (∀ b : ℕ, 0 < b → stop d f b → enough f b) ∧
        (∀ L, barrier (Vars n N) (d+1) L →
          (∃ i < L, stop d f (2^i)) ∧ enough f (2^L)) := by
  sorry

end OMA.S_mo_69777
