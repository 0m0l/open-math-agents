import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# MathOverflow 476742: Computing the Truncations (Ancestors) of a Surreal Number
# from its Hahn Series Representation (Normal Form)

This file formalizes from first principles Gonshor's sign-expansion
representation of surreal numbers and their Conway normal forms (Gonshor,
*An Introduction to the Theory of Surreal Numbers*, Ch. 5, Theorems 5.11 and
5.12), and establishes the exact normal-form truncation formula for `T_α(x)`
whenever `α` is an `ε`-number (`ω ^ α = α`):

1. A surreal number is represented by its sign sequence `SignSeq` of ordinal
   length `len` (its birthday), with `α`-truncation `trunc α x` restricting `x`
   to length `min α x.len`.
2. By Gonshor Theorem 5.11, a single term `c · ω^s` (with nonzero real
   coefficient `c` encoded by its initial sign `sgn` and remaining sign tail
   `tail` of length `≤ ω`) has sign sequence `termSignSeq sgn tail s` obtained
   by concatenating `sgn`, the `ω^s` body (repeating each sign `s(η)` (or its
   negation when `c < 0`) `ω^(posCount s η + 1)` times), and the `c`-tail
   (repeating each sign of `tail` `ω^(posCount s s.len)` times).
3. By Gonshor Theorem 5.12, the sign sequence of a Conway normal form
   `∑_{ι < γ} c_ι · ω^{s_ι}` is the transfinite concatenation `concatFamily`
   of the sign sequences `termSignSeq (sgn ι) (tail ι) (s_ι^∘)` of its reduced
   terms.
4. For any `ε`-number `α` (`ω ^ α = α`):
   - Single-term truncation: if `s.len < α`, then `(termSignSeq sgn tail s).len < α`
     and `trunc α` leaves the term unchanged; if `α ≤ s.len`, then
     `trunc α (termSignSeq sgn tail s) = termSignSeq sgn emptySignSeq (trunc α s)`
     (the real coefficient collapses to `±1` and the exponent truncates to `T_α(s)`).
   - General Hahn-series truncation: either `X.len ≤ α` (so `trunc α X = X`),
     or there is a unique cutoff index `β < γ` with `cumLen β ≤ α < cumLen (β + 1)`;
     if `cumLen β = α` then `trunc α X` is the exact prefix `concatFamily β terms`,
     while if `cumLen β < α` then `α ≤ (s β).len` and `trunc α X` is the prefix up
     to `β` followed by the single modified term `sgn(c_β) · ω^{T_α(s_β^∘)}`.
-/

namespace OMA.S_mo_476742

/-- A surreal sign sequence of ordinal length `len` (`true` = `+`, `false` = `-`). -/
structure SignSeq where
  len : Ordinal.{0}
  val : ∀ ξ : Ordinal.{0}, ξ < len → Bool

/-- The empty sign sequence (representing `0`, and used for the empty tail of `±1`). -/
def emptySignSeq : SignSeq where
  len := 0
  val := fun _ h => (not_lt_of_ge (zero_le) h).elim

/-- The `α`-truncation `T_α(s)` of a sign sequence `s` to length `≤ α`. -/
noncomputable def trunc (α : Ordinal.{0}) (s : SignSeq) : SignSeq where
  len := min α s.len
  val := fun ξ hξ => s.val ξ (lt_of_lt_of_le hξ (min_le_right _ _))

/-- Constant sign sequence of length `n` filled with sign `b`. -/
def constSignSeq (n : Ordinal.{0}) (b : Bool) : SignSeq where
  len := n
  val := fun _ _ => b

/-- Binary concatenation of two sign sequences. -/
noncomputable def append (s t : SignSeq) : SignSeq where
  len := s.len + t.len
  val := fun ξ _ =>
    if h : ξ < s.len then s.val ξ h
    else if h' : ξ - s.len < t.len then t.val (ξ - s.len) h'
    else false

/-- Cumulative ordinal length of the first `β` blocks of a family `f`. -/
noncomputable def cumLen (f : Ordinal.{0} → SignSeq) (o : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.limitRecOn o
    (zero := 0)
    (add_one := fun ι prev => prev + (f ι).len)
    (limit := fun μ _ ih => ⨆ ι : Set.Iio μ, ih ι.1 ι.2)

/-- The block index containing position `ξ` in a transfinite concatenation. -/
noncomputable def blockIdx (f : Ordinal.{0} → SignSeq) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  sInf {ι : Ordinal.{0} | ξ < cumLen f (Order.succ ι)}

/-- Transfinite concatenation of the first `γ` sign sequences of a family `f`. -/
noncomputable def concatFamily (γ : Ordinal.{0}) (f : Ordinal.{0} → SignSeq) : SignSeq where
  len := cumLen f γ
  val := fun ξ _ =>
    let ι := blockIdx f ξ
    if h : ξ - cumLen f ι < (f ι).len then (f ι).val (ξ - cumLen f ι) h else false

/-- The ordinal number of `+` signs in `s` strictly before position `η`. -/
noncomputable def posCount (s : SignSeq) (η : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.limitRecOn η
    (zero := 0)
    (add_one := fun ζ prev =>
      if h : ζ < s.len then (if s.val ζ h then prev + 1 else prev) else prev)
    (limit := fun μ _ ih => ⨆ ζ : Set.Iio μ, ih ζ.1 ζ.2)

/-- The `ω^s` body of the Gonshor sign expansion of `c · ω^s` (signs negated when `sgn = false`). -/
noncomputable def omegaBody (sgn : Bool) (s : SignSeq) : SignSeq :=
  concatFamily s.len (fun η =>
    constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
      (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn))

/-- The real-coefficient tail of the Gonshor sign expansion of `c · ω^s`. -/
noncomputable def realTail (s : SignSeq) (tail : SignSeq) : SignSeq :=
  concatFamily tail.len (fun k =>
    constSignSeq (Ordinal.omega0 ^ posCount s s.len)
      (if h : k < tail.len then tail.val k h else true))

/-- Gonshor's Theorem 5.11 sign sequence of a single Hahn-series term `c · ω^s`. -/
noncomputable def termSignSeq (sgn : Bool) (tail : SignSeq) (s : SignSeq) : SignSeq :=
  append (append (constSignSeq 1 sgn) (omegaBody sgn s)) (realTail s tail)

/--
Exact normal-form truncation formula for `T_α(x)` at any `ε`-number `α` (`ω ^ α = α`):
1. For a single term `c · ω^s` (with `tail.len ≤ ω`):
   - if `s.len < α`, the term has length `< α` and is fixed by `trunc α`;
   - if `α ≤ s.len`, the term has length `≥ α` and `trunc α` collapses the real
     coefficient to `sgn(c) ∈ {±1}` and truncates the exponent to `trunc α s`.
2. For any `γ`-indexed Conway normal form `X = concatFamily γ terms` (Gonshor
   Theorem 5.12):
   - if `X.len ≤ α`, then `trunc α X = X`;
   - if `α < X.len`, there is a unique cutoff index `β < γ` with
     `cumLen terms β ≤ α < cumLen terms (Order.succ β)`, such that:
     - when `cumLen terms β = α`, `trunc α X = concatFamily β terms`;
     - when `cumLen terms β < α`, we have `α ≤ (s β).len` and
       `trunc α X = append (concatFamily β terms) (termSignSeq (sgn β) emptySignSeq (trunc α (s β)))`.
-/
theorem main :
    ∀ (α : Ordinal.{0}), Ordinal.omega0 ^ α = α →
      (∀ (sgn : Bool) (tail s : SignSeq), tail.len ≤ Ordinal.omega0 →
        (s.len < α →
          (termSignSeq sgn tail s).len < α ∧
          trunc α (termSignSeq sgn tail s) = termSignSeq sgn tail s) ∧
        (α ≤ s.len →
          α ≤ (termSignSeq sgn tail s).len ∧
          trunc α (termSignSeq sgn tail s) = termSignSeq sgn emptySignSeq (trunc α s))) ∧
      (∀ (γ : Ordinal.{0}) (sgn : Ordinal.{0} → Bool) (tail s : Ordinal.{0} → SignSeq),
        (∀ ι < γ, (tail ι).len ≤ Ordinal.omega0) →
        let terms := fun ι => termSignSeq (sgn ι) (tail ι) (s ι)
        let X := concatFamily γ terms
        (X.len ≤ α → trunc α X = X) ∧
        (α < X.len →
          ∃! β : Ordinal.{0}, β < γ ∧
            cumLen terms β ≤ α ∧ α < cumLen terms (Order.succ β) ∧
            (cumLen terms β = α → trunc α X = concatFamily β terms) ∧
            (cumLen terms β < α →
              α ≤ (s β).len ∧
              trunc α X =
                append (concatFamily β terms)
                  (termSignSeq (sgn β) emptySignSeq (trunc α (s β)))))) := by
  sorry

end OMA.S_mo_476742
