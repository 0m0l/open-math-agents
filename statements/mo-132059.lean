import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Integer incidences via finite-field permutation characters
Source: https://mathoverflow.net/questions/132059
Steve Huntsman. Credit: @PianothShaveck

A precise transfer principle in the direction asked for. For every integer
polynomial, one word in elementary matrices works in every prime field.
Each letter adds a signed input or a fixed integer times one register to
a different register. These are invertible linear shears, acting by
permutations on the p³ vectors. Their permutation character (number of
fixed vectors) detects the integer incidence P = 0 on any finite test set
for all sufficiently large primes, with an explicit threshold. The word
does not depend on the test set. Multiple equations can also be encoded by
an integer sum of squares. This is finite-pattern transfer, without any
claim that unbounded existential quantification transfers.

See Terry Tao's comment pointing to Vu, Wood and Wood, Mapping Incidences
(arXiv:0711.4407), and Grosu (arXiv:1303.2363), for more general transfer
contexts. The group operations use the classical elementary commutator
relation for three distinct indices.
-/

namespace OMA.S_mo_132059

abbrev V (p : ℕ) := Fin 3 → ZMod p

structure Letter (ι : Type) where
  dst : Fin 3
  src : Fin 3
  different : dst ≠ src
  scalar : ι ⊕ ℤ
  negate : Bool

variable {ι : Type}

def shear (p : ℕ) (i j : Fin 3) (a : ZMod p) (v : V p) : V p :=
  fun k => if k = i then v k + a * v j else v k

def act (p : ℕ) (x : ι → ZMod p) (l : Letter ι) : V p → V p :=
  let a := l.scalar.elim x (fun z => (z : ZMod p))
  shear p l.dst l.src (if l.negate then -a else a)

def run (p : ℕ) (x : ι → ZMod p) (w : List (Letter ι)) (v : V p) : V p :=
  w.foldr (fun l u => act p x l u) v

noncomputable def character (p : ℕ) (x : ι → ZMod p) (w : List (Letter ι)) : ℕ :=
  Nat.card {v : V p // run p x w v = v}

theorem main : ∀ (ι : Type) (P : MvPolynomial ι ℤ), ∃ w : List (Letter ι),
    (∀ (p : ℕ) [Fact p.Prime] (x : ι → ZMod p),
      Function.Bijective (run p x w) ∧
      run p x w = shear p 0 1 (P.eval₂ (Int.castRingHom _) x)) ∧
    ∀ (S : Finset (ι → ℤ)) (p : ℕ) [Fact p.Prime],
      S.sup (fun x => (MvPolynomial.eval x P).natAbs) < p →
      ∀ x ∈ S, character p (fun i => (x i : ZMod p)) w =
        if MvPolynomial.eval x P = 0 then p^3 else p^2 := by
  sorry

end OMA.S_mo_132059
