import Mathlib

/-!
# The printed differential of the Hirsch product can have nonzero square

Source: https://mathoverflow.net/questions/315537/homotopy-monoidal-structure-from-hirsch-algebra

This addresses whether the expanded differential for [M,N] on printed page 13
of Ferenc's dissertation is correct. The field is F₂, as in section 1.3.2.
The modules M and N are the two augmentation modules. The augmentation ideal
has generators x, y, h of degree -1 and z of degree -2. Its only nonzero product
on these generators is xy = z, and its only nonzero differential is dh = z.
We use the usual suspension with a homological differential of degree -1.
The same ungraded calculation works in cohomological convention with h in
 degree -3 and differential of degree +1. The order and positions of the
 twists are unchanged.
-/

namespace OMA.S_mo_315537

open scoped DirectSum TensorProduct
open Module

inductive Letter
  | x | y | h | z
  deriving DecidableEq

open Letter

instance : Fintype Letter := Fintype.ofList [x,y,h,z] (by intro a; cases a <;> simp)

abbrev K := ZMod 2
abbrev Word := List Letter
abbrev Coeff := Option Letter
abbrev V := Letter →₀ K
abbrev Term := Coeff × Word × Word

def diff : Letter → Option Letter
  | h => some z
  | _ => none

def mult : Letter → Letter → Option Letter
  | x, y => some z
  | _, _ => none

def merge : Letter → Letter → Option Letter
  | x, y => some h
  | y, x => some h
  | _, _ => none

def e : Word → Word → Option Letter
  | [a], [] => some a
  | [], [a] => some a
  | [a], [b] => merge a b
  | _, _ => none

def coeffDiff (a : Coeff) : Option Coeff := (a.bind diff).map some

def coeffMult : Coeff → Coeff → Option Coeff
  | none, b => some b
  | a, none => some a
  | some a, some b => (mult a b).map some

def optList {α : Type} (a : Option α) : List α := a.toList

def internal : Word → List Word
  | [] => []
  | a :: u => (optList (diff a)).map (· :: u) ++ (internal u).map (a :: ·)

def adjacent : Word → List Word
  | [] => []
  | [_] => []
  | a :: b :: u => (optList (mult a b)).map (· :: u) ++ (adjacent (b :: u)).map (a :: ·)

def barD (u : Word) : List Word := internal u ++ adjacent u

def splits : Word → List (Word × Word)
  | [] => [([], [])]
  | a :: u => ([], a :: u) :: (splits u).map (fun (l, r) => (a :: l, r))

def cutPairs (u v : Word) : List ((Word × Word) × (Word × Word)) :=
  (splits u).flatMap fun (l, r) => (splits v).map fun (l', r') => ((l, l'), (r, r'))

def quasiShuffle : Word → Word → List Word
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (quasiShuffle u (b :: v)).map (a :: ·) ++
      (quasiShuffle (a :: u) v).map (b :: ·) ++
      (optList (merge a b)).flatMap fun c => (quasiShuffle u v).map (c :: ·)
  termination_by u v => u.length + v.length

noncomputable def emit {X : Type} [DecidableEq X] (c : Option X) : X →₀ K :=
  c.elim 0 fun x => Finsupp.single x 1

noncomputable def total {X : Type} [DecidableEq X] (s : List (Option X)) : X →₀ K :=
  (s.map emit).sum

/-- Maurer–Cartan curvature of E on a pair of bar words. -/
noncomputable def curvature (u v : Word) : V :=
  emit ((e u v).bind diff) +
  total ((barD u).map (e · v)) + total ((barD v).map (e u)) +
  total ((cutPairs u v).map fun (p, q) => (e p.1 p.2).bind fun a =>
    (e q.1 q.2).bind (mult a))

/-- The projections to one letter of the two nested Hirsch bar products. -/
noncomputable def assocLeft (u v w : Word) : V :=
  total ((quasiShuffle u v).map (e · w))

noncomputable def assocRight (u v w : Word) : V :=
  total ((quasiShuffle v w).map (e u))

/-- The page-13 formula on a basis tensor with both terminal modules augmented. -/
def printedTerms (a : Coeff) (u v : Word) : List Term :=
  (optList (coeffDiff a)).map (fun b => (b, u, v)) ++
  (barD u).map (fun u' => (a, u', v)) ++
  (barD v).map (fun v' => (a, u, v')) ++
  (match u with
    | [] => []
    | b :: u' => (optList (coeffMult a (some b))).map (fun c => (c, u', v))) ++
  (match v with
    | [] => []
    | b :: v' => (optList (coeffMult a (some b))).map (fun c => (c, u, v')))

def mixedTerms (a : Coeff) (u v : Word) : List Term :=
  (cutPairs u v).flatMap fun ((p, q), (r, s)) =>
    if p.isEmpty || q.isEmpty then [] else
      (optList ((e p q).bind (fun b => coeffMult a (some b)))).map (fun c => (c, r, s))

noncomputable def operator (f : Coeff → Word → Word → List Term) :
    (Term →₀ K) →ₗ[K] (Term →₀ K) :=
  Finsupp.linearCombination K (fun (a, u, v) => total ((f a u v).map some))

noncomputable def printed : (Term →₀ K) →ₗ[K] (Term →₀ K) := operator printedTerms

noncomputable def corrected : (Term →₀ K) →ₗ[K] (Term →₀ K) :=
  operator fun a u v => printedTerms a u v ++ mixedTerms a u v

abbrev TensorPower (n : ℕ) := ⨂[K] _ : Fin n, V
abbrev TensorBar := ⨁ n : ℕ, TensorPower n

/-- Coordinates in the five-dimensional unital augmented algebra. -/
abbrev Coordinate := Coeff → K

def mulCoordinate (p q : Coordinate) (i : Coeff) : K :=
  match i with
  | none => p none * q none
  | some z => p none * q (some z) + q none * p (some z) + p (some x) * q (some y)
  | some a => p none * q (some a) + q none * p (some a)

def diffCoordinate (p : Coordinate) (i : Coeff) : K :=
  if i = some z then p (some h) else 0

def unitCoordinate (i : Coeff) : K := if i = none then 1 else 0

def degreeLetter : Letter → ℤ
  | z => -2
  | _ => -1

def degreeCoeff : Coeff → ℤ
  | none => 0
  | some l => degreeLetter l

def degreeWord (u : Word) : ℤ := ((u.map fun a => degreeLetter a + 1).sum)

noncomputable def termTensor (a : Coeff) (u v : Word) :
    (Coeff →₀ K) ⊗[K] (TensorBar ⊗[K] TensorBar) :=
  Finsupp.single a 1 ⊗ₜ[K] (DirectSum.lof K ℕ TensorPower u.length
    (PiTensorProduct.tprod K fun i : Fin u.length => Finsupp.single (u.get i) 1) ⊗ₜ[K]
  DirectSum.lof K ℕ TensorPower v.length
    (PiTensorProduct.tprod K fun i : Fin v.length => Finsupp.single (v.get i) 1))

/-- The coordinate and word laws for the genuine augmented DGA and its Hirsch twisting cochain. -/
def algebraLaws : Prop :=
  (∀ p q r : Coordinate, mulCoordinate (mulCoordinate p q) r =
    mulCoordinate p (mulCoordinate q r)) ∧
  (∀ p : Coordinate, mulCoordinate unitCoordinate p = p ∧ mulCoordinate p unitCoordinate = p) ∧
  (∀ p q : Coordinate, diffCoordinate (mulCoordinate p q) =
    mulCoordinate (diffCoordinate p) q + mulCoordinate p (diffCoordinate q)) ∧
  (∀ p : Coordinate, diffCoordinate (diffCoordinate p) = 0) ∧
  (∀ p q : Coordinate, mulCoordinate p q none = p none * q none) ∧
  (∀ p : Coordinate, diffCoordinate p none = 0) ∧
  (∀ a b, mulCoordinate (Finsupp.single a 1) (Finsupp.single b 1) = emit (coeffMult a b)) ∧
  (∀ a, diffCoordinate (Finsupp.single a 1) = emit (coeffDiff a)) ∧
  (∀ a b c, coeffMult a b = some c → degreeCoeff a + degreeCoeff b = degreeCoeff c) ∧
  (∀ a b, coeffDiff a = some b → degreeCoeff a - 1 = degreeCoeff b) ∧
  (∀ u v c, e u v = some c → degreeWord u + degreeWord v - 1 = degreeLetter c)

noncomputable def wordTensor (u : Word) : TensorBar :=
  DirectSum.lof K ℕ TensorPower u.length
    (PiTensorProduct.tprod K fun i : Fin u.length => Finsupp.single (u.get i) 1)

theorem main :
    algebraLaws ∧
    (∀ u v : Word, curvature u v = 0) ∧
    (∀ u v w : Word, assocLeft u v w = assocRight u v w) ∧
    (∀ u : Word, splits u = (List.range (u.length+1)).map (fun i => (u.take i, u.drop i))) ∧
    (∃ ε : (Coeff →₀ K) ≃ₗ[K] Coordinate, ∀ a i, ε a i = a i) ∧
    (∃ τ : TensorBar ≃ₗ[K] (Word →₀ K), ∀ u, τ (wordTensor u) = Finsupp.single u 1) ∧
    (∃ τ : ((Coeff →₀ K) ⊗[K] (TensorBar ⊗[K] TensorBar)) ≃ₗ[K] (Term →₀ K),
      ∀ a u v, τ (termTensor a u v) = Finsupp.single (a, u, v) 1) ∧
    (let witness : Term →₀ K := Finsupp.single (none, [x], [y]) 1
     printed (printed witness) = Finsupp.single (some z, [], []) 1 ∧
     printed (printed witness) ≠ 0 ∧ corrected (corrected witness) = 0) := by
  sorry

end OMA.S_mo_315537
