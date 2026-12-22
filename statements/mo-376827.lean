import Mathlib

/-!
# A counterexample to the Demazure multiplicity equality
Source: https://mathoverflow.net/questions/376827

The question asks whether the common kernel dimension on a Demazure weight space always
agrees with the corresponding number of elements of the Demazure crystal. The answer is
no: take type A₂, λ = ν = ω₁, μ = ω₁ + ω₂ and w = s₁ s₂. The two numbers are 0 and 1.

The adjoint module of the complex special linear Lie algebra realizes V(μ). Its extremal
vector of weight wμ = −α₁ is E₂₁. The Demazure module is generated from it by the two
positive simple-root operators. The zero-weight space is cut out by the two simple
coroot operators. For λ = ω₁ the conditions are the square of the first raising
operator and the first power of the second. On the crystal side the semistandard tableau
model for μ has shape (2,1), with far-eastern reading order. Its Demazure crystal is
obtained from the highest tableau by the second lowering string followed by the first.
The theorem evaluates both multiplicities for this instance. The question page gives no
answer. There is no classification of the equality for other parameters here.
-/

namespace OMA.S_mo_376827

abbrev Sl3 := LieAlgebra.SpecialLinear.sl (Fin 3) ℂ

noncomputable def e1 : Sl3 := LieAlgebra.SpecialLinear.single 0 1 (by decide) 1
noncomputable def e2 : Sl3 := LieAlgebra.SpecialLinear.single 1 2 (by decide) 1
noncomputable def extremal : Sl3 := LieAlgebra.SpecialLinear.single 1 0 (by decide) 1
noncomputable def h1 : Sl3 := LieAlgebra.SpecialLinear.singleSubSingle 0 1 1
noncomputable def h2 : Sl3 := LieAlgebra.SpecialLinear.singleSubSingle 1 2 1

noncomputable def ad (a : Sl3) : Sl3 →ₗ[ℂ] Sl3 := LieAlgebra.ad ℂ Sl3 a

noncomputable def demazureModule : Submodule ℂ Sl3 :=
  sInf {U | extremal ∈ U ∧
    (∀ x ∈ U, ad e1 x ∈ U) ∧ (∀ x ∈ U, ad e2 x ∈ U)}

noncomputable def moduleMultiplicity : ℕ :=
  Module.finrank ℂ (demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
    ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) : Submodule ℂ Sl3)

/-- Entries in the order: right cell, top left cell, bottom left cell. Both colors and
entries have been shifted down by one from the usual alphabet 1, 2, 3. -/
abbrev Word := Fin 3 → Fin 3

/-- `(unmatched + positions, unmatched − positions)`, both in reversed reading order.
Cancel a `+` with a later `−`, where `+` is an i and `−` is an i+1. -/
def signature (i : Fin 2) (t : Word) : List (Fin 3) × List (Fin 3) :=
  (List.finRange 3).foldl (fun (plus, minus) position =>
    if (t position).val = i.val then (position :: plus, minus)
    else if (t position).val = i.val + 1 then
      match plus with
      | [] => ([], position :: minus)
      | _ :: rest => (rest, minus)
    else (plus, minus)) ([], [])

def lower (i : Fin 2) (t : Word) : Option Word :=
  ((signature i t).1.reverse.head?).map (fun p => Function.update t p i.succ)

def raise (i : Fin 2) (t : Word) : Option Word :=
  ((signature i t).2.head?).map (fun p => Function.update t p i.castSucc)

def lowerTimes (i : Fin 2) (k : ℕ) (t : Option Word) : Option Word :=
  (fun u => u.bind (lower i))^[k] t

def highest : Word := ![0, 0, 1]

/-- A single-color string has length at most three, since a step replaces a letter i by
an i+1 and the tableau has three cells. -/
def demazureCrystal : Finset Word :=
  Finset.univ.filter (fun t => t 1 ≤ t 0 ∧ t 1 < t 2 ∧
    (List.range 4).any (fun a => (List.range 4).any (fun b =>
      lowerTimes 0 a (lowerTimes 1 b (some highest)) == some t)))

def crystalMultiplicity : ℕ :=
  (demazureCrystal.filter (fun t => t 0 ≠ t 1 ∧ t 0 ≠ t 2 ∧ t 1 ≠ t 2 ∧
    (raise 0 t).bind (raise 0) = none ∧ raise 1 t = none)).card

theorem main : moduleMultiplicity = 0 ∧ crystalMultiplicity = 1 := by
  sorry

end OMA.S_mo_376827
