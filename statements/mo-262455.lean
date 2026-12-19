import Mathlib

/-!
# Reversing only the mixed signs can annihilate a KLR idempotent

Source: https://mathoverflow.net/questions/262455

Scope: the explicit question of whether the displayed presentation may be
used with just the two mixed signs reversed. The statement gives a negative
answer at quantum characteristic three, three strands, over the field of
five elements. It uses the free algebra on the original word idempotents,
dots, and crossings with the stated relations. The closing idempotent is
understood on both sides of the wordwise braid relation, as in the
Brundan--Kleshchev presentation. The two presentations differ only in
the two mixed constants. The named (1,0,1) idempotent vanishes after the
change while surviving in the original presentation.
-/

open scoped BigOperators

namespace OMA.S_mo_262455

abbrev Coeff := ZMod 5
abbrev Word := Fin 3 → ZMod 3

inductive Gen
  | idem (w : Word)
  | dot (i : Fin 3)
  | cross (i : Fin 2)

inductive Relation
  | orthogonal (v w : Word)
  | unit
  | dotIdem (i : Fin 3) (w : Word)
  | crossIdem (i : Fin 2) (w : Word)
  | dots (i j : Fin 3)
  | far (i : Fin 2)
  | mixedLeft (i : Fin 2) (w : Word)
  | mixedRight (i : Fin 2) (w : Word)
  | quadratic (i : Fin 2) (w : Word)
  | braid (w : Word)
  deriving Fintype

def swap (i : Fin 2) (w : Word) : Word :=
  w ∘ Equiv.swap i.castSucc i.succ

def farIndex (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0

def quadraticCoeff {A : Type*} [Ring A] (g : Gen → A) (i : Fin 2) (w : Word) : A :=
  let u := w i.castSucc
  let v := w i.succ
  let d := g (.dot i.succ) - g (.dot i.castSucc)
  if u = v then 0 else if u = v + 1 then d else if v = u + 1 then -d else 1

def braidCoeff (w : Word) : ℤ :=
  if w 0 = w 2 ∧ w 0 = w 1 + 1 then 1
  else if w 0 = w 2 ∧ w 1 = w 0 + 1 then -1 else 0

def defect {A : Type*} [Ring A] (s : ℤ) (g : Gen → A) : Relation → A
  | .orthogonal v w => g (.idem v) * g (.idem w) - if v = w then g (.idem w) else 0
  | .unit => (∑ w : Word, g (.idem w)) - 1
  | .dotIdem i w => g (.dot i) * g (.idem w) - g (.idem w) * g (.dot i)
  | .crossIdem i w => g (.cross i) * g (.idem w) - g (.idem (swap i w)) * g (.cross i)
  | .dots i j => g (.dot i) * g (.dot j) - g (.dot j) * g (.dot i)
  | .far i =>
    g (.cross i) * g (.dot (farIndex i)) - g (.dot (farIndex i)) * g (.cross i)
  | .mixedLeft i w =>
    (g (.dot i.castSucc) * g (.cross i) - g (.cross i) * g (.dot i.succ) -
      if w i.castSucc = w i.succ then (s : A) else 0) * g (.idem w)
  | .mixedRight i w =>
    (g (.dot i.succ) * g (.cross i) - g (.cross i) * g (.dot i.castSucc) +
      if w i.castSucc = w i.succ then (s : A) else 0) * g (.idem w)
  | .quadratic i w =>
    (g (.cross i) * g (.cross i) - quadraticCoeff g i w) * g (.idem w)
  | .braid w =>
    (g (.cross 0) * g (.cross 1) * g (.cross 0) -
      g (.cross 1) * g (.cross 0) * g (.cross 1) - (braidCoeff w : A)) * g (.idem w)

def definingRelation (s : ℤ) (x y : FreeAlgebra Coeff Gen) : Prop :=
  ∃ r : Relation, x = defect s (FreeAlgebra.ι Coeff) r ∧ y = 0

abbrev Presented (s : ℤ) := RingQuot (definingRelation s)

noncomputable def named (s : ℤ) (g : Gen) : Presented s :=
  RingQuot.mkAlgHom Coeff (definingRelation s) (FreeAlgebra.ι Coeff g)

def alternating : Word := ![1, 0, 1]

theorem main :
    named 1 (.idem alternating) = 0 ∧ named (-1) (.idem alternating) ≠ 0 := by
  sorry

end OMA.S_mo_262455
