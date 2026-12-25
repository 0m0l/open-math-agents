import Mathlib

/-!
# Kazhdan–Lusztig Polynomials of Dihedral Coxeter Groups Equal `1`

Source: https://mathoverflow.net/questions/30223

This file formalizes the classical theorem cited in the background of
MathOverflow 30223: for every dihedral Coxeter group `W = I₂(m)` (`m ≥ 2` finite
or `m = ∞`), every Kazhdan–Lusztig polynomial `P_{x, w}(q)` with `x ≤ w` in
Bruhat order is identically equal to `1` (and hence has non-negative coefficients).

Specifically, for every `m : Option ℕ` with `∀ M, m = some M → 2 ≤ M`:
1. **Canonical model `Dihedral m`:** Elements are `e` (length `0`) and alternating
   words `(k, start)` (`1 ≤ k`, bounded by `M` when `m = some M`, with the unique
   longest element `(M, false)` representing `s_M = t_M`). Left multiplication by
   either simple reflection `a : Bool` (`false = s`, `true = t`) is an involution
   that changes length by `±1`, and every non-identity element has a left descent.
2. **Bruhat order and `R`-polynomials:** With `bruhat x w ↔ x = w ∨ len x < len w`,
   define `klR m x w : Polynomial ℤ` and prove that it satisfies the exact
   Kazhdan–Lusztig `R`-polynomial recurrence for every simple reflection `a` with
   `len (mulLeft m a w) < len w`:
   - `klR m w w = 1`,
   - `¬ bruhat x w → klR m x w = 0`,
   - if `len (mulLeft m a x) < len x`, then `klR m x w = klR m (mulLeft m a x) (mulLeft m a w)`,
   - if `len x < len (mulLeft m a x)`, then
     `klR m x w = X * klR m (mulLeft m a x) (mulLeft m a w) + (X - 1) * klR m x (mulLeft m a w)`.
   Moreover, for `x < w` with `d = len w - len x`, `klR m x w = klRPoly d`
   (the alternating polynomial `∑_{i=0}^{d-1} (-1)^i X^{d-1-i} * (X - 1)`), and
   `∑_{y ∈ [x, w]} klR m x y = X^{len w - len x}`.
3. **Kazhdan–Lusztig polynomials (`P_{x, w} = 1`):** Define `klBar d p` as the
   degree-`d` reciprocal `q^d p(q⁻¹)` (`∑_{i=0}^d (p.coeff i) X^{d - i}`), and define
   `IsKLSystem m P` by the exact Kazhdan–Lusztig defining axioms:
   - `P w w = 1`,
   - `¬ bruhat x w → P x w = 0`,
   - `x ≠ w → bruhat x w → 2 * (P x w).natDegree < len w - len x`,
   - `bruhat x w → klBar (len w - len x) (P x w) = ∑ y ∈ [x, w], klR m x y * P y w`.
   Prove **existence and uniqueness**: `fun x w => if bruhat x w then 1 else 0`
   satisfies `IsKLSystem m`, every `P` satisfying `IsKLSystem m` equals `1` on
   all `x ≤ w` (and `0` otherwise), and all its coefficients are non-negative.

Conventions:
- Uses `Polynomial ℤ`, `Finset`, and `Option ℕ` from Mathlib.

What is not stated:
- The open problem of constructing geometric analogues of flag varieties, Schubert
  varieties, or intersection cohomology for `p`-compact groups (and positivity of
  Kazhdan–Lusztig polynomials for `H₃, H₄` or arbitrary Coxeter groups) is not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_30223

/-- Underlying alternating-word tag for dihedral Coxeter groups. -/
inductive DihedralRaw : Type
  | e : DihedralRaw
  | word : ℕ → Bool → DihedralRaw
  deriving DecidableEq

/-- Length of a raw dihedral word (`e` has length `0`, `word k _` has length `k + 1`). -/
def rawLen : DihedralRaw → ℕ
  | .e => 0
  | .word k _ => k + 1

/-- Valid canonical elements of the dihedral Coxeter group `I₂(m)` (`none` = `D_∞`). -/
def isDihedralElem (m : Option ℕ) : DihedralRaw → Prop
  | .e => True
  | .word k b => ∀ M, m = some M → k + 1 ≤ M ∧ (k + 1 = M → b = false)

instance (m : Option ℕ) (w : DihedralRaw) : Decidable (isDihedralElem m w) := by
  cases w with
  | e => exact isTrue trivial
  | word k b =>
    cases m with
    | none => exact isTrue (fun _ h => by cases h)
    | some M =>
      dsimp [isDihedralElem]
      exact decidable_of_iff (k + 1 ≤ M ∧ (k + 1 = M → b = false))
        ⟨fun h M' hM => by cases hM; exact h, fun h => h M rfl⟩

/-- Canonical representative type of `I₂(m)`. -/
abbrev Dihedral (m : Option ℕ) : Type := { w : DihedralRaw // isDihedralElem m w }

/-- Left multiplication by a simple reflection (`false = s`, `true = t`) on raw words. -/
def mulLeftRaw (m : Option ℕ) (a : Bool) : DihedralRaw → DihedralRaw
  | .e => .word 0 a
  | .word 0 b =>
    if a = b then .e
    else if m = some 2 then .word 1 false
    else .word 1 a
  | .word (k + 1) b =>
    if m = some (k + 2) then .word k (!a)
    else if a = b then .word k (!b)
    else if m = some (k + 3) then .word (k + 2) false
    else .word (k + 2) a

/-- Bruhat order on `Dihedral m`: `x ≤ w ↔ x = w ∨ len x < len w`. -/
def bruhat {m : Option ℕ} (x w : Dihedral m) : Prop :=
  x = w ∨ rawLen x.1 < rawLen w.1

instance {m : Option ℕ} (x w : Dihedral m) : Decidable (bruhat x w) := by
  unfold bruhat; infer_instance

/-- Finite Bruhat interval `[x, w] = { y ∈ Dihedral m | x ≤ y ≤ w }`. -/
def bruhatInterval (m : Option ℕ) (x w : Dihedral m) : Finset (Dihedral m) :=
  let rawSet : Finset DihedralRaw :=
    (Finset.range (rawLen w.1 + 1)).biUnion fun len =>
      match len with
      | 0 => {DihedralRaw.e}
      | k + 1 => {DihedralRaw.word k false, DihedralRaw.word k true}
  rawSet.attach.filterMap
    (fun r => if h : isDihedralElem m r.1 then
      let y : Dihedral m := ⟨r.1, h⟩
      if bruhat x y ∧ bruhat y w then some y else none
     else none)
    (by
      intro a b c ha hb
      split_ifs at ha hb <;> simp_all [Subtype.ext_iff])

/-- Alternating helper polynomial `S(d) = ∑_{i=0}^{d-1} (-1)^i X^{d-1-i}`. -/
noncomputable def klS : ℕ → Polynomial ℤ
  | 0 => 0
  | d + 1 => Polynomial.X * klS d + (-1 : Polynomial ℤ) ^ d

/-- Closed-form dihedral `R`-polynomial `R(d)` (`1` at `0`, `(X - 1) * S(d)` for `d ≥ 1`). -/
noncomputable def klRPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | d + 1 => (Polynomial.X - 1) * klS (d + 1)

/-- Kazhdan–Lusztig `R`-polynomial of `I₂(m)`. -/
noncomputable def klR {m : Option ℕ} (x w : Dihedral m) : Polynomial ℤ :=
  if bruhat x w then klRPoly (rawLen w.1 - rawLen x.1) else 0

/-- Degree-`d` reciprocal bar operator `p ↦ X^d p(X⁻¹)` on `Polynomial ℤ`. -/
noncomputable def klBar (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)

/-- Exact Kazhdan–Lusztig defining axioms for a polynomial family `P` on `I₂(m)`. -/
def IsKLSystem (m : Option ℕ) (P : Dihedral m → Dihedral m → Polynomial ℤ) : Prop :=
  (∀ w, P w w = 1) ∧
  (∀ x w, ¬ bruhat x w → P x w = 0) ∧
  (∀ x w, x ≠ w → bruhat x w → 2 * (P x w).natDegree < rawLen w.1 - rawLen x.1) ∧
  (∀ x w, bruhat x w →
    klBar (rawLen w.1 - rawLen x.1) (P x w) =
      ∑ y ∈ bruhatInterval m x w, klR x y * P y w)

/-- Left-multiplication involution and descent existence, exact Kazhdan–Lusztig `R`-recurrence,
interval sum `∑_{x ≤ y ≤ w} R_{x,y} = X^{ℓ(w)-ℓ(x)}`, existence and uniqueness of the
Kazhdan–Lusztig polynomials `P_{x,w} = 1` for all `x ≤ w`, and non-negativity of all
coefficients for every dihedral Coxeter group `I₂(m)` (`m ≥ 2` or `m = ∞`). -/
theorem main : ∀ (m : Option ℕ), (∀ M, m = some M → 2 ≤ M) → (∀ a : Bool, ∀ w : Dihedral m, ∃ aw : Dihedral m, aw.1 = mulLeftRaw m a w.1 ∧ mulLeftRaw m a aw.1 = w.1 ∧ (rawLen aw.1 + 1 = rawLen w.1 ∨ rawLen w.1 + 1 = rawLen aw.1)) ∧ (∀ w : Dihedral m, w.1 ≠ DihedralRaw.e → ∃ a : Bool, rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1) ∧ (∀ (x w : Dihedral m) (a : Bool), rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1 → ∀ (aw ax : Dihedral m), aw.1 = mulLeftRaw m a w.1 → ax.1 = mulLeftRaw m a x.1 → klR x w = if rawLen ax.1 < rawLen x.1 then klR ax aw else Polynomial.X * klR ax aw + (Polynomial.X - 1) * klR x aw) ∧ (∀ x w : Dihedral m, bruhat x w → ∑ y ∈ bruhatInterval m x w, klR x y = Polynomial.X ^ (rawLen w.1 - rawLen x.1)) ∧ IsKLSystem m (fun x w => if bruhat x w then 1 else 0) ∧ (∀ P, IsKLSystem m P → ∀ x w : Dihedral m, P x w = if bruhat x w then 1 else 0) ∧ (∀ P, IsKLSystem m P → ∀ x w : Dihedral m, bruhat x w → ∀ i : ℕ, 0 ≤ (P x w).coeff i) := by sorry

end OMA.S_mo_30223
