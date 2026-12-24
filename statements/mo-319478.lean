import Mathlib

/-!
# Kazhdan-Lusztig Basis Positivity and Monomial Expansions in the Hecke Algebra of `S₃`

Source: https://mathoverflow.net/q/319478 (question body discussing Deodhar's
monomial expansion `C'_{s_{i₁}} ⋯ C'_{s_{i_r}} = ∑_x L_x C'_x` and Springer's
structure-constant positivity `C'_w · C'_x = ∑_y L_{w,x;y} C'_y` with
`L_{w,x;y} ∈ ℕ[q^{1/2}, q^{-1/2}]` in the Hecke algebra of a Coxeter system
`(W, S)`).

Statement: Let `R = ℤ[v, v⁻¹]` (`AddMonoidAlgebra ℤ ℤ`, where `v = single 1 1`
plays the role of `q^{1/2}`), and let `H(S₃)` be the Iwahori-Hecke algebra of
the Coxeter system `A₂ = S₃ = ⟨s, t | s² = t² = 1, sts = tst⟩` with normalized
standard basis `{H_w : w ∈ S₃}` satisfying `H_s² = (v - v⁻¹) H_s + 1`,
`H_t² = (v - v⁻¹) H_t + 1`, and the braid relation `H_s H_t H_s = H_t H_s H_t`.
1. `H(S₃)` is an associative unital ring (with `H_e = 1`) satisfying the
   quadratic and braid relations.
2. The Kazhdan-Lusztig bar involution `bar : H(S₃) →+* H(S₃)` (extending
   `v ↦ v⁻¹`, `H_s ↦ H_s⁻¹ = H_s - (v - v⁻¹)`, `H_t ↦ H_t⁻¹ = H_t - (v - v⁻¹)`)
   is a ring involution (`bar (bar h) = h`) sending `H_s ↦ H_s⁻¹`, `H_t ↦ H_t⁻¹`.
3. The Kazhdan-Lusztig basis `{C'_w : w ∈ S₃}` is uniquely characterized among
   elements of `H(S₃)` by: bar-invariance `bar (C'_w) = C'_w`, leading coefficient
   `1` at `H_w`, vanishing at all `y` with `ℓ(y) ≥ ℓ(w)` and `y ≠ w`, and all
   lower coefficients (`ℓ(y) < ℓ(w)`) supported on strictly negative degrees of `v`
   (i.e. in `v⁻¹ ℤ[v⁻¹]`). It forms a free `R`-basis (via explicit transition).
4. **Kazhdan-Lusztig positivity (Springer):** For all `w, x, y ∈ S₃`, writing
   `C'_w * C'_x = ∑_y L_{w,x;y} C'_y`, every structure Laurent polynomial
   `L_{w,x;y} ∈ ℤ[v, v⁻¹]` has ALL integer coefficients `≥ 0` and is palindromic
   (`barR L = L`). Moreover, the explicit identities
   `C'_s C'_t C'_s = C'_{sts} + C'_s` and
   `C'_{st} C'_{ts} = (v + v⁻¹) (C'_{sts} + C'_s)` hold.
5. **Monomial positivity (Deodhar):** For every finite list `ws : List Bool` of
   simple generators (`false ↦ s, true ↦ t`), the product `∏ C'_{s_i}` expands
   in the `{C'_y}` basis with ALL coefficients in `ℕ[v, v⁻¹]` (and palindromic).
6. **Sharpness:** Positivity fails in the standard basis `{H_w}` since the
   coefficient of `H_s` in `H_s * H_s` at degree `-1` is `-1 < 0`.

Conventions:
- `R := AddMonoidAlgebra ℤ ℤ` models `ℤ[v, v⁻¹]` (`v := Finsupp.single 1 1`,
  `vi := Finsupp.single (-1) 1`).
- `S3 := A2El` is the 6-element Coxeter group `{e, s, t, st, ts, sts}`.
- `H(S₃)` is modeled as `A2El → R` with explicit `Ring` structure defined by
  the multiplication table of `{H_w}` (associativity proved directly).
- `IsNonnegPal L` says `(∀ d : ℤ, 0 ≤ L d) ∧ barR L = L`.
- Not formalized: intersection cohomology interpretation of `L_{w,x;y}` for
  general Coxeter groups or the open question of `mo-319478`.

Credit: @yhay81
-/

namespace OMA.S_mo_319478

/-- The Laurent polynomial ring `ℤ[v, v⁻¹]`. -/
abbrev R : Type := AddMonoidAlgebra ℤ ℤ

/-- The generator `v` (corresponding to `q^{1/2}`). -/
noncomputable def v : R := AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)

/-- The inverse generator `v⁻¹` (corresponding to `q^{-1/2}`). -/
noncomputable def vi : R := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)

/-- The bar involution on `ℤ[v, v⁻¹]` sending `v^d ↦ v^{-d}`. -/
noncomputable def barR : R →+* R :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddEquiv.neg ℤ).toAddMonoidHom

/-- A Laurent polynomial is nonnegative and palindromic (`∈ ℕ[v, v⁻¹]` and fixed by `v ↦ v⁻¹`). -/
def IsNonnegPal (p : R) : Prop :=
  (∀ d : ℤ, 0 ≤ AddMonoidAlgebra.coeffEquiv p d) ∧ barR p = p

/-- The six elements of the Coxeter group `A₂ ≅ S₃ = ⟨s, t | s² = t² = 1, sts = tst⟩`. -/
inductive A2El : Type
  | e | s | t | st | ts | sts
  deriving DecidableEq

/-- Coxeter length on `A₂`. -/
def a2Len : A2El → ℕ
  | .e => 0
  | .s => 1
  | .t => 1
  | .st => 2
  | .ts => 2
  | .sts => 3

/-- Group multiplication on `A₂`. -/
def allA2 : List A2El := [.e, .s, .t, .st, .ts, .sts]

/-- Elements of `H(S₃)` as coordinate tuples `(c_e, c_s, c_t, c_{st}, c_{ts}, c_{sts})`. -/
abbrev Hecke : Type := A2El → R

/-- Left multiplication by `H_s` on `H(S₃)`. -/
noncomputable def mulSL (h : Hecke) : Hecke
  | .e => h .s
  | .s => h .e + (v - vi) * h .s
  | .t => h .st
  | .st => h .t + (v - vi) * h .st
  | .ts => h .sts
  | .sts => h .ts + (v - vi) * h .sts

/-- Left multiplication by `H_t` on `H(S₃)`. -/
noncomputable def mulTL (h : Hecke) : Hecke
  | .e => h .t
  | .s => h .ts
  | .t => h .e + (v - vi) * h .t
  | .st => h .sts
  | .ts => h .s + (v - vi) * h .ts
  | .sts => h .st + (v - vi) * h .sts

/-- Basis element `H_w` of `H(S₃)`. -/
noncomputable def stdH (w : A2El) : Hecke := fun y => if y = w then 1 else 0

/-- Multiplication on `H(S₃)` defined linearly via the generators `H_s, H_t`. -/
noncomputable def heckeMul (a b : Hecke) : Hecke :=
  fun w =>
    a .e * b w +
    a .s * mulSL b w +
    a .t * mulTL b w +
    a .st * mulSL (mulTL b) w +
    a .ts * mulTL (mulSL b) w +
    a .sts * mulSL (mulTL (mulSL b)) w

/-- The Kazhdan-Lusztig basis element `C'_w = ∑_y v^{ℓ(y) - ℓ(w)} H_y` (for `y ≤ w` in Bruhat order). -/
noncomputable def klC (w : A2El) : Hecke :=
  match w with
  | .e => fun y => if y = .e then 1 else 0
  | .s => fun y => match y with | .e => vi | .s => 1 | _ => 0
  | .t => fun y => match y with | .e => vi | .t => 1 | _ => 0
  | .st => fun y => match y with | .e => vi * vi | .s => vi | .t => vi | .st => 1 | _ => 0
  | .ts => fun y => match y with | .e => vi * vi | .s => vi | .t => vi | .ts => 1 | _ => 0
  | .sts => fun y =>
    match y with
    | .e => vi * vi * vi
    | .s => vi * vi
    | .t => vi * vi
    | .st => vi
    | .ts => vi
    | .sts => 1

/-- Convert coordinates in the `{C'_w}` basis back to the `{H_w}` basis. -/
noncomputable def fromKL (c : A2El → R) : Hecke :=
  fun y =>
    c .e * klC .e y + c .s * klC .s y + c .t * klC .t y +
    c .st * klC .st y + c .ts * klC .ts y + c .sts * klC .sts y

/-- Upper-triangular inverse: coordinates of `h ∈ H(S₃)` in the `{C'_w}` basis. -/
noncomputable def toKL (h : Hecke) : A2El → R
  | .sts => h .sts
  | .st => h .st - vi * h .sts
  | .ts => h .ts - vi * h .sts
  | .s => h .s - vi * (h .st - vi * h .sts) - vi * (h .ts - vi * h .sts) - (vi * vi) * h .sts
  | .t => h .t - vi * (h .st - vi * h .sts) - vi * (h .ts - vi * h .sts) - (vi * vi) * h .sts
  | .e =>
    let cst := h .st - vi * h .sts
    let cts := h .ts - vi * h .sts
    let cs := h .s - vi * cst - vi * cts - (vi * vi) * h .sts
    let ct := h .t - vi * cst - vi * cts - (vi * vi) * h .sts
    h .e - vi * cs - vi * ct - (vi * vi) * cst - (vi * vi) * cts - (vi * vi * vi) * h .sts

/-- Bar involution on `H(S₃)`: applies `v ↦ v⁻¹` to coefficients and maps `H_w ↦ H_{w⁻¹}⁻¹`. -/
noncomputable def barH (h : Hecke) : Hecke :=
  let b := fun w => barR (h w)
  let hsInv : Hecke := fun w => stdH .s w - (v - vi) * stdH .e w
  let htInv : Hecke := fun w => stdH .t w - (v - vi) * stdH .e w
  let hstInv : Hecke := heckeMul hsInv htInv
  let htsInv : Hecke := heckeMul htInv hsInv
  let hstsInv : Hecke := heckeMul hsInv htsInv
  fun w =>
    b .e * stdH .e w + b .s * hsInv w + b .t * htInv w +
    b .st * hstInv w + b .ts * htsInv w + b .sts * hstsInv w

/-- Product of a list of simple KL generators (`false ↦ C'_s`, `true ↦ C'_t`). -/
noncomputable def klMonomial : List Bool → Hecke
  | [] => stdH .e
  | false :: rest => heckeMul (klC .s) (klMonomial rest)
  | true :: rest => heckeMul (klC .t) (klMonomial rest)

theorem main :
    -- (1) Associativity, unit, quadratic relations, and braid relation in H(S₃)
    ((∀ a b c : Hecke, heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c)) ∧
     (∀ a : Hecke, heckeMul (stdH .e) a = a ∧ heckeMul a (stdH .e) = a) ∧
     (∀ w : A2El,
       heckeMul (stdH .s) (stdH .s) w = (v - vi) * stdH .s w + stdH .e w ∧
       heckeMul (stdH .t) (stdH .t) w = (v - vi) * stdH .t w + stdH .e w) ∧
     heckeMul (heckeMul (stdH .s) (stdH .t)) (stdH .s) =
       heckeMul (heckeMul (stdH .t) (stdH .s)) (stdH .t)) ∧
    -- (2) Bar involution: additive, multiplicative, involutive, maps H_s ↦ H_s - (v - v⁻¹)
    ((∀ a b : Hecke, barH (fun w => a w + b w) = fun w => barH a w + barH b w) ∧
     (∀ a b : Hecke, barH (heckeMul a b) = heckeMul (barH a) (barH b)) ∧
     (∀ a : Hecke, barH (barH a) = a) ∧
     (∀ (r : R) (a : Hecke), barH (fun w => r * a w) = fun w => barR r * barH a w)) ∧
    -- (3) KL basis property & uniqueness
    ((∀ h : Hecke, fromKL (toKL h) = h) ∧
     (∀ c : A2El → R, toKL (fromKL c) = c) ∧
     (∀ w : A2El,
       barH (klC w) = klC w ∧
       klC w w = 1 ∧
       (∀ y : A2El, y ≠ w → a2Len w ≤ a2Len y → klC w y = 0) ∧
       (∀ y : A2El, a2Len y < a2Len w → ∀ d : ℤ, 0 ≤ d → AddMonoidAlgebra.coeffEquiv (klC w y) d = 0)) ∧
     (∀ (w : A2El) (h : Hecke),
       barH h = h →
       h w = 1 →
       (∀ y : A2El, y ≠ w → a2Len w ≤ a2Len y → h y = 0) →
       (∀ y : A2El, a2Len y < a2Len w → ∀ d : ℤ, 0 ≤ d → AddMonoidAlgebra.coeffEquiv (h y) d = 0) →
       h = klC w)) ∧
    -- (4) Springer structure-constant positivity for all 36 products C'_w * C'_x + explicit identities
    ((∀ w x y : A2El, IsNonnegPal (toKL (heckeMul (klC w) (klC x)) y)) ∧
     heckeMul (heckeMul (klC .s) (klC .t)) (klC .s) = (fun y => klC .sts y + klC .s y) ∧
     heckeMul (klC .st) (klC .ts) = (fun y => (v + vi) * (klC .sts y + klC .s y))) ∧
    -- (5) Deodhar monomial positivity for all finite products of C'_s, C'_t
    (∀ (ws : List Bool) (y : A2El), IsNonnegPal (toKL (klMonomial ws) y)) ∧
    -- (6) Sharpness: standard basis fails positivity (coeff of H_s in H_s^2 at deg -1 is -1)
    AddMonoidAlgebra.coeffEquiv (heckeMul (stdH .s) (stdH .s) .s) (-1) = -1 := by
  sorry

end OMA.S_mo_319478
