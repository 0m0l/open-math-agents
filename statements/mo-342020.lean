import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm

/-!
# Statement of `mo-342020`: Monotonicity Theorem of Inverse Kazhdan–Lusztig Polynomials

Reference: https://mathoverflow.net/questions/342020

For a Coxeter group `W`, the Kazhdan–Lusztig polynomials `P_{x, w}(q) ∈ ℤ[q]` and the
inverse Kazhdan–Lusztig polynomials `Q_{x, w}(q) ∈ ℤ[q]` are related by the inversion identity
`∑_{x ≤ y ≤ z} (-1)^{ℓ(y) - ℓ(x)} P_{x, y}(q) Q_{y, z}(q) = δ_{x, z}`.
When `W` is finite with longest element `w_0`, duality `Q_{x, w}(q) = P_{w_0 w, w_0 x}(q)`
translates Björner–Ekedahl's coefficientwise monotonicity `P^i_{x, z} ≥ P^i_{y, z}` (for
`x ≤ y ≤ z`) into inverse monotonicity `Q^i_{x, z} ≥ Q^i_{x, y}` (for `x ≤ y ≤ z`).
The MathOverflow question asks whether this monotonicity theorem for `Q_{x, w}` continues
to hold without finiteness, in particular for infinite affine Weyl groups.

Our main theorem formalizes:
1. Longest element `w_0` on `S_n` (all `n`): involution, length complementarity
   `ℓ(w_0 x) + ℓ(x) = n(n - 1)/2`, and Bruhat order reversal `x ≤ y ↔ w_0 y ≤ w_0 x`.
2. General Kazhdan–Lusztig inversion algebra on `S_n` (all `n`): existence and uniqueness
   of `Q` for any unitriangular `P`, left-right inversion symmetry, and the exact
   Björner–Ekedahl duality-to-monotonicity equivalence `P`-monotonicity `↔` `Q`-monotonicity.
3. General ordinary Hecke bar-basis `IsBarBasis` and Kazhdan–Lusztig polynomial `IsKLPoly`
   uniqueness and Bruhat-support `P_{x, y} ≠ 0 → x ≤ y` on `S_n` (all `n`).
4. Complete `S_3` theory: exact `P`, `Q`, duality, inversion, and full monotonicity.
5. Complete `S_4` Kazhdan–Lusztig polynomials `klPolyS4` (all 576 pairs, including the 6
   singular `q + 1` entries): `IsBarBasis`, `IsKLPoly`, non-negativity, and full
   coefficientwise `P`-monotonicity `P^i_{y, z} ≤ P^i_{x, z}` for all `x ≤ y ≤ z`.
6. Complete `S_4` inverse Kazhdan–Lusztig polynomials: exact inversion `IsKLInversion`,
   duality `Q_{x, w} = P_{w_0 w, w_0 x}`, full coefficientwise `Q`-monotonicity
   `Q^i_{x, y} ≤ Q^i_{x, z}` for all `x ≤ y ≤ z`, and sharpness counterexample showing
   monotonicity in the first argument of `Q` fails (`Q_{1, z} = 1`, `Q_{y, z} = q + 1`).
7. Infinite affine Weyl group `Ã_1 = D_∞` (modeled on `Option (ℕ × Bool)`, genuinely
   infinite with no longest element `w_0`): complete `IsAffA1BarBasis`, `IsAffA1KLPoly`,
   `IsAffA1KLInversion` on finite Bruhat intervals, and the full infinite-group
   monotonicity theorem `Q^i_{x, y} ≤ Q^i_{x, z}` and `P^i_{y, z} ≤ P^i_{x, z}` for all
   `x ≤ y ≤ z` in `Ã_1`.
-/

namespace OMA.S_mo_342020

/-- The `i`-th simple transposition `s_i = (i, i + 1)` in `S_n`. -/
def simpleRefl {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- The longest element `w_0 ∈ S_n` reversing `0, …, n - 1`. -/
def longestPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

/-- The Coxeter length (inversion number) of a permutation `w ∈ S_n`. -/
def coxeterLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Strong Bruhat order on `S_n` via the Ehresmann–Deodhar rank-matrix criterion. -/
def BruhatLe {n : ℕ} (x y : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n,
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card

/-- Polynomial reversal `q^d p(q^{-1})` in `ℤ[q]` for a polynomial `p` of degree `≤ d`. -/
noncomputable def polyRev (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (d - k)

/-- The polynomial-cleared inverse Hecke operator `T̃_s = q T_s^{-1}` on the regular Hecke
algebra of `S_n`. -/
noncomputable def heckeTilde {n : ℕ} (s : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → Polynomial ℤ) (y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  let sy := simpleRefl s * y
  if coxeterLen sy < coxeterLen y then
    v sy
  else
    Polynomial.X * v sy + (1 - Polynomial.X) * v y

/-- `IsBarBasis B` states that `B y x = q^{ℓ(y)} [T_x] T̄_y` in the Hecke algebra of `S_n`. -/
def IsBarBasis {n : ℕ} (B : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) : Prop :=
  (∀ x : Equiv.Perm (Fin n), B 1 x = if x = 1 then 1 else 0) ∧
  (∀ y : Equiv.Perm (Fin n), ∀ s : Fin (n - 1),
    coxeterLen (simpleRefl s * y) < coxeterLen y →
    ∀ x : Equiv.Perm (Fin n), B y x = heckeTilde s (B (simpleRefl s * y)) x)

/-- `IsKLPoly B P` is the Kazhdan–Lusztig characterization of `P_{x, y}(q) ∈ ℤ[q]` on `S_n`. -/
def IsKLPoly {n : ℕ} (B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) : Prop :=
  ∀ y : Equiv.Perm (Fin n),
    P y y = 1 ∧
    (∀ x : Equiv.Perm (Fin n), x ≠ y → coxeterLen y ≤ coxeterLen x → P x y = 0) ∧
    (∀ x : Equiv.Perm (Fin n), coxeterLen x < coxeterLen y →
      ∀ d : ℕ, coxeterLen y - coxeterLen x ≤ 2 * d → (P x y).coeff d = 0) ∧
    (∀ x : Equiv.Perm (Fin n),
      ∑ z : Equiv.Perm (Fin n), polyRev (coxeterLen y - coxeterLen z) (P z y) * B z x = P x y)

/-- `IsKLInversion P Q` states that `Q` is the inverse Kazhdan–Lusztig polynomial matrix of `P`:
`Q_{x, z} = 0` outside Bruhat order, and for `x ≤ z`,
`∑_{x ≤ y ≤ z} (-1)^{ℓ(y) - ℓ(x)} P_{x, y}(q) Q_{y, z}(q) = δ_{x, z}`. -/
def IsKLInversion {n : ℕ}
    (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ) : Prop :=
  letI := Classical.decRel (BruhatLe (n := n))
  (∀ x z : Equiv.Perm (Fin n), ¬ BruhatLe x z → Q x z = 0) ∧
  (∀ x z : Equiv.Perm (Fin n), BruhatLe x z →
    ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
      ((-1 : Polynomial ℤ) ^ (coxeterLen y - coxeterLen x)) * P x y * Q y z =
        if x = z then 1 else 0)

/-- The explicit Kazhdan–Lusztig polynomial matrix `P_{x, y}(q)` on `S_4` (all 576 pairs,
with `P_{x, y} = q + 1` on the 6 singular pairs and `1` on all other Bruhat pairs). -/
noncomputable def klPolyS4 (x y : Equiv.Perm (Fin 4)) : Polynomial ℤ :=
  letI := Classical.decRel (BruhatLe (n := 4))
  let x0 := (x ⟨0, by omega⟩).val
  let x1 := (x ⟨1, by omega⟩).val
  let x2 := (x ⟨2, by omega⟩).val
  let x3 := (x ⟨3, by omega⟩).val
  let y0 := (y ⟨0, by omega⟩).val
  let y1 := (y ⟨1, by omega⟩).val
  let y2 := (y ⟨2, by omega⟩).val
  let y3 := (y ⟨3, by omega⟩).val
  if (y0 = 2 ∧ y1 = 3 ∧ y2 = 0 ∧ y3 = 1 ∧
      ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 0 ∧ x1 = 2 ∧ x2 = 1 ∧ x3 = 3))) ∨
     (y0 = 3 ∧ y1 = 1 ∧ y2 = 2 ∧ y3 = 0 ∧
      ((x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 3 ∧ x3 = 2) ∨
       (x0 = 1 ∧ x1 = 0 ∧ x2 = 2 ∧ x3 = 3) ∨ (x0 = 1 ∧ x1 = 0 ∧ x2 = 3 ∧ x3 = 2))) then
    Polynomial.X + 1
  else if BruhatLe x y then 1 else 0

/-- Coxeter length in the infinite affine Weyl group `Ã_1 = D_∞`, modeled on
`Option (ℕ × Bool)` (`none` is the identity, `some (k, false)` is `s_0 s_1 …` of length `k + 1`,
`some (k, true)` is `s_1 s_0 …` of length `k + 1`). -/
def affA1Len : Option (ℕ × Bool) → ℕ
  | none => 0
  | some (k, _) => k + 1

/-- Left multiplication by the affine simple reflection `s_b` (`b : Bool`) in `Ã_1 = D_∞`. -/
def affA1LeftMul (s : Bool) : Option (ℕ × Bool) → Option (ℕ × Bool)
  | none => some (0, s)
  | some (0, b) => if b = s then none else some (1, s)
  | some (k + 1, b) => if b = s then some (k, !b) else some (k + 2, s)

/-- Bruhat order in the infinite affine Weyl group `Ã_1 = D_∞`. -/
def affA1BruhatLe (x y : Option (ℕ × Bool)) : Prop :=
  x = y ∨ affA1Len x < affA1Len y

/-- The finite Bruhat interval `[x, z]` in the infinite affine Weyl group `Ã_1 = D_∞`. -/
def affA1Interval (x z : Option (ℕ × Bool)) : Finset (Option (ℕ × Bool)) :=
  if x = z then {x}
  else if affA1Len x < affA1Len z then
    insert x (insert z
      ((Finset.Ioo (affA1Len x) (affA1Len z)).biUnion fun m =>
        {some (m - 1, false), some (m - 1, true)}))
  else ∅

/-- The polynomial-cleared inverse Hecke operator `T̃_s` on the infinite affine Weyl group `Ã_1`. -/
noncomputable def affA1HeckeTilde (s : Bool)
    (v : Option (ℕ × Bool) → Polynomial ℤ) (y : Option (ℕ × Bool)) : Polynomial ℤ :=
  let sy := affA1LeftMul s y
  if affA1Len sy < affA1Len y then
    v sy
  else
    Polynomial.X * v sy + (1 - Polynomial.X) * v y

/-- Bar-basis characterization `IsAffA1BarBasis B` on the infinite affine Weyl group `Ã_1`. -/
def IsAffA1BarBasis (B : Option (ℕ × Bool) → Option (ℕ × Bool) → Polynomial ℤ) : Prop :=
  (∀ x, B none x = if x = none then 1 else 0) ∧
  (∀ y s, affA1Len (affA1LeftMul s y) < affA1Len y →
    ∀ x, B y x = affA1HeckeTilde s (B (affA1LeftMul s y)) x)

/-- Kazhdan–Lusztig polynomial characterization `IsAffA1KLPoly B P` on the infinite affine
Weyl group `Ã_1`. -/
def IsAffA1KLPoly (B P : Option (ℕ × Bool) → Option (ℕ × Bool) → Polynomial ℤ) : Prop :=
  ∀ y,
    P y y = 1 ∧
    (∀ x, ¬ affA1BruhatLe x y → P x y = 0) ∧
    (∀ x, affA1Len x < affA1Len y →
      ∀ d : ℕ, affA1Len y - affA1Len x ≤ 2 * d → (P x y).coeff d = 0) ∧
    (∀ x, affA1BruhatLe x y →
      ∑ z ∈ affA1Interval x y,
        polyRev (affA1Len y - affA1Len z) (P z y) * B z x = P x y)

/-- Inverse Kazhdan–Lusztig polynomial relation `IsAffA1KLInversion P Q` on the infinite
affine Weyl group `Ã_1`. -/
def IsAffA1KLInversion (P Q : Option (ℕ × Bool) → Option (ℕ × Bool) → Polynomial ℤ) : Prop :=
  (∀ x z, ¬ affA1BruhatLe x z → Q x z = 0) ∧
  (∀ x z, affA1BruhatLe x z →
    ∑ y ∈ affA1Interval x z,
      ((-1 : Polynomial ℤ) ^ (affA1Len y - affA1Len x)) * P x y * Q y z =
        if x = z then 1 else 0)

theorem main :
    (∀ (n : ℕ) (x y z : Equiv.Perm (Fin n)),
      longestPerm n * longestPerm n = 1 ∧
      coxeterLen (longestPerm n * x) + coxeterLen x = n * (n - 1) / 2 ∧
      (BruhatLe x y ↔ BruhatLe (longestPerm n * y) (longestPerm n * x)) ∧
      BruhatLe x x ∧
      (BruhatLe x y → BruhatLe y z → BruhatLe x z) ∧
      (BruhatLe x y → BruhatLe y x → x = y)) ∧
    (∀ (n : ℕ) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ),
      (∀ x, P x x = 1) →
      (∀ x y, ¬ BruhatLe x y → P x y = 0) →
      (∃ Q, IsKLInversion P Q) ∧
      (∀ Q₁ Q₂, IsKLInversion P Q₁ → IsKLInversion P Q₂ → ∀ x z, Q₁ x z = Q₂ x z) ∧
      (∀ Q, IsKLInversion P Q →
        letI := Classical.decRel (BruhatLe (n := n))
        ∀ x z, BruhatLe x z →
          ∑ y ∈ Finset.univ.filter (fun y => BruhatLe x y ∧ BruhatLe y z),
            ((-1 : Polynomial ℤ) ^ (coxeterLen z - coxeterLen y)) * Q x y * P y z =
              if x = z then 1 else 0) ∧
      (∀ Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x w, Q x w = P (longestPerm n * w) (longestPerm n * x)) →
        ((∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i, (P y z).coeff i ≤ (P x z).coeff i) ↔
         (∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i, (Q x y).coeff i ≤ (Q x z).coeff i)))) ∧
    (∀ (n : ℕ),
      (∀ B₁ B₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        IsBarBasis B₁ → IsBarBasis B₂ → ∀ y x, B₁ y x = B₂ y x) ∧
      (∀ B P₁ P₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x, B x x = 1) →
        (∀ z x, coxeterLen z < coxeterLen x → B z x = 0) →
        IsKLPoly B P₁ → IsKLPoly B P₂ → ∀ x y, P₁ x y = P₂ x y) ∧
      (∀ B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ,
        (∀ x, B x x = 1) →
        (∀ z x, B z x ≠ 0 → BruhatLe x z) →
        IsKLPoly B P → ∀ x y, P x y ≠ 0 → BruhatLe x y)) ∧
    (∃ B P Q : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Polynomial ℤ,
      IsBarBasis B ∧ IsKLPoly B P ∧ IsKLInversion P Q ∧
      (∀ x w, Q x w = P (longestPerm 3 * w) (longestPerm 3 * x)) ∧
      (∀ x y, (BruhatLe x y → P x y = 1 ∧ Q x y = 1) ∧
              (¬ BruhatLe x y → P x y = 0 ∧ Q x y = 0)) ∧
      (∀ x y z, BruhatLe x y → BruhatLe y z → ∀ i,
        (P y z).coeff i ≤ (P x z).coeff i ∧ (Q x y).coeff i ≤ (Q x z).coeff i)) ∧
    ((∃ B : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
        IsBarBasis B ∧ IsKLPoly B klPolyS4) ∧
     (∀ x y : Equiv.Perm (Fin 4), ∀ i : ℕ, 0 ≤ (klPolyS4 x y).coeff i) ∧
     (∀ x y z : Equiv.Perm (Fin 4), BruhatLe x y → BruhatLe y z → ∀ i : ℕ,
        (klPolyS4 y z).coeff i ≤ (klPolyS4 x z).coeff i)) ∧
    (let Q4 : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ :=
        fun x w => klPolyS4 (longestPerm 4 * w) (longestPerm 4 * x);
      IsKLInversion klPolyS4 Q4 ∧
      (∀ x y : Equiv.Perm (Fin 4), ∀ i : ℕ, 0 ≤ (Q4 x y).coeff i) ∧
      (∀ x y z : Equiv.Perm (Fin 4), BruhatLe x y → BruhatLe y z → ∀ i : ℕ,
        (Q4 x y).coeff i ≤ (Q4 x z).coeff i) ∧
      (∃ y z : Equiv.Perm (Fin 4), BruhatLe 1 y ∧ BruhatLe y z ∧
        Q4 1 z = 1 ∧ Q4 y z = Polynomial.X + 1 ∧
        (Q4 1 z).coeff 1 < (Q4 y z).coeff 1)) ∧
    (Infinite (Option (ℕ × Bool)) ∧
      (∃ B P Q : Option (ℕ × Bool) → Option (ℕ × Bool) → Polynomial ℤ,
        IsAffA1BarBasis B ∧ IsAffA1KLPoly B P ∧ IsAffA1KLInversion P Q ∧
        (∀ x y z, affA1BruhatLe x y → affA1BruhatLe y z → ∀ i : ℕ,
          0 ≤ (Q x z).coeff i ∧
          (Q x y).coeff i ≤ (Q x z).coeff i ∧
          (P y z).coeff i ≤ (P x z).coeff i))) := by
  sorry

end OMA.S_mo_342020
