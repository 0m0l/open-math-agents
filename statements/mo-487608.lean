import Mathlib

/-!
# Vogel's universal Lie algebra plane, `Sym^2(g)` dimension/Casimir formulas, and `sl_2`, `sl_3` decompositions

Source: https://mathoverflow.net/q/487608
- Question body: Vogel constructs a universal Lie algebra with parameters `(α, β, γ)`
  (and `t = α + β + γ`), where the symmetric square of the adjoint representation of a
  simple Lie algebra has at most three composition factors in addition to the trivial
  representation (`Sym^2(g) = 1 ⊕ Y_2(α) ⊕ Y_2(β) ⊕ Y_2(γ)`).

Formalization conventions:
- Over any field `k` with `CharZero k`:
  1. We define Vogel's universal dimension formula
     `vogelDim α β γ = (α - 2t)(β - 2t)(γ - 2t)/(α β γ)` and the three `Sym^2(g)`
     summand dimension formulas
     `vogelY2 α β γ = (2t - 3α)(β - 2t)(γ - 2t) t (β + t)(γ + t)/(α^2 (α - β)(α - γ) β γ)`
     (with `t = α + β + γ`).
  2. For all nonzero pairwise distinct `α, β, γ : k`, we prove the exact universal
     dimension sum rule `1 + Y_2(α) + Y_2(β) + Y_2(γ) = dim(g)(dim(g) + 1)/2` and the
     universal quadratic Casimir trace identity
     `(4t - 2α) Y_2(α) + (4t - 2β) Y_2(β) + (4t - 2γ) Y_2(γ) = 2t dim(g)(dim(g) + 2)`.
  3. Over `ℚ`, we verify the exact closed forms for all classical infinite families
     `A_n` (`n ≥ 2`), `B_n` (`n ≥ 3`), `C_n` (`n ≥ 2`), `D_n` (`n ≥ 5`), and all five
     exceptional simple Lie algebras `G_2, F_4, E_6, E_7, E_8` (on the Deligne line
     `2t = 3γ`, where `Y_2(γ) = 0`, leaving two nontrivial summands plus the trivial one).
  4. For `sl_2` (dimension `3`, basis `E, F, H` with trace form `B(X, Y) = tr(XY)`) we
     construct the exact quadratic Casimir `sl2SymC2` on `Sym^2(sl_2)` (dimension `6`)
     and prove `sl2SymC2 * (sl2SymC2 - 12 I) = 0`, `sl2SymC2` commutes with `ad`, and
     the Lagrange spectral projectors `P_0, P_12` are orthogonal idempotents summing to
     `1` with `tr(P_0) = 1`, `tr(P_12) = 5` (`Sym^2(sl_2) = 1 ⊕ 5`).
  5. For `sl_3` (dimension `8`, standard Chevalley basis `E12, E23, E13, F21, F32, F31, H1, H2`
     with trace form `B(X, Y) = tr(XY)` and inverse `B⁻¹`) we construct the exact
     quadratic Casimir `sl3SymC2` on `Sym^2(sl_3)` (dimension `36`) from first principles
     and prove:
     - `sl3SymC2` satisfies the Vogel cubic `C_2 (C_2 - 6 I)(C_2 - 16 I) = 0`
       (eigenvalues `0`, `4t - 2γ = 6`, `4t - 2α = 16` with `α = -2, β = 2, γ = 3, t = 3`;
       the `4t - 2β = 8` factor drops out because `Y_2(β) = 0`),
     - `sl3SymC2` commutes with the adjoint action of all basis elements of `sl_3`,
     - the Lagrange spectral projectors `P_0, P_6, P_16` are mutually orthogonal
       `ad`-equivariant idempotents summing to `I` with `tr(P_0) = 1`, `tr(P_6) = 8`,
       `tr(P_16) = 27`, and `finrank_k(range P_λ) = λ_dim` (`1, 8, 27`).
- Honestly NOT formalized here: Vogel's diagrammatic weight-system argument showing
  that failing the cubic equation on the universal Lie algebra produces too many
  Vassiliev invariants (the specific open question asked in the post).

Credit: @yhay81
-/

namespace OMA.S_mo_487608

/-- Vogel's universal adjoint dimension formula `D(α, β, γ)`. -/
def vogelDim {k : Type} [Field k] (α β γ : k) : k :=
  let t := α + β + γ
  (α - 2 * t) * (β - 2 * t) * (γ - 2 * t) / (α * β * γ)

/-- Vogel's universal `Y_2(α)` dimension formula inside `Sym^2(g)`. -/
def vogelY2 {k : Type} [Field k] (α β γ : k) : k :=
  let t := α + β + γ
  (2 * t - 3 * α) * (β - 2 * t) * (γ - 2 * t) * t * (β + t) * (γ + t) /
    (α ^ 2 * (α - β) * (α - γ) * β * γ)

/-- Standard basis of `sl_2` (`0 = E, 1 = F, 2 = H`) as `2 × 2` matrices. -/
def sl2Basis {k : Type} [CommRing k] (a : Fin 3) : Matrix (Fin 2) (Fin 2) k :=
  match a.val with
  | 0 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
  | 1 => Matrix.of fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0
  | _ => Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else if i.val = 1 ∧ j.val = 1 then -1 else 0

/-- Inverse Gram matrix of `B(X, Y) = tr(XY)` on `sl_2` (`E, F, H`). -/
def sl2Ginv {k : Type} [Field k] : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 => 1
    | 2, 2 => 1 / 2
    | _, _ => 0

/-- Enumeration of the `6` basis pairs `(i, j)` (`0 ≤ i ≤ j < 3`) of `Sym^2(sl_2)`. -/
def sym2Pair : Fin 6 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (1, 1) | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (2, 2)

/-- Coordinate map of `sl_2` w.r.t. `(E, F, H)` via `B⁻¹`. -/
def sl2Ad {k : Type} [Field k] (a : Fin 3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j =>
    ∑ m : Fin 3, sl2Ginv i m * Matrix.trace ((sl2Basis a * sl2Basis j - sl2Basis j * sl2Basis a) * sl2Basis m)

/-- Adjoint action of `sl2Basis a` on `Sym^2(sl_2)`. -/
def sl2SymAd {k : Type} [Field k] (a : Fin 3) : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of fun row col =>
    let (i, j) := sym2Pair col
    let (u, v) := sym2Pair row
    (∑ r : Fin 3, if (min r j, max r j) = (u, v) then sl2Ad a r i else 0) +
    (∑ s : Fin 3, if (min i s, max i s) = (u, v) then sl2Ad a s j else 0)

/-- Quadratic Casimir operator `∑_{a,b} B⁻¹_{ab} ad(e_a) ad(e_b)` on `Sym^2(sl_2)`. -/
def sl2SymC2 {k : Type} [Field k] : Matrix (Fin 6) (Fin 6) k :=
  ∑ a : Fin 3, ∑ b : Fin 3, (sl2Ginv a b : k) • (sl2SymAd a * sl2SymAd b)

/-- Standard Chevalley basis of `sl_3`: `E12, E23, E13, F21, F32, F31, H1, H2`. -/
def sl3Basis {k : Type} [CommRing k] (a : Fin 8) : Matrix (Fin 3) (Fin 3) k :=
  match a.val with
  | 0 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
  | 1 => Matrix.of fun i j => if i.val = 1 ∧ j.val = 2 then 1 else 0
  | 2 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 then 1 else 0
  | 3 => Matrix.of fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0
  | 4 => Matrix.of fun i j => if i.val = 2 ∧ j.val = 1 then 1 else 0
  | 5 => Matrix.of fun i j => if i.val = 2 ∧ j.val = 0 then 1 else 0
  | 6 => Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else if i.val = 1 ∧ j.val = 1 then -1 else 0
  | _ => Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then 1 else if i.val = 2 ∧ j.val = 2 then -1 else 0

/-- Inverse Gram matrix of `B(X, Y) = tr(XY)` on `sl_3`. -/
def sl3Ginv {k : Type} [Field k] : Matrix (Fin 8) (Fin 8) k :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => 1
    | 6, 6 | 7, 7 => 2 / 3
    | 6, 7 | 7, 6 => 1 / 3
    | _, _ => 0

/-- Enumeration of the `36` basis pairs `(i, j)` (`0 ≤ i ≤ j < 8`) of `Sym^2(sl_3)`. -/
def sym3Pair (k : Fin 36) : Fin 8 × Fin 8 :=
  match k.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (0, 4)
  | 5 => (0, 5)
  | 6 => (0, 6)
  | 7 => (0, 7)
  | 8 => (1, 1)
  | 9 => (1, 2)
  | 10 => (1, 3)
  | 11 => (1, 4)
  | 12 => (1, 5)
  | 13 => (1, 6)
  | 14 => (1, 7)
  | 15 => (2, 2)
  | 16 => (2, 3)
  | 17 => (2, 4)
  | 18 => (2, 5)
  | 19 => (2, 6)
  | 20 => (2, 7)
  | 21 => (3, 3)
  | 22 => (3, 4)
  | 23 => (3, 5)
  | 24 => (3, 6)
  | 25 => (3, 7)
  | 26 => (4, 4)
  | 27 => (4, 5)
  | 28 => (4, 6)
  | 29 => (4, 7)
  | 30 => (5, 5)
  | 31 => (5, 6)
  | 32 => (5, 7)
  | 33 => (6, 6)
  | 34 => (6, 7)
  | 35 => (7, 7)
  | _ => (0, 0)

/-- Adjoint matrix of `sl3Basis a` in the basis `sl3Basis` via `B⁻¹`. -/
def sl3Ad {k : Type} [Field k] (a : Fin 8) : Matrix (Fin 8) (Fin 8) k :=
  Matrix.of fun i j =>
    ∑ m : Fin 8, sl3Ginv i m * Matrix.trace ((sl3Basis a * sl3Basis j - sl3Basis j * sl3Basis a) * sl3Basis m)

/-- Adjoint action of `sl3Basis a` on `Sym^2(sl_3)` (dimension `36`). -/
def sl3SymAd {k : Type} [Field k] (a : Fin 8) : Matrix (Fin 36) (Fin 36) k :=
  Matrix.of fun row col =>
    let (i, j) := sym3Pair col
    let (u, v) := sym3Pair row
    (∑ r : Fin 8, if (min r j, max r j) = (u, v) then sl3Ad a r i else 0) +
    (∑ s : Fin 8, if (min i s, max i s) = (u, v) then sl3Ad a s j else 0)

/-- Quadratic Casimir operator `∑_{a,b} B⁻¹_{ab} ad(e_a) ad(e_b)` on `Sym^2(sl_3)`. -/
def sl3SymC2 {k : Type} [Field k] : Matrix (Fin 36) (Fin 36) k :=
  ∑ a : Fin 8, ∑ b : Fin 8, (sl3Ginv a b : k) • (sl3SymAd a * sl3SymAd b)

/-- Lagrange spectral projectors onto the `0, 6, 16` eigenspaces of `sl3SymC2`. -/
def sl3P0 {k : Type} [Field k] : Matrix (Fin 36) (Fin 36) k :=
  ((1 / 96 : k)) • ((sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1))

def sl3P6 {k : Type} [Field k] : Matrix (Fin 36) (Fin 36) k :=
  ((-1 / 60 : k)) • (sl3SymC2 * (sl3SymC2 - (16 : k) • 1))

def sl3P16 {k : Type} [Field k] : Matrix (Fin 36) (Fin 36) k :=
  ((1 / 160 : k)) • (sl3SymC2 * (sl3SymC2 - (6 : k) • 1))

theorem main : (∀ (k : Type) [Field k] [CharZero k] (α β γ : k), α ≠ 0 → β ≠ 0 → γ ≠ 0 → α ≠ β → α ≠ γ → β ≠ γ → (1 + vogelY2 α β γ + vogelY2 β α γ + vogelY2 γ α β = vogelDim α β γ * (vogelDim α β γ + 1) / 2) ∧ ((4 * (α + β + γ) - 2 * α) * vogelY2 α β γ + (4 * (α + β + γ) - 2 * β) * vogelY2 β α γ + (4 * (α + β + γ) - 2 * γ) * vogelY2 γ α β = 2 * (α + β + γ) * vogelDim α β γ * (vogelDim α β γ + 2))) ∧ (∀ n : ℕ, 2 ≤ n → let m : ℚ := (n : ℚ) + 1; vogelDim (-2) 2 m = m ^ 2 - 1 ∧ vogelY2 (-2) 2 m = m ^ 2 * (m + 3) * (m - 1) / 4 ∧ vogelY2 2 (-2) m = m ^ 2 * (m - 3) * (m + 1) / 4 ∧ vogelY2 m (-2) 2 = m ^ 2 - 1) ∧ (∀ n : ℕ, 3 ≤ n → let m : ℚ := 2 * (n : ℚ) + 1; vogelDim (-2) 4 (m - 4) = m * (m - 1) / 2 ∧ vogelY2 (-2) 4 (m - 4) = m * (m + 1) * (m + 2) * (m - 3) / 12 ∧ vogelY2 4 (-2) (m - 4) = m * (m - 1) * (m - 2) * (m - 3) / 24 ∧ vogelY2 (m - 4) (-2) 4 = (m + 2) * (m - 1) / 2) ∧ (∀ n : ℕ, 2 ≤ n → let m : ℚ := 2 * (n : ℚ); vogelDim (-2) 1 ((n : ℚ) + 2) = m * (m + 1) / 2 ∧ vogelY2 (-2) 1 ((n : ℚ) + 2) = m * (m + 1) * (m + 2) * (m + 3) / 24 ∧ vogelY2 1 (-2) ((n : ℚ) + 2) = m * (m - 1) * (m - 2) * (m + 3) / 12 ∧ vogelY2 ((n : ℚ) + 2) (-2) 1 = (m + 1) * (m - 2) / 2) ∧ (∀ n : ℕ, 5 ≤ n → let m : ℚ := 2 * (n : ℚ); vogelDim (-2) 4 (m - 4) = m * (m - 1) / 2 ∧ vogelY2 (-2) 4 (m - 4) = m * (m + 1) * (m + 2) * (m - 3) / 12 ∧ vogelY2 4 (-2) (m - 4) = m * (m - 1) * (m - 2) * (m - 3) / 24 ∧ vogelY2 (m - 4) (-2) 4 = (m + 2) * (m - 1) / 2) ∧ (vogelDim (-2 : ℚ) (10 / 3) (8 / 3) = 14 ∧ vogelY2 (-2 : ℚ) (10 / 3) (8 / 3) = 77 ∧ vogelY2 (10 / 3 : ℚ) (-2) (8 / 3) = 27 ∧ vogelY2 (8 / 3 : ℚ) (-2) (10 / 3) = 0 ∧ vogelDim (-2 : ℚ) 5 6 = 52 ∧ vogelY2 (-2 : ℚ) 5 6 = 1053 ∧ vogelY2 (5 : ℚ) (-2) 6 = 324 ∧ vogelY2 (6 : ℚ) (-2) 5 = 0 ∧ vogelDim (-2 : ℚ) 6 8 = 78 ∧ vogelY2 (-2 : ℚ) 6 8 = 2430 ∧ vogelY2 (6 : ℚ) (-2) 8 = 650 ∧ vogelY2 (8 : ℚ) (-2) 6 = 0 ∧ vogelDim (-2 : ℚ) 8 12 = 133 ∧ vogelY2 (-2 : ℚ) 8 12 = 7371 ∧ vogelY2 (8 : ℚ) (-2) 12 = 1539 ∧ vogelY2 (12 : ℚ) (-2) 8 = 0 ∧ vogelDim (-2 : ℚ) 12 20 = 248 ∧ vogelY2 (-2 : ℚ) 12 20 = 27000 ∧ vogelY2 (12 : ℚ) (-2) 20 = 3875 ∧ vogelY2 (20 : ℚ) (-2) 12 = 0) ∧ (∀ (k : Type) [Field k] [CharZero k], (Matrix.of (fun i j : Fin 3 => ((sl2Basis (k := k) i * sl2Basis j).trace)) * sl2Ginv = 1) ∧ (sl2SymC2 (k := k) * (sl2SymC2 - (12 : k) • 1) = 0) ∧ (∀ a : Fin 3, sl2SymC2 (k := k) * sl2SymAd a = sl2SymAd a * sl2SymC2) ∧ ((sl2SymC2 (k := k)).trace = 60) ∧ (Module.finrank k (LinearMap.range ((1 - (1 / 12 : k) • sl2SymC2 (k := k)).mulVecLin)) = 1 ∧ Module.finrank k (LinearMap.range (((1 / 12 : k) • sl2SymC2 (k := k)).mulVecLin)) = 5)) ∧ (∀ (k : Type) [Field k] [CharZero k], (Matrix.of (fun i j : Fin 8 => ((sl3Basis (k := k) i * sl3Basis j).trace)) * sl3Ginv = 1) ∧ (sl3SymC2 (k := k) * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) = 0) ∧ (∀ a : Fin 8, sl3SymC2 (k := k) * sl3SymAd a = sl3SymAd a * sl3SymC2) ∧ (sl3P0 (k := k) + sl3P6 + sl3P16 = 1) ∧ (sl3P0 (k := k) * sl3P0 = sl3P0 ∧ sl3P6 (k := k) * sl3P6 = sl3P6 ∧ sl3P16 (k := k) * sl3P16 = sl3P16) ∧ (sl3P0 (k := k) * sl3P6 = 0 ∧ sl3P0 (k := k) * sl3P16 = 0 ∧ sl3P6 (k := k) * sl3P16 = 0) ∧ (∀ a : Fin 8, sl3P0 (k := k) * sl3SymAd a = sl3SymAd a * sl3P0 ∧ sl3P6 (k := k) * sl3SymAd a = sl3SymAd a * sl3P6 ∧ sl3P16 (k := k) * sl3SymAd a = sl3SymAd a * sl3P16) ∧ (Module.finrank k (LinearMap.range ((sl3P0 (k := k)).mulVecLin)) = 1 ∧ Module.finrank k (LinearMap.range ((sl3P6 (k := k)).mulVecLin)) = 8 ∧ Module.finrank k (LinearMap.range ((sl3P16 (k := k)).mulVecLin)) = 27)) := by sorry

end OMA.S_mo_487608
