import Mathlib

/-!
# Kodaira Fibre Intersection Matrices and Zariski's Lemma for Elliptic Fibrations

Source: https://arxiv.org/abs/1905.03386
Justin Sawon, *Singular fibres of very general Lagrangian fibrations* (May 2019),
Section 2 (`thm:kodaira` and the following Picard-rank lemma) and Section 3.1 (`\label{later}`).

What is stated:
1. (Zariski's lemma for symmetric intersection matrices.) Over `ℝ`, for any finite type `ι`,
   any symmetric matrix `M : Matrix ι ι ℝ` with nonnegative off-diagonal entries
   (`∀ i j, i ≠ j → 0 ≤ M i j`), and any strictly positive vector `m : ι → ℝ` with
   `M.mulVec m = 0`:
   - `M` is negative semidefinite: for every `x : ι → ℝ`,
     `dotProduct x (M.mulVec x) = -(1 / 2) * ∑ i, ∑ j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 ≤ 0`.
   - If the positive off-diagonal graph `{(i, j) | i ≠ j ∧ 0 < M i j}` is connected
     (`Relation.ReflTransGen`), then `dotProduct x (M.mulVec x) = 0 ↔ ∃ c : ℝ, x = c • m`,
     and `M.mulVec x = 0 ↔ ∃ c : ℝ, x = c • m`; hence `Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι - 1`
     (so each singular fibre with `r` irreducible components contributes `r - 1` independent
     classes to the Néron-Severi lattice, matching the proof of the lemma after `thm:kodaira`).
2. (Kodaira / affine ADE Cartan intersection matrices from `thm:kodaira`.) Explicit
   negative-semidefiniteness and one-dimensional kernel (spanned by the canonical multiplicity
   vector `m`) for:
   - `I_k` (`tilde A_{k-1}`, `k ≥ 2`, `m = (1, ..., 1)`),
   - `I*_0` (`tilde D_4`, 5 curves, `m = (2, 1, 1, 1, 1)`),
   - `I*_k` (`tilde D_{k+4}`, `k + 5` curves for all `k ≥ 1`, spine mult `2`, four leaves mult `1`),
   - `IV*` (`tilde E_6`, 7 curves, `m = (3, 2, 2, 2, 1, 1, 1)`),
   - `III*` (`tilde E_7`, 8 curves, `m = (4, 3, 3, 2, 2, 2, 1, 1)`),
   - `II*` (`tilde E_8`, 9 curves, `m = (6, 5, 4, 4, 3, 3, 2, 2, 1)`).
   (Note: `III` shares intersection matrix `I_2` (`tilde A_1`) and `IV` shares `I_3` (`tilde A_2`),
   and `I_1`, `II` are irreducible `1 × 1` zero matrices.)
3. (Fixed-point-free symplectic involution in Section 3.1, `\label{later}`.) For any abelian
   group `E₃` with a nonzero `2`-torsion element `p₂` (`p₂ ≠ 0`, `p₂ + p₂ = 0`), any abelian
   groups `E₁, E₂, E₄`, the involution `g* ((x, y), t, z, s) = ((x, -y), -t, z + p₂, s)` on
   `(R × R) × E₂ × E₃ × E₄` is involutive (`g* ∘ g* = id`), fixed-point-free, and preserves the
   symplectic 2-form density `(dx₁ ∧ dt₁) / y + dz₁ ∧ ds₁` (under `(dx, dy, dt, dz, ds) ↦ (dx, -dy, -dt, dz, ds)`
   and `y ↦ -y`).

Not stated:
- Kodaira's geometric classification theorem of elliptic singular fibres itself, the
  Shioda-Tate formula, Hwang-Oguiso's classification (`hoclassification`), the main
  theorem (`main`), Beauville-Mukai systems, and deformation arguments on `Hilb^n S_0`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1905_03386

def adjMatrix {ι : Type} [DecidableEq ι] [Fintype ι] (adj : ι → ι → Prop) [DecidableRel adj] :
    Matrix ι ι ℝ :=
  fun i j => if i = j then -2 else if adj i j then 1 else 0

def kodairaA (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  if k = 2 then
    fun i j => if i = j then -2 else 2
  else
    adjMatrix (fun i j => i ≠ j ∧ ((i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1))

def multA (k : ℕ) : Fin k → ℝ := fun _ => 1

def adjD0 (i j : Fin 5) : Prop :=
  (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0)

instance : DecidableRel adjD0 := fun i j => by unfold adjD0; exact inferInstance

def multD0 : Fin 5 → ℝ
  | 0 => 2
  | _ => 1

def adjD (k : ℕ) (i j : Fin (k + 5)) : Prop :=
  (i.1 < k ∧ j.1 = i.1 + 1) ∨ (j.1 < k ∧ i.1 = j.1 + 1) ∨
  (i.1 = 0 ∧ (j.1 = k + 1 ∨ j.1 = k + 2)) ∨ (j.1 = 0 ∧ (i.1 = k + 1 ∨ i.1 = k + 2)) ∨
  (i.1 = k ∧ (j.1 = k + 3 ∨ j.1 = k + 4)) ∨ (j.1 = k ∧ (i.1 = k + 3 ∨ i.1 = k + 4))

instance (k : ℕ) : DecidableRel (adjD k) := fun i j => by unfold adjD; exact inferInstance

def multD (k : ℕ) : Fin (k + 5) → ℝ := fun i => if i.1 ≤ k then 2 else 1

def adjE6 (i j : Fin 7) : Prop :=
  (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3)) ∨ (j.1 = 0 ∧ (i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3)) ∨
  (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 1) ∨
  (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2) ∨
  (i.1 = 3 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 3)

instance : DecidableRel adjE6 := fun i j => by unfold adjE6; exact inferInstance

def multE6 : Fin 7 → ℝ := ![3, 2, 2, 2, 1, 1, 1]

def adjE7 (i j : Fin 8) : Prop :=
  (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 4 ∨ j.1 = 7)) ∨ (j.1 = 0 ∧ (i.1 = 1 ∨ i.1 = 4 ∨ i.1 = 7)) ∨
  (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
  (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) ∨
  (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) ∨
  (i.1 = 5 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 5)

instance : DecidableRel adjE7 := fun i j => by unfold adjE7; exact inferInstance

def multE7 : Fin 8 → ℝ := ![4, 3, 2, 1, 3, 2, 1, 2]

def adjE8 (i j : Fin 9) : Prop :=
  (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 6 ∨ j.1 = 8)) ∨ (j.1 = 0 ∧ (i.1 = 1 ∨ i.1 = 6 ∨ i.1 = 8)) ∨
  (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
  (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) ∨
  (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 3) ∨
  (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) ∨
  (i.1 = 6 ∧ j.1 = 7) ∨ (i.1 = 7 ∧ j.1 = 6)

instance : DecidableRel adjE8 := fun i j => by unfold adjE8; exact inferInstance

def multE8 : Fin 9 → ℝ := ![6, 5, 4, 3, 2, 1, 4, 2, 3]

def IsZariski (ι : Type) [Fintype ι] (M : Matrix ι ι ℝ) (m : ι → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧
  M.mulVec m = 0 ∧
  (∀ x : ι → ℝ, dotProduct x (M.mulVec x) ≤ 0) ∧
  (∀ x : ι → ℝ, dotProduct x (M.mulVec x) = 0 ↔ ∃ c : ℝ, x = c • m) ∧
  (∀ x : ι → ℝ, M.mulVec x = 0 ↔ ∃ c : ℝ, x = c • m) ∧
  Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι - 1

def MainClaim : Prop :=
  (∀ (ι : Type) [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ) (m : ι → ℝ),
    M.IsSymm →
    (∀ i j, i ≠ j → 0 ≤ M i j) →
    (∀ i, 0 < m i) →
    M.mulVec m = 0 →
    (∀ x : ι → ℝ,
      dotProduct x (M.mulVec x) =
        -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, M i j * m i * m j * (x i / m i - x j / m j) ^ 2) ∧
    ((∀ i j : ι, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i j) →
      IsZariski ι M m)) ∧
  (∀ k : ℕ, 2 ≤ k → IsZariski (Fin k) (kodairaA k) (multA k)) ∧
  IsZariski (Fin 5) (adjMatrix adjD0) multD0 ∧
  (∀ k : ℕ, 1 ≤ k → IsZariski (Fin (k + 5)) (adjMatrix (adjD k)) (multD k)) ∧
  IsZariski (Fin 7) (adjMatrix adjE6) multE6 ∧
  IsZariski (Fin 8) (adjMatrix adjE7) multE7 ∧
  IsZariski (Fin 9) (adjMatrix adjE8) multE8 ∧
  (∀ (R E₂ E₃ E₄ : Type) [Field R] [AddCommGroup E₂] [AddCommGroup E₃] [AddCommGroup E₄]
    (p₂ : E₃), p₂ ≠ 0 → p₂ + p₂ = 0 →
    let g : (R × R) × E₂ × E₃ × E₄ → (R × R) × E₂ × E₃ × E₄ :=
      fun ⟨⟨x, y⟩, t, z, s⟩ => ⟨⟨x, -y⟩, -t, z + p₂, s⟩
    (∀ q, g (g q) = q) ∧
    (∀ q, g q ≠ q) ∧
    (∀ (y dx dt dz ds : R), y ≠ 0 → (dx * (-dt)) / (-y) + dz * ds = (dx * dt) / y + dz * ds))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1905_03386
