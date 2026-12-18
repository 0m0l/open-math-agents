import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# MathOverflow 332974: Flag variety over quaternions and its Hecke algebra

Source: https://mathoverflow.net/questions/332974

For the complete flag variety `Fl_n(ℍ) = GL_n(ℍ) / B_n(ℍ)` over Hamilton's quaternions `ℍ`:
1. `GL_n(ℍ)` admits the Bruhat decomposition into disjoint double cosets `B_n(ℍ) P_w B_n(ℍ)`
   indexed by `w ∈ S_n`, and each Schubert cell `C_w = (B_n(ℍ) P_w B_n(ℍ)) / B_n(ℍ)` is
   canonically parametrized by the unipotent subgroup `U_w(ℍ) ≅ ℍ^{ℓ(w)}` of quaternionic
   dimension `ℓ(w)` (real dimension `4 ℓ(w)`), matching the complex cell structure with `ℂ`
   replaced by `ℍ`.
2. The double cosets satisfy the exact Tits `BN`-pair multiplication rules for every simple
   reflection `s_i = (i, i+1)`:
   - `B P_{s_i} B · B P_w B = B P_{s_i w} B` when `w⁻¹(i) < w⁻¹(i+1)`;
   - `B P_{s_i} B · B P_w B = B P_{s_i w} B ∪ B P_w B` (with both cells realized) when
     `w⁻¹(i+1) < w⁻¹(i)`.
3. For `n ≥ 2`, the Schubert cell `C_{s_0} ≅ ℍ` has infinitely many right `B_n(ℍ)`-cosets
   (explaining why the finite-counting Hecke convolution over `𝔽_q` does not literally apply
   over `ℍ`, and is replaced by the cohomological/motivic Iwahori-Hecke specialization `q = t^4`).
4. The cellular Poincaré polynomial of `Fl_n(ℍ)` equals the `q`-factorial `[n]_q!` specialized
   at `q = t^4`: `∑_{w ∈ S_n} X^{4 ℓ(w)} = ∏_{k=0}^{n-1} ∑_{j=0}^{k} X^{4j}` in `ℤ[X]`.
-/

namespace OMA.S_mo_332974

/-- Hamilton's quaternions `ℍ` over `ℝ`. -/
abbrev Quat : Type := Quaternion ℝ

/-- Upper-triangular matrices over `ℍ`. -/
def IsUpperTri {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/-- Unit upper-triangular (unipotent) matrices over `ℍ`. -/
def IsUnitUpperTri {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat) : Prop :=
  IsUpperTri M ∧ ∀ i : Fin n, M i i = 1

/-- Permutation matrix `P_w` over `ℍ` for `w ∈ S_n`, with `(P_w)_{i, j} = δ_{i, w(j)}`. -/
noncomputable def permMat {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) Quat :=
  fun i j => if i = w j then 1 else 0

/-- The permutation matrix `P_w` as a unit in `GL_n(ℍ)`. -/
noncomputable def permUnit {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Matrix (Fin n) (Fin n) Quat)ˣ where
  val := permMat w
  inv := permMat w.symm
  val_inv := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, permMat, Matrix.one_apply]
    rw [Finset.sum_eq_single (w.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases h : i = j
      · subst h; simp
      · have hne : w.symm i ≠ w.symm j := fun heq => h (w.symm.injective heq)
        simp [h, hne]
    · intro k _ hk
      have hne : i ≠ w k := fun heq => hk (by rw [heq, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, permMat, Matrix.one_apply]
    rw [Finset.sum_eq_single (w i)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]
      by_cases h : i = j
      · subst h; simp
      · have hne : w i ≠ w j := fun heq => h (w.injective heq)
        simp [h, hne]
    · intro k _ hk
      have hne : i ≠ w.symm k := fun heq => hk (by rw [heq, Equiv.apply_symm_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Membership in the Bruhat double coset `B_n(ℍ) P_w B_n(ℍ)`. -/
def InBruhatCell {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : (Matrix (Fin n) (Fin n) Quat)ˣ) : Prop :=
  ∃ b₁ b₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
    IsUpperTri b₁.val ∧ IsUpperTri b₂.val ∧ g = b₁ * permUnit w * b₂

/-- The set of upper-triangular coordinate pairs `(i, j)` inverted by `w⁻¹`, indexing the
free quaternionic coordinates of the Schubert cell `C_w`. -/
def schubertPairs {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ w.symm p.2 < w.symm p.1)

/-- Coxeter length (inversion number) `ℓ(w)` of a permutation `w ∈ S_n`. -/
def coxeterLen {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Canonical unipotent matrices `U_w(ℍ)` parametrizing the Schubert cell `C_w`:
unit upper-triangular matrices vanishing on `(i, j)` whenever `i < j` and `w⁻¹(i) < w⁻¹(j)`. -/
def IsSchubertUnipotent {n : ℕ} (w : Equiv.Perm (Fin n))
    (u : Matrix (Fin n) (Fin n) Quat) : Prop :=
  IsUnitUpperTri u ∧ ∀ i j : Fin n, i < j → w.symm i < w.symm j → u i j = 0

/-- Simple transposition `s_i = (i, i+1)` in `S_n`. -/
def simpleRefl {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap i ⟨i.val + 1, hi⟩

/-- Main theorem for MathOverflow 332974:
1. Bruhat decomposition of `GL_n(ℍ)` and canonical `ℍ^{ℓ(w)}` Schubert cell parametrization;
2. Tits `BN`-pair double-coset multiplication rules over `ℍ`;
3. Infinitude of the `B_n(ℍ)`-cosets in the simple Schubert cell `C_{s_0}` for `n ≥ 2`;
4. Cellular Poincaré polynomial of `Fl_n(ℍ)` matching the `q = t^4` Iwahori-Hecke specialization. -/
theorem main :
    (∀ n : ℕ,
      (∀ g : (Matrix (Fin n) (Fin n) Quat)ˣ, ∃! w : Equiv.Perm (Fin n), InBruhatCell w g) ∧
      (∀ w : Equiv.Perm (Fin n),
        (schubertPairs w).card = coxeterLen w ∧
        (∀ g : (Matrix (Fin n) (Fin n) Quat)ˣ, InBruhatCell w g →
          ∃! u : Matrix (Fin n) (Fin n) Quat,
            IsSchubertUnipotent w u ∧
            ∃ b : (Matrix (Fin n) (Fin n) Quat)ˣ,
              IsUpperTri b.val ∧ g.val = u * permMat w * b.val) ∧
        (∀ coords : { p : Fin n × Fin n // p ∈ schubertPairs w } → Quat,
          ∃! u : Matrix (Fin n) (Fin n) Quat,
            IsSchubertUnipotent w u ∧
            ∀ p : { p : Fin n × Fin n // p ∈ schubertPairs w }, u p.val.1 p.val.2 = coords p))) ∧
    (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (w : Equiv.Perm (Fin n)),
      let s := simpleRefl i hi
      (w.symm i < w.symm ⟨i.val + 1, hi⟩ →
        (∀ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell s g₁ → InBruhatCell w g₂ → InBruhatCell (s * w) (g₁ * g₂)) ∧
        (∀ g : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell (s * w) g →
          ∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
            InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ g = g₁ * g₂)) ∧
      (w.symm ⟨i.val + 1, hi⟩ < w.symm i →
        (∀ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell s g₁ → InBruhatCell w g₂ →
          InBruhatCell (s * w) (g₁ * g₂) ∨ InBruhatCell w (g₁ * g₂)) ∧
        (∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ InBruhatCell (s * w) (g₁ * g₂)) ∧
        (∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ InBruhatCell w (g₁ * g₂)))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let s₀ := simpleRefl ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩ (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn)
      ∃ f : ℕ → (Matrix (Fin n) (Fin n) Quat)ˣ,
        (∀ k : ℕ, InBruhatCell s₀ (f k)) ∧
        (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
          ∀ b : (Matrix (Fin n) (Fin n) Quat)ˣ, IsUpperTri b.val → f k₁ ≠ f k₂ * b)) ∧
    (∀ n : ℕ,
      (∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen w)) =
        ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), (Polynomial.X : Polynomial ℤ) ^ (4 * j)) := by
  sorry

end OMA.S_mo_332974
