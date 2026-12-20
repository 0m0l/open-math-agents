import OMAReductions.R_mo_322271_R1
import Mathlib

/-!
Reduction of the sole remaining open leaf `mo-322271.R1.H1` of Zhi-Wei Sun's ordered three-square
parity conjecture. For the largest coordinate (`i = 2`), every squarefree integer `n > 5` with
`n ≡ 1, 2 (mod 4)` and `(-n / 3) = (-n / 7) = +1` (i.e. `n % 3 = 2` and `n % 7 ∈ {3, 5, 6}`)
admits a representation `x₁² + x₂² + x₃² = n` with `x₁ ≤ x₂ ≤ x₃` and `x₃ ≡ n (mod 2)`.
For `n > 25582`, the `i = 0` hypothesis `H1` directly supplies a three-square representation.

Proof structure:
- `ParTheory`: geometric covering of 10 base projective residue states mod `3 * 7` via six
  rational Lipschitz-quaternion rotations and 3-adic infinite descent on the unique surviving
  residue class `#15` (`21 ∣ y`, `21 ∣ (2 * x + z)`), forcing `n = 5` (`agent_theoretical`).
- `ParInd`: parity alignment, `D₄` 26-state mod-21 classification, 4-round 3-neighbor
  elimination DAG to the 10 base states, `#15` closure under `T`, and assembly
  (`agent_independent`).
-/

namespace ParTheory

-- Normalize a rational rotation only once. The geometric inequalities can then
-- be checked directly on its integer numerator.
private theorem th_step {n : ℕ}
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (d a b c : ℤ)
    (hd : 0 < d) (ho : d % 2 = 1)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c)
    (hn : a^2+b^2+c^2 = d^2 * (n:ℤ)) (hp : a % 2 = (n:ℤ) % 2) :
    (0 < b+a ∧ 0 < b-a) ∨ (0 < -b+a ∧ 0 < -b-a) ∨
    (0 < c+a ∧ 0 < c-a) ∨ (0 < -c+a ∧ 0 < -c-a) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  have hn' : x^2+y^2+z^2 = (n:ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [← hn]
    ring
  have hx : x % 2 = (n:ℤ) % 2 := by
    rwa [Int.mul_emod, ho, one_mul, Int.emod_emod] at hp
  have h : |d*x| < |d*y| ∨ |d*x| < |d*z| := by
    simp only [abs_mul, abs_of_pos hd]
    exact (hbad _ _ _ hn' hx).imp (mul_lt_mul_of_pos_left · hd) (mul_lt_mul_of_pos_left · hd)
  clear * - h
  simp only [abs_eq_max_neg] at h
  omega

set_option maxHeartbeats 2200000 in
theorem base0 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ y-z) (h7a : 7 ∣ x) (h7b : 7 ∣ z-2*y) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 7 (3*x + 2*y + 6*z) (-6*x + 3*y + 2*z) (-2*x - 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x - 2*y - 6*z) (6*x + 3*y + 2*z) (2*x - 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (5*x + 20*y + 4*z) (-4*x + 5*y - 20*z) (-20*x + 4*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (5*x - 20*y - 4*z) (4*x + 5*y - 20*z) (20*x + 4*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base3 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ y-z) (h7a : 7 ∣ y) (h7b : 7 ∣ z-3*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 7 (3*x + 2*y + 6*z) (-6*x + 3*y + 2*z) (-2*x - 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 21 (13*x + 4*y - 16*z) (-4*x - 19*y - 8*z) (-16*x + 8*y - 11*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (-11*x - 16*y - 8*z) (-16*x + 13*y - 4*z) (8*x + 4*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (5*x - 20*y - 4*z) (4*x + 5*y - 20*z) (20*x + 4*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base5 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ y-z) (h7a : 7 ∣ y-x) (h7b : 7 ∣ z-2*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 7 (3*x - 6*y - 2*z) (2*x + 3*y - 6*z) (6*x + 2*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x + 2*y - 6*z) (-6*x + 3*y - 2*z) (2*x + 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (13*x + 16*y - 4*z) (16*x - 11*y + 8*z) (4*x - 8*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (5*x + 4*y + 20*z) (-20*x + 5*y + 4*z) (-4*x - 20*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base7 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ y-z) (h7a : 7 ∣ y-x) (h7b : 7 ∣ z-6*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 7 (3*x + 6*y + 2*z) (-2*x + 3*y - 6*z) (-6*x + 2*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x - 2*y - 6*z) (6*x + 3*y + 2*z) (2*x - 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (13*x - 16*y + 4*z) (-16*x - 11*y + 8*z) (-4*x - 8*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (13*x - 4*y + 16*z) (4*x - 19*y - 8*z) (16*x + 8*y - 11*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base13 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y) (h7b : 7 ∣ z-3*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 21 (-19*x + 8*y + 4*z) (-8*x - 11*y - 16*z) (-4*x - 16*y + 13*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (13*x + 4*y - 16*z) (-4*x - 19*y - 8*z) (-16*x + 8*y - 11*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (-19*x - 8*y + 4*z) (8*x - 11*y + 16*z) (-4*x + 16*y + 13*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base14 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y) (h7b : 7 ∣ z-4*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x + 2*y - 6*z) (-6*x + 3*y - 2*z) (2*x + 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (-11*x + 16*y + 8*z) (16*x + 13*y - 4*z) (-8*x + 4*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (5*x + 20*y + 4*z) (-4*x + 5*y - 20*z) (-20*x + 4*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base18 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y-x) (h7b : 7 ∣ z-5*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x - 6*y + 2*z) (2*x + 3*y + 6*z) (-6*x - 2*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (13*x + 4*y - 16*z) (-4*x - 19*y - 8*z) (-16*x + 8*y - 11*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (-19*x - 8*y + 4*z) (8*x - 11*y + 16*z) (-4*x + 16*y + 13*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base20 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y-2*x) (h7b : 7 ∣ z) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x + 2*y - 6*z) (-6*x + 3*y - 2*z) (2*x + 6*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (-11*x + 16*y + 8*z) (16*x + 13*y - 4*z) (-8*x + 4*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (-19*x - 8*y + 4*z) (8*x - 11*y + 16*z) (-4*x + 16*y + 13*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base22 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y-2*x) (h7b : 7 ∣ z-6*x) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x - 6*y - 2*z) (2*x + 3*y - 6*z) (6*x + 2*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (13*x + 16*y - 4*z) (16*x - 11*y + 8*z) (4*x - 8*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (13*x - 4*y - 16*z) (4*x - 19*y + 8*z) (-16*x - 8*y - 11*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only

set_option maxHeartbeats 2200000 in
theorem base23 {n : ℕ} {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ x-z) (h7a : 7 ∣ y-3*x) (h7b : 7 ∣ z) : False := by
  have h0 := th_step hbad 1 (1*x) (1*y) (1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h1 := th_step hbad 3 (-1*x + 2*y - 2*z) (2*x - 1*y - 2*z) (-2*x - 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h2 := th_step hbad 3 (-1*x - 2*y - 2*z) (-2*x - 1*y + 2*z) (-2*x + 2*y - 1*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h3 := th_step hbad 7 (3*x + 6*y + 2*z) (-2*x + 3*y - 6*z) (-6*x + 2*y + 3*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h4 := th_step hbad 21 (5*x - 4*y - 20*z) (20*x + 5*y + 4*z) (4*x - 20*y + 5*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  have h5 := th_step hbad 21 (13*x - 16*y - 4*z) (-16*x - 11*y - 8*z) (4*x + 8*y - 19*z) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by rw [← hn]; ring) (by omega)
  clear * - h0 h1 h2 h3 h4 h5
  grind (splits := 40) only


private theorem th_axis (P : ℤ → ℤ → ℤ → Prop)
    (hs : ∀ a b c, P a b c → P a (-b) c)
    (ht : ∀ a b c, P a b c → ∃ x y z, P x y z ∧ 3*y = -2*a-2*b-c)
    (a b c : ℤ) (h : P a b c) : b = 0 ∧ c = -2*a := by
  have divs (n : ℕ) : ∀ u v w, P u v w → (3:ℤ)^n ∣ v := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u v w hv
      obtain ⟨x,y,z,h₁,hy⟩ := ht _ _ _ hv
      obtain ⟨r,s,t,h₂,hs'⟩ := ht _ _ _ (hs _ _ _ hv)
      obtain ⟨i,hi⟩ := ih _ _ _ h₁
      obtain ⟨j,hj⟩ := ih _ _ _ h₂
      obtain ⟨k,hk⟩ := ih _ _ _ hv
      rw [pow_succ]
      use j-i-k
      linear_combination hy - hs' - 3*hi + 3*hj - 3*hk
  have eq (u v w : ℤ) (hp : P u v w) : v = 0 := by
    by_contra hn
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt |v| (by decide : (1:ℤ) < 3)
    have hd := Int.le_of_dvd (abs_pos.mpr hn) (show (3:ℤ)^n ∣ |v| by
      rcases le_total 0 v with hu|hu
      · rw [abs_of_nonneg hu]; exact divs n u v w hp
      · rw [abs_of_nonpos hu]; exact dvd_neg.mpr (divs n u v w hp))
    exact (not_le_of_gt hn') hd
  obtain ⟨x,y,z,h₁,hy⟩ := ht _ _ _ h
  have ha := eq _ _ _ h
  have hb := eq _ _ _ h₁
  exact ⟨ha, by omega⟩

theorem descent15 {n : ℕ} (hgt : 5 < n) (hsq : Squarefree n)
    (hclose : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) → x % 2 = (n : ℤ) % 2 →
      21 ∣ y → 21 ∣ (2 * x + z) →
      21 ∣ ((2 * x + 2 * y + z) / 3) ∧ 21 ∣ (2 * ((-x + 2 * y - 2 * z) / 3) + ((-2 * x + y + 2 * z) / 3)))
    {x y z : ℤ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hy : 21 ∣ y) (hz : 21 ∣ (2 * x + z)) : False := by
  let P (a b c : ℤ) := a^2+b^2+c^2 = (n:ℤ) ∧ a%2 = (n:ℤ)%2 ∧ 21 ∣ b ∧ 21 ∣ (2*a+c)
  have hs : ∀ a b c, P a b c → P a (-b) c := by
    rintro a b c ⟨hn',hp,hb,hc⟩
    exact ⟨by simpa only [neg_sq] using hn',hp,dvd_neg.mpr hb,hc⟩
  have ht : ∀ a b c, P a b c → ∃ u v w, P u v w ∧ 3*v = -2*a-2*b-c := by
    rintro a b c ⟨hn',hp,hb,hc⟩
    obtain ⟨u,hu⟩ : (3:ℤ) ∣ -a+2*b-2*c := by omega
    obtain ⟨v,hv⟩ : (3:ℤ) ∣ -2*a-2*b-c := by omega
    obtain ⟨w,hw⟩ : (3:ℤ) ∣ -2*a+b+2*c := by omega
    have hq : (3*u)^2+(3*v)^2+(3*w)^2 = 9*(a^2+b^2+c^2) := by
      rw [← hu, ← hv, ← hw]; ring
    obtain ⟨h₁,h₂⟩ := hclose a b c hn' hp hb hc
    exact ⟨u,v,w,⟨by linarith only [hq,hn'],by omega,by omega,by omega⟩,hv.symm⟩
  obtain ⟨rfl,hz'⟩ := th_axis P hs ht x y z ⟨hn,hpar,hy,hz⟩
  have hn' : 5 * x.natAbs ^ 2 = n := by
    have he : 5 * x ^ 2 = (n:ℤ) := by rw [hz'] at hn; linarith only [hn]
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
  have hx : IsUnit x.natAbs := hsq x.natAbs (by rw [← hn', ← sq]; exact dvd_mul_left _ _)
  rw [Nat.isUnit_iff.mp hx] at hn'
  omega

end ParTheory

namespace ParInd

private theorem sq_emod (a m : ℤ) : a ^ 2 % m = (a % m) ^ 2 % m := by
  rw [pow_two, Int.mul_emod, ← pow_two]

private theorem not_dvd3_of_mod3 {n : ℕ} (hn3 : n % 3 = 2) {a b c : ℤ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ)) (ha : 3 ∣ a) (hb : 3 ∣ b) (hc : 3 ∣ c) : False := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  obtain ⟨w, rfl⟩ := hc
  have h3 : (3 : ℤ) ∣ (n : ℤ) := ⟨3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2, by linear_combination -hn⟩
  omega

private theorem mod3_cases {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) :
    (3 ∣ x ∧ 3 ∣ (y - z)) ∨ (3 ∣ x ∧ 3 ∣ (y + z)) ∨
    (3 ∣ y ∧ 3 ∣ (x - z)) ∨ (3 ∣ y ∧ 3 ∣ (x + z)) ∨
    (3 ∣ z ∧ 3 ∣ (x - y)) ∨ (3 ∣ z ∧ 3 ∣ (x + y)) := by
  have hsum : ((x % 3) ^ 2 + (y % 3) ^ 2 + (z % 3) ^ 2) % 3 = 2 := by
    have h1 : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2 := by omega
    have hx := sq_emod x 3; have hy := sq_emod y 3; have hz := sq_emod z 3
    omega
  have hx0 : 0 ≤ x % 3 ∧ x % 3 < 3 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  have hy0 : 0 ≤ y % 3 ∧ y % 3 < 3 := ⟨Int.emod_nonneg y (by decide), Int.emod_lt_of_pos y (by decide)⟩
  have hz0 : 0 ≤ z % 3 ∧ z % 3 < 3 := ⟨Int.emod_nonneg z (by decide), Int.emod_lt_of_pos z (by decide)⟩
  have hrx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hrz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hrx with hx | hx | hx <;> rcases hry with hy | hy | hy <;> rcases hrz with hz | hz | hz <;>
    simp [hx, hy, hz] at hsum
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

private theorem state1 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ x) (h7b : 7 ∣ (z - 3 * y)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base3 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base13 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base23 (x := x') (y := z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state8 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ (y - 3 * x)) (h7b : 7 ∣ (z - 3 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base3 (x := x') (y := -y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base14 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base23 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state10 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ x) (h7b : 7 ∣ (z - 2 * y)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base3 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact ParTheory.base23 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base13 (x := x') (y := z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state11 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ x) (h7b : 7 ∣ (z - 3 * y)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base3 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base13 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base23 (x := x') (y := z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state17 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - x)) (h7b : 7 ∣ (z - 2 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base0 (x := x') (y := y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact state10 hn3 (x := x') (y := -y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state11 hn3 (x := x') (y := z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state21 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - 2 * x)) (h7b : 7 ∣ (z - x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base0 (x := x') (y := z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact state11 hn3 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state10 hn3 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state24 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - 3 * x)) (h7b : 7 ∣ (z - 3 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base3 (x := x') (y := -y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base14 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base23 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state25 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - 3 * x)) (h7b : 7 ∣ (z - 4 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base3 (x := x') (y := z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact ParTheory.base23 (x := x') (y := -y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base14 (x := x') (y := z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state2 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ y) (h7b : 7 ∣ (z - 2 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base5 (x := x') (y := -y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base18 (x := x') (y := -y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state21 hn3 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state6 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ (y - x)) (h7b : 7 ∣ (z - 5 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y + z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z - 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y + z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base0 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state10 hn3 (x := x') (y := -y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact state11 hn3 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state12 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ y) (h7b : 7 ∣ (z - 2 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base5 (x := x') (y := -y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base18 (x := x') (y := -y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state21 hn3 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state16 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - x)) (h7b : 7 ∣ (z - x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact state6 hn3 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base18 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base22 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state19 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) (h7a : 7 ∣ (y - x)) (h7b : 7 ∣ (z - 6 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state6 hn3 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact ParTheory.base22 (x := x') (y := -y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base18 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem state4 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ (y - x)) (h7b : 7 ∣ (z - x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x + y - z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y - 2 * d
  set z' : ℤ := z + 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x + y - z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact state6 hn3 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base18 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact ParTheory.base22 (x := x') (y := -z') (z := -y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)

private theorem state9 {n : ℕ} (hn3 : n % 3 = 2) {x y z : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) (h7a : 7 ∣ (y - 3 * x)) (h7b : 7 ∣ (z - 4 * x)) : False := by
  obtain ⟨d, hd⟩ : 3 ∣ (x - y + z) := by clear * - h3a h3b; omega
  set x' : ℤ := x - 2 * d
  set y' : ℤ := y + 2 * d
  set z' : ℤ := z - 2 * d
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have h0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 4 * d * (3 * d - (x - y + z)) := by
      dsimp [x', y', z']; ring
    linear_combination h0 + hn - 4 * d * hd
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hpar; dsimp [x']; omega
  rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ParTheory.base7 (x := x') (y := y') (z := z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)
  · exact state16 hn3 (x := x') (y := y') (z := -z')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact state16 hn3 (x := x') (y := -z') (z := y')
      (by linear_combination hn') (by clear * - hp'; omega) hbad
      (by clear * - ha hb; omega) (by clear * - ha hb; omega)
      (by clear * - hd h7a h7b; omega) (by clear * - hd h7a h7b; omega)
  · exact not_dvd3_of_mod3 hn3 hn (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega) (by clear * - h3a h3b hd ha hb; omega)

private theorem close15 {n : ℕ} (hn3 : n % 3 = 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (x y z : ℤ) (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hy : 21 ∣ y) (hz : 21 ∣ (2 * x + z)) :
    21 ∣ ((2 * x + 2 * y + z) / 3) ∧
    21 ∣ (2 * ((-x + 2 * y - 2 * z) / 3) + ((-2 * x + y + 2 * z) / 3)) := by
  obtain ⟨qy, hqy⟩ := hy
  obtain ⟨qz, hqz⟩ := hz
  set x' : ℤ := (-x + 2 * y - 2 * z) / 3
  set y' : ℤ := (2 * x + 2 * y + z) / 3
  set z' : ℤ := (-2 * x + y + 2 * z) / 3
  have hx'e : x' = x + 14 * qy - 14 * qz := by clear * - hqy hqz; dsimp [x']; omega
  have hy'e : y' = 7 * qz + 14 * qy := by clear * - hqy hqz; dsimp [y']; omega
  have hz'e : z' = -2 * x + 7 * qy + 14 * qz := by clear * - hqy hqz; dsimp [z']; omega
  have hn' : x' ^ 2 + y' ^ 2 + z' ^ 2 = (n : ℤ) := by
    have hz_eq : z = 21 * qz - 2 * x := by clear * - hqz; omega
    rw [hx'e, hy'e, hz'e]
    linear_combination hn + (by rw [hqy, hz_eq]; ring : (x + 14 * qy - 14 * qz) ^ 2 + (7 * qz + 14 * qy) ^ 2 + (-2 * x + 7 * qy + 14 * qz) ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) = 0)
  have hp' : x' % 2 = (n : ℤ) % 2 := by clear * - hx'e hpar; omega
  by_cases h3y : 3 ∣ y'
  · exact ⟨by clear * - hy'e h3y; omega, by clear * - hx'e hy'e hz'e h3y; omega⟩
  · exfalso
    rcases mod3_cases hn3 hn' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact state2 hn3 (x := -x') (y := y') (z := z') (by linear_combination hn') (by clear * - hp'; omega) hbad
        (by clear * - ha; omega) (by clear * - hb; omega) (by clear * - hy'e; omega) (by clear * - hx'e hz'e; omega)
    · exact state2 hn3 (x := x') (y := y') (z := -z') (by linear_combination hn') (by clear * - hp'; omega) hbad
        (by clear * - ha; omega) (by clear * - hb; omega) (by clear * - hy'e; omega) (by clear * - hx'e hz'e; omega)
    · exact h3y ha
    · exact h3y ha
    · exact ParTheory.base20 (x := -x') (y := z') (z := -y') (by linear_combination hn') (by clear * - hp'; omega) hbad
        (by clear * - ha; omega) (by clear * - hb; omega) (by clear * - hx'e hz'e; omega) (by clear * - hy'e; omega)
    · exact ParTheory.base20 (x := x') (y := -z') (z := -y') (by linear_combination hn') (by clear * - hp'; omega) hbad
        (by clear * - ha; omega) (by clear * - hb; omega) (by clear * - hx'e hz'e; omega) (by clear * - hy'e; omega)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem elim_mod3_A_fin7 :
    ∀ a b c : Fin 7,
      ((a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 3 ∨
       (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 5 ∨
       (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 6) →
      ((((((a.val) % 7 = 0 ∧ (5 * b.val + c.val) % 7 = 0) ∨ (((a.val) % 7 = 0 ∧ (b.val + 5 * c.val) % 7 = 0) ∨ ((a.val) % 7 = 0 ∧ (4 * b.val + c.val) % 7 = 0))) ∨ ((((a.val) % 7 = 0 ∧ (b.val + 4 * c.val) % 7 = 0) ∨ ((b.val) % 7 = 0 ∧ (5 * a.val + c.val) % 7 = 0)) ∨ (((6 * b.val) % 7 = 0 ∧ (5 * a.val + 6 * c.val) % 7 = 0) ∨ ((c.val) % 7 = 0 ∧ (5 * a.val + b.val) % 7 = 0)))) ∨ ((((6 * c.val) % 7 = 0 ∧ (5 * a.val + 6 * b.val) % 7 = 0) ∨ (((b.val) % 7 = 0 ∧ (4 * a.val + c.val) % 7 = 0) ∨ ((6 * b.val) % 7 = 0 ∧ (4 * a.val + 6 * c.val) % 7 = 0))) ∨ ((((c.val) % 7 = 0 ∧ (4 * a.val + b.val) % 7 = 0) ∨ ((6 * c.val) % 7 = 0 ∧ (4 * a.val + 6 * b.val) % 7 = 0)) ∨ (((6 * a.val + b.val) % 7 = 0 ∧ (6 * a.val + c.val) % 7 = 0) ∨ ((6 * a.val + 6 * b.val) % 7 = 0 ∧ (6 * a.val + 6 * c.val) % 7 = 0))))) ∨ (((((6 * a.val + b.val) % 7 = 0 ∧ (5 * a.val + c.val) % 7 = 0) ∨ (((6 * a.val + 6 * b.val) % 7 = 0 ∧ (5 * a.val + 6 * c.val) % 7 = 0) ∨ ((6 * a.val + c.val) % 7 = 0 ∧ (5 * a.val + b.val) % 7 = 0))) ∨ ((((6 * a.val + 6 * c.val) % 7 = 0 ∧ (5 * a.val + 6 * b.val) % 7 = 0) ∨ ((6 * a.val + b.val) % 7 = 0 ∧ (2 * a.val + c.val) % 7 = 0)) ∨ (((6 * a.val + 6 * b.val) % 7 = 0 ∧ (2 * a.val + 6 * c.val) % 7 = 0) ∨ ((6 * a.val + c.val) % 7 = 0 ∧ (2 * a.val + b.val) % 7 = 0)))) ∨ ((((6 * a.val + 6 * c.val) % 7 = 0 ∧ (2 * a.val + 6 * b.val) % 7 = 0) ∨ (((6 * a.val + b.val) % 7 = 0 ∧ (a.val + c.val) % 7 = 0) ∨ ((6 * a.val + 6 * b.val) % 7 = 0 ∧ (a.val + 6 * c.val) % 7 = 0))) ∨ ((((4 * a.val + b.val) % 7 = 0 ∧ (4 * a.val + c.val) % 7 = 0) ∨ ((4 * a.val + 6 * b.val) % 7 = 0 ∧ (4 * a.val + 6 * c.val) % 7 = 0)) ∨ (((4 * a.val + b.val) % 7 = 0 ∧ (3 * a.val + c.val) % 7 = 0) ∨ ((4 * a.val + 6 * b.val) % 7 = 0 ∧ (3 * a.val + 6 * c.val) % 7 = 0)))))) := by
  decide +kernel

set_option maxHeartbeats 400000 in
private theorem elim_mod3_A {n : ℕ}
    (hn3 : n % 3 = 2) (hn7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    {x y z : ℤ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ x) (h3b : 3 ∣ (y - z)) : False := by
  let a : Fin 7 := ⟨(x % 7).toNat, by have := Int.emod_nonneg x (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 7); omega⟩
  let b : Fin 7 := ⟨(y % 7).toNat, by have := Int.emod_nonneg y (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 7); omega⟩
  let c : Fin 7 := ⟨(z % 7).toNat, by have := Int.emod_nonneg z (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 7); omega⟩
  have hax : (a.val : ℤ) = x % 7 := by dsimp [a]; have := Int.emod_nonneg x (by decide : (7 : ℤ) ≠ 0); omega
  have hby : (b.val : ℤ) = y % 7 := by dsimp [b]; have := Int.emod_nonneg y (by decide : (7 : ℤ) ≠ 0); omega
  have hcz : (c.val : ℤ) = z % 7 := by dsimp [c]; have := Int.emod_nonneg z (by decide : (7 : ℤ) ≠ 0); omega
  have hsq7 : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 3 ∨ (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 5 ∨ (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 6 := by
    have h1 : (x ^ 2 + y ^ 2 + z ^ 2) % 7 = (n : ℤ) % 7 := by rw [hn]
    have hx := sq_emod x 7; have hy := sq_emod y 7; have hz := sq_emod z 7
    have h2 : ((a.val ^ 2 + b.val ^ 2 + c.val ^ 2 : ℕ) : ℤ) % 7 = (n : ℤ) % 7 := by
      push_cast; rw [hax, hby, hcz]; clear * - h1 hx hy hz; omega
    have h2N : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = n % 7 := by exact_mod_cast h2
    clear * - h2N hn7; omega
  have hdisj := elim_mod3_A_fin7 a b c hsq7
  rcases hdisj with ((((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩))) | ((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)))) | (((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩))) | ((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)))))
  · exact ParTheory.base0 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base0 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state1 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state1 hn3 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state2 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state2 hn3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state2 hn3 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state2 hn3 (x := x) (y := -z) (z := -y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base3 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base3 (x := x) (y := -z) (z := -y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state4 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state4 hn3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base5 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base5 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base5 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base5 (x := x) (y := -z) (z := -y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state6 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state6 hn3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state6 hn3 (x := x) (y := z) (z := y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state6 hn3 (x := x) (y := -z) (z := -y)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base7 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base7 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state8 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state8 hn3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state9 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state9 hn3 (x := x) (y := -y) (z := -z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem elim_mod3_B_fin7 :
    ∀ a b c : Fin 7,
      ((a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 3 ∨
       (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 5 ∨
       (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 6) →
      ((((((a.val) % 7 = 0 ∧ (5 * b.val + c.val) % 7 = 0) ∨ (((a.val) % 7 = 0 ∧ (2 * b.val + c.val) % 7 = 0) ∨ ((a.val) % 7 = 0 ∧ (4 * b.val + c.val) % 7 = 0))) ∨ ((((a.val) % 7 = 0 ∧ (3 * b.val + c.val) % 7 = 0) ∨ ((b.val) % 7 = 0 ∧ (5 * a.val + c.val) % 7 = 0)) ∨ (((b.val) % 7 = 0 ∧ (4 * a.val + c.val) % 7 = 0) ∨ ((b.val) % 7 = 0 ∧ (3 * a.val + c.val) % 7 = 0)))) ∨ ((((b.val) % 7 = 0 ∧ (2 * a.val + c.val) % 7 = 0) ∨ (((6 * a.val + b.val) % 7 = 0 ∧ (6 * a.val + c.val) % 7 = 0) ∨ ((6 * a.val + 6 * b.val) % 7 = 0 ∧ (6 * a.val + c.val) % 7 = 0))) ∨ ((((6 * a.val + b.val) % 7 = 0 ∧ (5 * a.val + c.val) % 7 = 0) ∨ ((6 * a.val + 6 * b.val) % 7 = 0 ∧ (5 * a.val + c.val) % 7 = 0)) ∨ (((6 * a.val + b.val) % 7 = 0 ∧ (2 * a.val + c.val) % 7 = 0) ∨ ((6 * a.val + 6 * b.val) % 7 = 0 ∧ (2 * a.val + c.val) % 7 = 0))))) ∨ (((((6 * a.val + b.val) % 7 = 0 ∧ (a.val + c.val) % 7 = 0) ∨ (((6 * a.val + 6 * b.val) % 7 = 0 ∧ (a.val + c.val) % 7 = 0) ∨ ((5 * a.val + b.val) % 7 = 0 ∧ (c.val) % 7 = 0))) ∨ ((((5 * a.val + 6 * b.val) % 7 = 0 ∧ (c.val) % 7 = 0) ∨ ((5 * a.val + b.val) % 7 = 0 ∧ (6 * a.val + c.val) % 7 = 0)) ∨ (((5 * a.val + 6 * b.val) % 7 = 0 ∧ (6 * a.val + c.val) % 7 = 0) ∨ ((5 * a.val + b.val) % 7 = 0 ∧ (a.val + c.val) % 7 = 0)))) ∨ ((((5 * a.val + 6 * b.val) % 7 = 0 ∧ (a.val + c.val) % 7 = 0) ∨ (((4 * a.val + b.val) % 7 = 0 ∧ (c.val) % 7 = 0) ∨ ((4 * a.val + 6 * b.val) % 7 = 0 ∧ (c.val) % 7 = 0))) ∨ ((((4 * a.val + b.val) % 7 = 0 ∧ (4 * a.val + c.val) % 7 = 0) ∨ ((4 * a.val + 6 * b.val) % 7 = 0 ∧ (4 * a.val + c.val) % 7 = 0)) ∨ (((4 * a.val + b.val) % 7 = 0 ∧ (3 * a.val + c.val) % 7 = 0) ∨ ((4 * a.val + 6 * b.val) % 7 = 0 ∧ (3 * a.val + c.val) % 7 = 0)))))) := by
  decide +kernel

set_option maxHeartbeats 400000 in
private theorem elim_mod3_B {n : ℕ} (hgt : 5 < n) (hsq : Squarefree n)
    (hn3 : n % 3 = 2) (hn7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    {x y z : ℤ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) (hpar : x % 2 = (n : ℤ) % 2)
    (hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c|)
    (h3a : 3 ∣ y) (h3b : 3 ∣ (x - z)) : False := by
  let a : Fin 7 := ⟨(x % 7).toNat, by have := Int.emod_nonneg x (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 7); omega⟩
  let b : Fin 7 := ⟨(y % 7).toNat, by have := Int.emod_nonneg y (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 7); omega⟩
  let c : Fin 7 := ⟨(z % 7).toNat, by have := Int.emod_nonneg z (by decide : (7 : ℤ) ≠ 0); have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 7); omega⟩
  have hax : (a.val : ℤ) = x % 7 := by dsimp [a]; have := Int.emod_nonneg x (by decide : (7 : ℤ) ≠ 0); omega
  have hby : (b.val : ℤ) = y % 7 := by dsimp [b]; have := Int.emod_nonneg y (by decide : (7 : ℤ) ≠ 0); omega
  have hcz : (c.val : ℤ) = z % 7 := by dsimp [c]; have := Int.emod_nonneg z (by decide : (7 : ℤ) ≠ 0); omega
  have hsq7 : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 3 ∨ (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 5 ∨ (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = 6 := by
    have h1 : (x ^ 2 + y ^ 2 + z ^ 2) % 7 = (n : ℤ) % 7 := by rw [hn]
    have hx := sq_emod x 7; have hy := sq_emod y 7; have hz := sq_emod z 7
    have h2 : ((a.val ^ 2 + b.val ^ 2 + c.val ^ 2 : ℕ) : ℤ) % 7 = (n : ℤ) % 7 := by
      push_cast; rw [hax, hby, hcz]; clear * - h1 hx hy hz; omega
    have h2N : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 7 = n % 7 := by exact_mod_cast h2
    clear * - h2N hn7; omega
  have hdisj := elim_mod3_B_fin7 a b c hsq7
  rcases hdisj with ((((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩))) | ((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)))) | (((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩))) | ((⟨h7a, h7b⟩ | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)) | ((⟨h7a, h7b⟩ | ⟨h7a, h7b⟩) | (⟨h7a, h7b⟩ | ⟨h7a, h7b⟩)))))
  · exact state10 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state10 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state11 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state11 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state12 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base13 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base14 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.descent15 hgt hsq (close15 hn3 hbad) (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega)
      (by clear * - h3a h7a hax hby hcz; omega) (by clear * - h3b h7b hax hby hcz; omega)
  · exact state16 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state16 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state17 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state17 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base18 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base18 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state19 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state19 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base20 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base20 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state21 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state21 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base22 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base22 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base23 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact ParTheory.base23 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state24 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state24 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state25 hn3 (x := x) (y := y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)
  · exact state25 hn3 (x := x) (y := -y) (z := z)
      (by linear_combination hn) (by clear * - hpar; omega) hbad
      (by clear * - h3a h3b; omega) (by clear * - h3a h3b; omega)
      (by clear * - h7a h7b hax hby hcz; omega) (by clear * - h7a h7b hax hby hcz; omega)

theorem max_parity_of_three_sq {n : ℕ} (hgt : 5 < n) (hsq : Squarefree n)
    (h4 : n % 4 = 1 ∨ n % 4 = 2) (hn3 : n % 3 = 2)
    (hn7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (h3sq : ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = n ∧ x₃ % 2 = n % 2 := by
  by_contra hno
  have hbad : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → a % 2 = (n : ℤ) % 2 → |a| < |b| ∨ |a| < |c| := by
    intro a b c habc ha2
    by_contra hle
    push Not at hle
    have hnat : a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 = n := by
      have hcast : ((a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; simp only [sq_abs]; exact habc
      exact_mod_cast hcast
    have hpa : a.natAbs % 2 = n % 2 := by
      have := Int.natAbs_eq a; rcases this with h | h <;> omega
    have hba : b.natAbs ≤ a.natAbs := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hle.1)
    have hca : c.natAbs ≤ a.natAbs := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hle.2)
    by_cases hbc : b.natAbs ≤ c.natAbs
    · exact hno ⟨b.natAbs, c.natAbs, a.natAbs, hbc, hca, by linarith, hpa⟩
    · exact hno ⟨c.natAbs, b.natAbs, a.natAbs, by omega, hba, by linarith, hpa⟩
  obtain ⟨a, b, c, habc⟩ := h3sq
  have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast habc
  have hpar_exists : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ x % 2 = (n : ℤ) % 2 := by
    have hsq4 (k : ℕ) : k ^ 2 % 4 = (k % 2) ^ 2 % 4 := by
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with h | h
      · rw [h]; obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩; ring_nf; omega
      · rw [h]; obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩; ring_nf; omega
    have hsum4 : ((a % 2) ^ 2 + (b % 2) ^ 2 + (c % 2) ^ 2) % 4 = n % 4 := by
      have h1 := hsq4 a; have h2 := hsq4 b; have h3 := hsq4 c
      clear * - habc h1 h2 h3; omega
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hc2 with hc | hc <;> simp [ha, hb, hc] at hsum4
    · omega
    · exact ⟨c, a, b, by linear_combination habcZ, by omega⟩
    · exact ⟨b, a, c, by linear_combination habcZ, by omega⟩
    · exact ⟨a, b, c, by linear_combination habcZ, by omega⟩
    · exact ⟨a, b, c, by linear_combination habcZ, by omega⟩
    · exact ⟨b, a, c, by linear_combination habcZ, by omega⟩
    · exact ⟨c, a, b, by linear_combination habcZ, by omega⟩
    · omega
  obtain ⟨x, y, z, hn, hpar⟩ := hpar_exists
  rcases mod3_cases hn3 hn with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact elim_mod3_A hn3 hn7 hn hpar hbad ha hb
  · exact elim_mod3_A hn3 hn7 (x := x) (y := y) (z := -z) (by linear_combination hn) hpar hbad ha (by clear * - hb; omega)
  · exact elim_mod3_B hgt hsq hn3 hn7 hn hpar hbad ha hb
  · exact elim_mod3_B hgt hsq hn3 hn7 (x := x) (y := y) (z := -z) (by linear_combination hn) hpar hbad ha (by clear * - hb; omega)
  · exact elim_mod3_B hgt hsq hn3 hn7 (x := x) (y := z) (z := y) (by linear_combination hn) hpar hbad ha hb
  · exact elim_mod3_B hgt hsq hn3 hn7 (x := x) (y := z) (z := -y) (by linear_combination hn) hpar hbad ha (by clear * - hb; omega)

end ParInd

namespace OMA.R_mo_322271_R1_H1_R1

open OMA.S_mo_322271

/-- Smallest coordinate parity for squarefree inputs above `14617`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14617 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x _ _ => x % 2 = n % 2)

/-- Middle coordinate parity for squarefree inputs above `15618`. -/
def H2 : Prop :=
  ∀ n : ℕ, 15618 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun _ y _ => y % 2 = n % 2)

/-- Largest coordinate parity for squarefree inputs above `25582` outside the `(3, 7)` split class. -/
def H3 : Prop :=
  ∀ n : ℕ, 25582 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    ¬ (n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) →
    Rep n (fun _ _ z => z % 2 = n % 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_322271_R1.H1 := by
  intro h₁ h₂ h₃ i n hn h4 hsq
  fin_cases i
  · exact h₁ n hn h4 hsq
  · exact h₂ n hn h4 hsq
  · change 25582 < n at hn
    by_cases hsplit : n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    · obtain ⟨a, b, c, -, -, hsum, -⟩ := h₁ n (by omega) h4 hsq
      exact ParInd.max_parity_of_three_sq (by omega) hsq h4 hsplit.1 hsplit.2 ⟨a, b, c, hsum⟩
    · exact h₃ n hn h4 hsq hsplit

end OMA.R_mo_322271_R1_H1_R1
