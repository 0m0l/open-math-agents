import FormalConjectures.GreensOpenProblems.«41»
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Polynomial bound for the pyjama problem

The reduction follows the lattice localization and rotation argument of Kravitz and Leng,
[*Quantitative pyjama*, §7](https://arxiv.org/html/2510.17744v1#S7).

Credit: @UCHAkerman
-/

namespace OMA.R_Green41_green_41_variants_polynomial_bound_R1

open Green41 Set
open scoped BigOperators Pointwise

private noncomputable def rotate (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem rotate_add (θ φ : ℝ) : rotate (θ + φ) = rotate θ * rotate φ := by
  simp only [rotate, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem one_le_norm_gaussian {g : GaussianInt} (hg : g ≠ 0) : 1 ≤ ‖(g : ℂ)‖ := by
  have hpos : (0 : ℝ) < (g.norm : ℝ) := by
    rw [GaussianInt.intCast_real_norm]
    exact Complex.normSq_pos.mpr (by simpa using hg)
  have hnorm : (1 : ℝ) ≤ (g.norm : ℝ) := by
    exact_mod_cast (show 1 ≤ g.norm by exact Int.add_one_le_iff.mpr (by exact_mod_cast hpos))
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at hnorm
  by_contra! h
  nlinarith [norm_nonneg (g : ℂ)]

/-- A fractional lattice point with denominator at most `n` and nonintegral residue
stays away from the coarse lattice at the stated scale. -/
private theorem far_from_coarse_lattice {n m : ℕ} {D z : ℂ} {g q : GaussianInt}
    (hm : m ≤ n) (hD : (n : ℝ) * ((n : ℝ)^10 + 1) < ‖D‖)
    (herr : ‖(m : ℂ) * z - D * (g : ℂ)‖ ≤ (m : ℝ))
    (hresidue : g ≠ (m : GaussianInt) * q) :
    ¬ ‖z - D * (q : ℂ)‖ ≤ (n : ℝ)^10 := by
  intro hclose
  have hresnorm := one_le_norm_gaussian (sub_ne_zero.mpr hresidue)
  have hcast : ((g - (m : GaussianInt) * q : GaussianInt) : ℂ) =
      (g : ℂ) - (m : ℂ) * (q : ℂ) := by simp
  have hmul : ‖(m : ℂ) * (z - D * (q : ℂ))‖ ≤ (m : ℝ) * (n : ℝ)^10 := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg m)
  have hscale : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
  apply (not_le_of_gt hD)
  calc
    ‖D‖ ≤ ‖D * ((g - (m : GaussianInt) * q : GaussianInt) : ℂ)‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left hresnorm (norm_nonneg D)
    _ = ‖(m : ℂ) * (z - D * (q : ℂ)) - ((m : ℂ) * z - D * (g : ℂ))‖ := by
      rw [hcast]
      congr 1
      ring
    _ ≤ (m : ℝ) * (n : ℝ)^10 + (m : ℝ) := (norm_sub_le _ _).trans (add_le_add hmul herr)
    _ = (m : ℝ) * ((n : ℝ)^10 + 1) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ)^10 + 1) := by gcongr

/-- An integer combination of the scaled approximations rounds back to the coarse lattice. -/
private theorem round_to_coarse_lattice {ι : Type*} [Fintype ι] {n : ℕ} {D z : ℂ}
    {θ : ι → ℝ} {m : ι → ℕ} {g : ι → GaussianInt} {c : ι → ℤ}
    (hcomb : (∑ j, ((c j : ℂ) * (m j : ℂ)) * rotate (θ j)) = 1)
    (hweight : (∑ j, |(c j : ℝ)| * (m j : ℝ)) ≤ (n : ℝ)^10)
    (herr : ∀ j, ‖(m j : ℂ) * (rotate (θ j) * z) - D * (g j : ℂ)‖ ≤ (m j : ℝ)) :
    ∃ q : GaussianInt, ‖z - D * (q : ℂ)‖ ≤ (n : ℝ)^10 := by
  refine ⟨∑ j, (c j : GaussianInt) * g j, ?_⟩
  have hsum : (∑ j, (c j : ℂ) *
      ((m j : ℂ) * (rotate (θ j) * z) - D * (g j : ℂ))) =
      z - D * (GaussianInt.toComplex (∑ j, (c j : GaussianInt) * g j)) := by
    simp only [map_sum, map_mul, map_intCast, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext j
      rw [show (c j : ℂ) * ((m j : ℂ) * (rotate (θ j) * z) - D * (g j : ℂ)) =
        (((c j : ℂ) * (m j : ℂ)) * rotate (θ j)) * z -
          D * ((c j : ℂ) * (g j : ℂ)) by ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcomb, one_mul]
  change ‖z - D * (GaussianInt.toComplex _)‖ ≤ _
  rw [← hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hweight)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (herr j) (abs_nonneg _)

/-- A polynomial-size family localizes every missed point near a fractional Gaussian
lattice, with a polynomial bound on the denominators. The scale of the coarse lattice
separates nonintegral residues from the coarse lattice after the rounding step.
This asks for polynomial budgets in the setting of Kravitz and Leng, Lemma 7.1. -/
def H1 : Prop :=
  ∃ A B : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ (Θ : Finset ℝ) (n : ℕ) (D : ℂ),
      (Θ.card : ℝ) ≤ ε ^ (-A) ∧ 0 < n ∧ 2 * (n : ℝ) + 1 ≤ ε ^ (-B) ∧
      (n : ℝ) * ((n : ℝ)^10 + 1) < ‖D‖ ∧
      ∀ z : ℂ, (∀ θ ∈ Θ, rotate θ * z ∉ pyjamaSet ε) →
        ∃ (m : ℕ) (g : GaussianInt), 0 < m ∧ m ≤ n ∧
          ‖(m : ℂ) * z - D * (g : ℂ)‖ ≤ (m : ℝ) ∧
          ∀ q : GaussianInt, g ≠ (m : GaussianInt) * q

/-- A small family of rotations generates 1 by a bounded integer combination
even after each rotation is weighted by an arbitrary denominator up to `n`.
For `n ≥ 2`, the bounds in Kravitz and Leng, Lemma 7.2 give the total weight bound
`2 * n * n^8 ≤ n^10`. For `n = 1`, the zero angle alone gives the certificate. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ V : Finset ℝ, V.card ≤ 2 * n ∧
    ∀ m : V → ℕ, (∀ j, 0 < m j ∧ m j ≤ n) →
      ∃ c : V → ℤ,
        (∑ j, ((c j : ℂ) * (m j : ℂ)) * rotate (j : ℝ)) = 1 ∧
        (∑ j, |(c j : ℝ)| * (m j : ℝ)) ≤ (n : ℝ)^10

theorem main : H1 → H2 → type_of% @Green41.green_41.variants.polynomial_bound := by
  classical
  rintro ⟨A, B, ε₀, hε₀, hlocalize⟩ hcertificate
  refine ⟨A + B, ε₀, hε₀, ?_⟩
  intro ε hε
  obtain ⟨Θ, n, D, hΘ, hn, hbudget, hD, hmiss⟩ := hlocalize ε hε
  obtain ⟨V, hV, hcomb⟩ := hcertificate n hn
  let angles := (Θ ×ˢ (insert 0 V)).image (fun p : ℝ × ℝ ↦ -(p.1 + p.2))
  have hcover : (⋃ θ ∈ angles, Complex.exp ((θ : ℂ) * Complex.I) • pyjamaSet ε) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_contra hnot
    have hmiss' (φ : ℝ) (hφ : φ ∈ insert 0 V) :
        ∀ θ ∈ Θ, rotate θ * (rotate φ * z) ∉ pyjamaSet ε := by
      intro θ hθ hhit
      apply hnot
      have hangle : -(θ + φ) ∈ angles :=
        Finset.mem_image.mpr ⟨(θ, φ), Finset.mem_product.mpr ⟨hθ, hφ⟩, rfl⟩
      refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hangle, mem_smul_set.mpr ⟨_, hhit, ?_⟩⟩⟩
      change rotate (-(θ + φ)) * (rotate θ * (rotate φ * z)) = z
      rw [← mul_assoc (rotate θ), ← rotate_add, ← mul_assoc, ← rotate_add, neg_add_cancel]
      simp [rotate]
    have hbase : ∀ θ ∈ Θ, rotate θ * z ∉ pyjamaSet ε := by
      simpa [rotate] using hmiss' 0 (Finset.mem_insert_self 0 V)
    obtain ⟨m₀, g₀, _, hm₀, herr₀, hresidue⟩ := hmiss z hbase
    have htests (j : V) := hmiss (rotate (j : ℝ) * z)
      (hmiss' j (Finset.mem_insert_of_mem j.property))
    choose m g hmpos hmle herr _ using htests
    obtain ⟨c, hc, hweight⟩ := hcomb m (fun j ↦ ⟨hmpos j, hmle j⟩)
    obtain ⟨q, hq⟩ := round_to_coarse_lattice hc hweight herr
    exact far_from_coarse_lattice hm₀ hD herr₀ (hresidue q) hq
  have hcard : angles.card ≤ Θ.card * (2 * n + 1) := by
    calc
      angles.card ≤ (Θ ×ˢ (insert 0 V)).card := Finset.card_image_le
      _ = Θ.card * (insert 0 V).card := Finset.card_product _ _
      _ ≤ Θ.card * (2 * n + 1) :=
        Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hV 1))
  have hmin : minCopies ε ≤ angles.card :=
    Nat.sInf_le (s := coveringCopies ε) ⟨angles, rfl, hcover⟩
  calc
    (minCopies ε : ℝ) ≤ (angles.card : ℝ) := by exact_mod_cast hmin
    _ ≤ (Θ.card : ℝ) * (2 * (n : ℝ) + 1) := by exact_mod_cast hcard
    _ ≤ ε ^ (-A) * ε ^ (-B) :=
      mul_le_mul hΘ hbudget (by positivity) (Real.rpow_nonneg hε.1.le _)
    _ = ε ^ (-(A + B)) := by rw [← Real.rpow_add hε.1, neg_add]

end OMA.R_Green41_green_41_variants_polynomial_bound_R1
