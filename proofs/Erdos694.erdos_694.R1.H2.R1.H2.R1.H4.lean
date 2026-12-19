import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1_H2_R1
import Mathlib

/-!
The quadratic range of Proposition 9.1 of Matomäki, Merikoski and Teräväinen,
“Primes in arithmetic progressions and short intervals without L-functions”
(arXiv:2401.17570). The Fourier identities below use Mathlib's finite abelian
character orthogonality.
-/

open Finset Complex

namespace PrimeTripleConvolution

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

private noncomputable def coeff (g : A → ℝ) (ψ : AddChar A ℂ) : ℂ :=
  ∑ x, (g x : ℂ) * ψ x

private lemma coeff_zero (g : A → ℝ) :
    coeff g 0 = ((∑ x, g x : ℝ) : ℂ) := by
  simp [coeff]

-- Character orthogonality leaves only the diagonal terms in this sum.
private lemma coeff_energy (g : A → ℝ) :
    ∑ ψ : AddChar A ℂ, normSq (coeff g ψ) =
      (Fintype.card A : ℝ) * ∑ x, (g x) ^ 2 := by
  classical
  have expand (ψ : AddChar A ℂ) :
      (↑(normSq (coeff g ψ)) : ℂ) =
        ∑ x, ∑ y, ((g x : ℂ) * g y) * ψ (x - y) := by
    rw [← Complex.mul_conj, coeff, map_sum, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [map_mul, conj_ofReal, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [expand]
  calc
    _ = ∑ x, ∑ y, ∑ ψ : AddChar A ℂ, ((g x : ℂ) * g y) * ψ (x-y) := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, if_true, pow_two]
      rw [← Finset.sum_mul, mul_comm]

-- Only triples with zero sum survive orthogonality in the cubic moment.
private lemma coeff_cubes (g : A → ℝ) :
    ∑ ψ : AddChar A ℂ, (coeff g ψ ^ 3).re =
      (Fintype.card A : ℝ) * ∑ x, ∑ y, g x * g y * g (-(x+y)) := by
  classical
  have expand (ψ : AddChar A ℂ) :
      coeff g ψ ^ 3 =
        ∑ x, ∑ y, ∑ z, ((g x : ℂ) * g y * g z) * ψ (x+y+z) := by
    simp only [coeff, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [ψ.map_add_eq_mul]
    ring
  have identity :
      (∑ ψ : AddChar A ℂ, coeff g ψ ^ 3) =
        (Fintype.card A : ℂ) * ∑ x, ∑ y, (g x : ℂ) * g y * g (-(x+y)) := by
    simp_rw [expand]
    calc
      _ = ∑ x, ∑ y, ∑ z, ∑ ψ : AddChar A ℂ, ((g x : ℂ) * g y * g z) * ψ (x+y+z) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, add_eq_zero_iff_eq_neg',
          mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_comm _ _
  have h := congrArg Complex.re identity
  simpa [Complex.re_sum, Complex.mul_re] using h

private lemma complex_char_bound (g : A → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (ψ : AddChar A ℂ) (hψ : ψ + ψ ≠ 0) :
    ‖coeff g ψ‖ ≤ (2546/7200 : ℝ) * Fintype.card A := by
  classical
  let w := coeff g ψ
  -- Project onto the direction of the coefficient and use Cauchy–Schwarz.
  let b (x : A) := ((starRingEnd ℂ) w * ψ x).re
  let M : ℝ := Fintype.card A
  have hψ0 : ψ ≠ 0 := by
    intro h
    simp [h] at hψ
  have sumψ : ∑ x, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ0
  have sumψ2 : ∑ x, ψ x ^ 2 = 0 := by
    simpa only [AddChar.add_apply, pow_two] using AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have sum_b : ∑ x, b x = 0 := by
    simp only [b, ← Complex.re_sum, ← mul_sum, sumψ, mul_zero, zero_re]
  have sum_gb : ∑ x, g x * b x = normSq w := by
    have hab (x : A) : g x * b x = ((starRingEnd ℂ) w * ((g x : ℂ) * ψ x)).re := by
      dsimp [b]
      rw [← mul_left_comm (g x : ℂ)]
      simp [Complex.mul_re]
    simp_rw [hab, ← Complex.re_sum, ← mul_sum]
    change (((starRingEnd ℂ) w) * w).re = normSq w
    rw [mul_comm, Complex.mul_conj, ofReal_re]
  have norm_eq (x : A) : normSq ((starRingEnd ℂ) w * ψ x) = normSq w := by
    rw [normSq_mul, normSq_conj, normSq_eq_norm_sq (ψ x), ψ.norm_apply, one_pow, mul_one]
  have square_identity (z : ℂ) : 2 * z.re ^ 2 = normSq z + (z ^ 2).re := by
    simp [pow_two, Complex.mul_re, normSq_apply]
    ring
  have sum_b2 : 2 * ∑ x, b x ^ 2 = M * normSq w := by
    rw [mul_sum]
    simp_rw [b, square_identity, sum_add_distrib, norm_eq, sum_const, card_univ,
      nsmul_eq_mul, ← Complex.re_sum, mul_pow, ← mul_sum, sumψ2, mul_zero, zero_re, add_zero, M]
  have centered : ∑ x, (2*g x - 1)*b x = 2 * normSq w := by
    simp_rw [sub_mul, mul_assoc, one_mul, sum_sub_distrib, ← mul_sum, sum_gb, sum_b, sub_zero]
  have square_bound : ∑ x, (2*g x - 1)^2 ≤ M := by
    have hb (x : A) : (2*g x - 1)^2 ≤ 1 := by
      have hh : |2 * g x - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hg0 x], by linarith [hg1 x]⟩
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    exact (sum_le_sum fun x _ => hb x).trans (by simp [M])
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun x => 2*g x-1) b
  rw [centered] at cs
  have cs' := cs.trans (mul_le_mul_of_nonneg_right square_bound (sum_nonneg fun _ _ => sq_nonneg _))
  have hnorm : normSq w ≤ M^2 / 8 := by
    by_cases hw : w = 0
    · simp [hw]
      positivity
    · have hn : 0 < normSq w := Complex.normSq_pos.mpr hw
      by_contra! hc
      have hi := mul_lt_mul_of_pos_right hc hn
      nlinarith only [cs', congrArg (M * ·) sum_b2, hi]
  have bound : ‖w‖ ^ 2 ≤ ((2546/7200 : ℝ)*M)^2 := by
    rw [← normSq_eq_norm_sq]
    apply hnorm.trans
    nlinarith only [sq_nonneg M]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp bound

open scoped Classical in
private lemma quadratic_char_bound (g : A → ℝ) (δ η : ℝ)
    (hmean : ∑ x, g x = δ * Fintype.card A)
    (hindex : ∀ H : Subgroup (Multiplicative A), H.index = 2 →
      η / 2 * Fintype.card A ≤ ∑ x : A, if Multiplicative.ofAdd x ∈ H then g x else 0)
    (ψ : AddChar A ℂ) (hψ0 : ψ ≠ 0) (hψ : ψ + ψ = 0) :
    -(δ-η) * Fintype.card A * normSq (coeff g ψ) ≤ (coeff g ψ ^ 3).re := by
  classical
  let H := ψ.toMonoidHom.ker
  let M : ℝ := Fintype.card A
  have signs (x : A) : ψ x = 1 ∨ ψ x = -1 := by
    apply sq_eq_one_iff.mp
    simpa only [pow_two, AddChar.add_apply, AddChar.zero_apply] using
      congrArg (fun φ : AddChar A ℂ => φ x) hψ
  have hker (x : A) : Multiplicative.ofAdd x ∈ H ↔ ψ x = 1 := Iff.rfl
  have hχ (x : A) : (ψ x).re = (if Multiplicative.ofAdd x ∈ H then 2 else 0) - 1 := by
    rcases signs x with hx | hx <;> norm_num [hker, hx]
  have eq_real_sum (f : A → ℝ) :
      (coeff f ψ).re = 2 * (∑ x : A, if Multiplicative.ofAdd x ∈ H then f x else 0) -
        ∑ x, f x := by
    have hterm (x : A) :
        ((f x : ℂ) * ψ x).re = 2 * (if Multiplicative.ofAdd x ∈ H then f x else 0) - f x := by
      rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hχ]
      split_ifs <;> ring
    simp_rw [coeff, Complex.re_sum, hterm, sum_sub_distrib, ← mul_sum]
  have sumψ : ∑ x, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ0
  have countH : Nat.card H = (univ.filter fun x : A => Multiplicative.ofAdd x ∈ H).card := by
    let E : H ≃ {x : A // Multiplicative.ofAdd x ∈ H} :=
      { toFun := fun x => ⟨x.val.toAdd, x.property⟩
        invFun := fun x => ⟨Multiplicative.ofAdd x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hMass := eq_real_sum (fun _ => 1)
  have hCount : 2 * (Nat.card H : ℝ) = (Fintype.card A : ℝ) := by
    rw [show coeff (fun _ => 1) ψ = 0 by simpa [coeff] using sumψ,
      zero_re, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← countH] at hMass
    linarith
  have hcN : 2 * Nat.card H = Fintype.card A := by exact_mod_cast hCount
  have hi : H.index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [H.index_mul_card, hcN, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
  have re_bound : -(δ-η)*M ≤ (coeff g ψ).re := by
    have toKernelDecidable :
        (∑ x : A, @ite ℝ (Multiplicative.ofAdd x ∈ H)
          (Classical.propDecidable _) (g x) 0) =
          ∑ x : A, if Multiplicative.ofAdd x ∈ H then g x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : Multiplicative.ofAdd x ∈ H <;> simp [hx]
    have mass := hindex H hi
    rw [toKernelDecidable] at mass
    calc
      -(δ-η)*M = 2 * (η / 2 * M) - δ * M := by ring
      _ ≤ 2 * (∑ x : A, if Multiplicative.ofAdd x ∈ H then g x else 0) - δ * M :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left mass (by norm_num : (0 : ℝ) ≤ 2)) _
      _ = (coeff g ψ).re := by rw [eq_real_sum, hmean]
  have imag_zero : (coeff g ψ).im = 0 := by
    rw [coeff, Complex.im_sum]
    apply sum_eq_zero
    intro x _
    rcases signs x with hx | hx <;> simp [hx]
  have hc : (coeff g ψ ^ 3).re = (coeff g ψ).re * normSq (coeff g ψ) := by
    simp [pow_succ, Complex.mul_re, normSq_apply, imag_zero]
    ring
  rw [hc]
  exact mul_le_mul_of_nonneg_right re_bound (normSq_nonneg _)

open scoped Classical in
theorem lower_bound (g : A → ℝ) (δ η : ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hmean : ∑ x, g x = δ * Fintype.card A)
    (hdelta : (2546/7200 : ℝ) ≤ δ-η)
    (hindex : ∀ H : Subgroup (Multiplicative A), H.index = 2 →
      η / 2 * Fintype.card A ≤ ∑ x : A, if Multiplicative.ofAdd x ∈ H then g x else 0) :
    (Fintype.card A : ℝ)^2 * (δ^3 - (δ-η)*(δ-δ^2)) ≤
      ∑ x, ∑ y, g x * g y * g (-(x+y)) := by
  classical
  let M : ℝ := Fintype.card A
  let B : ℝ := (δ-η) * M
  let F := coeff g
  let S := (univ : Finset (AddChar A ℂ)).erase 0
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hterm (ψ : AddChar A ℂ) (hψ0 : ψ ≠ 0) :
      -B * normSq (F ψ) ≤ (F ψ ^ 3).re := by
    by_cases hψ : ψ + ψ = 0
    · convert quadratic_char_bound g δ η hmean hindex ψ hψ0 hψ using 1
      dsimp [B, M]
      ring
    · have hnorm : ‖F ψ‖ ≤ B :=
        (complex_char_bound g hg0 hg1 ψ hψ).trans
          (mul_le_mul_of_nonneg_right hdelta hM.le)
      have hre : -‖F ψ‖ ^ 3 ≤ (F ψ ^ 3).re := by
        have hp := (abs_le.mp (Complex.abs_re_le_norm (F ψ ^ (3 : ℕ)))).1
        exact (neg_le_neg (Complex.norm_pow (F ψ) 3).le).trans hp
      refine le_trans ?_ hre
      rw [normSq_eq_norm_sq]
      nlinarith only [mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖F ψ‖)]
  have zeroF : F 0 = ((δ * M : ℝ) : ℂ) := by
    change coeff g 0 = _
    rw [coeff_zero, hmean]
  have zeroSq : normSq (F 0) = (δ*M)^2 := by rw [zeroF, normSq_ofReal, pow_two]
  have zeroCube : (F 0 ^ 3).re = (δ*M)^3 := by rw [zeroF, ← ofReal_pow, ofReal_re]
  have hg2 : ∑ x, (g x)^2 ≤ ∑ x, g x := by
    apply sum_le_sum
    intro x _
    rw [pow_two]
    exact mul_le_of_le_one_right (hg0 x) (hg1 x)
  have energy := coeff_energy g
  change ∑ ψ, normSq (F ψ) = M * ∑ x, (g x)^2 at energy
  have normRemaining : ∑ ψ ∈ S, normSq (F ψ) ≤ M^2*δ - (δ*M)^2 := by
    have split := sum_erase_add (univ : Finset (AddChar A ℂ)) (fun ψ => normSq (F ψ)) (mem_univ 0)
    change (∑ ψ ∈ S, normSq (F ψ)) + normSq (F 0) = _ at split
    rw [energy, zeroSq] at split
    rw [hmean] at hg2
    nlinarith only [split, mul_le_mul_of_nonneg_left hg2 hM.le]
  have remain : -B * (M^2*δ - (δ*M)^2) ≤ ∑ ψ ∈ S, (F ψ ^ 3).re := by
    calc
      _ ≤ -B * ∑ ψ ∈ S, normSq (F ψ) :=
        mul_le_mul_of_nonpos_left normRemaining (neg_nonpos.mpr hB)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun ψ hmem => hterm ψ (mem_erase.mp hmem).1
  apply (mul_le_mul_iff_of_pos_left hM).mp
  calc
    _ = (δ*M)^3 - B * (M^2*δ - (δ*M)^2) := by dsimp [B, M]; ring
    _ ≤ (∑ ψ ∈ S, (F ψ ^ 3).re) + (F 0 ^ 3).re := by rw [zeroCube]; linarith
    _ = ∑ ψ, (F ψ ^ 3).re := sum_erase_add _ _ (mem_univ _)
    _ = _ := coeff_cubes g

end PrimeTripleConvolution

theorem OMA.solution : OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1.H4 := by
  intro G _ _ _ g δ η hg0 hg1 hmean hdelta hindex
  letI : Fintype (Additive G) := ‹Fintype G›
  letI : DecidableEq (Additive G) := ‹DecidableEq G›
  exact PrimeTripleConvolution.lower_bound (A := Additive G) g δ η hg0 hg1 hmean hdelta hindex
