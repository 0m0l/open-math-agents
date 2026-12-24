import OMAStatements.S_mo_309548
import Mathlib

open OMA.S_mo_309548
open scoped Matrix Matrix.Norms.Operator

namespace OMAMo309548Proof

private lemma hasSum_even_exp (r : ℝ) :
    HasSum (fun k : ℕ => r ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh r) := by
  have hpos : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp r)
  have hneg : HasSum (fun n : ℕ => (-r) ^ n / (n.factorial : ℝ)) (Real.exp (-r)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-r))
  have havg : HasSum (fun n : ℕ => (r ^ n + (-r) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh r) := by
    rw [Real.cosh_eq]
    have h := (hpos.add hneg).div_const 2
    refine h.congr_fun fun n => ?_
    ring
  have hsub := ((show Function.Injective (fun k : ℕ => 2 * k) from fun a b h => by change 2 * a = 2 * b at h; omega).hasSum_iff
    (f := fun n : ℕ => (r ^ n + (-r) ^ n) / (2 * (n.factorial : ℝ))) ?_).mpr havg
  · refine hsub.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]; ring
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, by change 2 * k = n; omega⟩ hn
    · rw [hk, neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num]; ring

private lemma hasSum_odd_exp (r : ℝ) :
    HasSum (fun k : ℕ => r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh r) := by
  have hpos : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp r)
  have hneg : HasSum (fun n : ℕ => (-r) ^ n / (n.factorial : ℝ)) (Real.exp (-r)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-r))
  have havg : HasSum (fun n : ℕ => (r ^ n - (-r) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh r) := by
    rw [Real.sinh_eq]
    have h := (hpos.sub hneg).div_const 2
    refine h.congr_fun fun n => ?_
    ring
  have hsub := ((show Function.Injective (fun k : ℕ => 2 * k + 1) from fun a b h => by change 2 * a + 1 = 2 * b + 1 at h; omega).hasSum_iff
    (f := fun n : ℕ => (r ^ n - (-r) ^ n) / (2 * (n.factorial : ℝ))) ?_).mpr havg
  · refine hsub.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num]; ring
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, neg_pow, show (-1 : ℝ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]; ring
    · exact absurd ⟨k, by change 2 * k + 1 = n; omega⟩ hn

private lemma hasSum_even_cos (r : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cos r) := by
  have hpos : HasSum (fun n : ℕ => (Complex.I * r) ^ n / (n.factorial : ℂ)) (Complex.exp (Complex.I * r)) := by
    simpa [Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (Complex.I * r))
  have hre : HasSum (fun n : ℕ => ((Complex.I * r) ^ n / (n.factorial : ℂ)).re) (Real.cos r) := by
    have h := Complex.reCLM.hasSum hpos
    simpa [mul_comm Complex.I (r : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hsub := ((show Function.Injective (fun k : ℕ => 2 * k) from fun a b h => by change 2 * a = 2 * b at h; omega).hasSum_iff
    (f := fun n : ℕ => ((Complex.I * r) ^ n / (n.factorial : ℂ)).re) ?_).mpr hre
  · refine hsub.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    have : ((-1 : ℂ) ^ k * (r : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)) =
        (((-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, by change 2 * k = n; omega⟩ hn
    · rw [hk, mul_pow, pow_add, pow_mul Complex.I 2 k, Complex.I_sq, pow_one]
      have : ((-1 : ℂ) ^ k * Complex.I * (r : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
          (((-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma hasSum_odd_sin (r : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sin r) := by
  have hpos : HasSum (fun n : ℕ => (Complex.I * r) ^ n / (n.factorial : ℂ)) (Complex.exp (Complex.I * r)) := by
    simpa [Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (Complex.I * r))
  have him : HasSum (fun n : ℕ => ((Complex.I * r) ^ n / (n.factorial : ℂ)).im) (Real.sin r) := by
    have h := Complex.imCLM.hasSum hpos
    simpa [mul_comm Complex.I (r : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hsub := ((show Function.Injective (fun k : ℕ => 2 * k + 1) from fun a b h => by change 2 * a + 1 = 2 * b + 1 at h; omega).hasSum_iff
    (f := fun n : ℕ => ((Complex.I * r) ^ n / (n.factorial : ℂ)).im) ?_).mpr him
  · refine hsub.congr_fun fun k => ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow, show Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I by rw [pow_add, pow_mul, Complex.I_sq, pow_one]]
    have : ((-1 : ℂ) ^ k * Complex.I * (r : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
        (((-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      have : ((-1 : ℂ) ^ k * (r : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)) =
          (((-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    · exact absurd ⟨k, by change 2 * k + 1 = n; omega⟩ hn

private lemma exp_split_even_odd {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (e o : ℕ → Matrix (Fin n) (Fin n) ℝ) (E O : Matrix (Fin n) (Fin n) ℝ)
    (he_eq : ∀ k : ℕ, ((2 * k).factorial : ℝ)⁻¹ • X ^ (2 * k) = e k)
    (ho_eq : ∀ k : ℕ, ((2 * k + 1).factorial : ℝ)⁻¹ • X ^ (2 * k + 1) = o k)
    (hE : HasSum e E) (hO : HasSum o O) : expM X = E + O := by
  unfold expM
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  let f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => ((k.factorial : ℝ)⁻¹) • X ^ k
  have he' : HasSum (fun k : ℕ => f (2 * k)) E := hE.congr_fun fun k => (he_eq k)
  have ho' : HasSum (fun k : ℕ => f (2 * k + 1)) O := hO.congr_fun fun k => (ho_eq k)
  have he_ext : HasSum (fun m : ℕ => if Even m then f m else 0) E := by
    rw [← (show Function.Injective (fun k : ℕ => 2 * k) from fun a b h => by dsimp only at h; omega).hasSum_iff]
    · refine he'.congr_fun fun k => by simp [even_two_mul]
    · intro m hm; simp only [Set.mem_range, not_exists] at hm
      rw [if_neg]; rintro ⟨k, hk⟩; exact hm k (by omega)
  have ho_ext : HasSum (fun m : ℕ => if Even m then 0 else f m) O := by
    rw [← (show Function.Injective (fun k : ℕ => 2 * k + 1) from fun a b h => by dsimp only at h; omega).hasSum_iff]
    · refine ho'.congr_fun fun k => by simp [Nat.not_even_bit1]
    · intro m hm; simp only [Set.mem_range, not_exists] at hm
      rw [if_pos]; rcases Nat.even_or_odd m with he | ⟨k, hk⟩
      · exact he
      · exact absurd (by omega) (hm k)
  have hsum : HasSum f (E + O) := (he_ext.add ho_ext).congr_fun fun m => by by_cases h : Even m <;> simp [h]
  exact hsum.tsum_eq

private lemma exp_eq_cosh_sinh {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (hsq : X * X = (r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    expM X = Real.cosh r • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (if r = 0 then 1 else Real.sinh r / r) • X := by
  have hpow : ∀ k : ℕ, X ^ (2 * k) = (r ^ (2 * k)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      X ^ (2 * k + 1) = (r ^ (2 * k)) • X := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hev : X ^ (2 * (k + 1)) = (r ^ (2 * (k + 1))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        calc X ^ (2 * (k + 1)) = X ^ (2 * k) * (X * X) := by rw [← pow_two, ← pow_add]; ring_nf
          _ = ((r ^ (2 * k)) • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((r ^ 2) • 1) := by rw [ih.1, hsq]
          _ = (r ^ (2 * (k + 1))) • 1 := by rw [smul_mul_smul_comm, mul_one, ← pow_add]; ring_nf
      exact ⟨hev, by rw [pow_succ, hev, smul_mul_assoc, one_mul]⟩
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl, Real.cosh_zero, one_smul, one_smul]
    unfold expM; rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k)
        (∑ k ∈ ({0, 1} : Finset ℕ), ((k.factorial : ℝ)⁻¹) • X ^ k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, ← two_mul, (hpow m).1, zero_pow (by omega), zero_smul, smul_zero]
      · rw [hm, (hpow m).2, zero_pow (by omega), zero_smul, smul_zero]
    dsimp only; rw [hsum.tsum_eq]; simp
  · rw [if_neg hr]
    refine exp_split_even_odd X
      (fun k => (r ^ (2 * k) / ((2 * k).factorial : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun k => (r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) / r) • X)
      (Real.cosh r • 1) ((Real.sinh r / r) • X) ?_ ?_ ?_ ?_
    · intro k; rw [(hpow k).1, smul_smul, div_eq_inv_mul]
    · intro k; rw [(hpow k).2, smul_smul]
      congr 1; field_simp; ring
    · exact (hasSum_even_exp r).smul_const (1 : Matrix (Fin n) (Fin n) ℝ)
    · exact ((hasSum_odd_exp r).div_const r).smul_const X

private lemma exp_eq_cos_sin {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr : r ≠ 0)
    (hsq : X * X = -(r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    expM X = Real.cos r • (1 : Matrix (Fin n) (Fin n) ℝ) + (Real.sin r / r) • X := by
  have hpow : ∀ k : ℕ, X ^ (2 * k) = ((-1 : ℝ) ^ k * r ^ (2 * k)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      X ^ (2 * k + 1) = ((-1 : ℝ) ^ k * r ^ (2 * k)) • X := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hev : X ^ (2 * (k + 1)) = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        calc X ^ (2 * (k + 1)) = X ^ (2 * k) * (X * X) := by rw [← pow_two, ← pow_add]; ring_nf
          _ = (((-1 : ℝ) ^ k * r ^ (2 * k)) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (-(r ^ 2) • 1) := by rw [ih.1, hsq]
          _ = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • 1 := by rw [smul_mul_smul_comm, mul_one]; congr 1; ring
      exact ⟨hev, by rw [pow_succ, hev, smul_mul_assoc, one_mul]⟩
  refine exp_split_even_odd X
    (fun k => ((-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k).factorial : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun k => ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) / r) • X)
    (Real.cos r • 1) ((Real.sin r / r) • X) ?_ ?_ ?_ ?_
  · intro k; rw [(hpow k).1, smul_smul]; congr 1; ring
  · intro k; rw [(hpow k).2, smul_smul]; congr 1; field_simp; ring
  · exact (hasSum_even_cos r).smul_const (1 : Matrix (Fin n) (Fin n) ℝ)
  · exact ((hasSum_odd_sin r).div_const r).smul_const X

private lemma exp_eq_rodrigues {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr : r ≠ 0)
    (hcub : X * X * X = -(r ^ 2) • X) :
    expM X = (1 : Matrix (Fin n) (Fin n) ℝ) + (Real.sin r / r) • X +
      ((1 - Real.cos r) / r ^ 2) • (X * X) := by
  have hpow : ∀ k : ℕ,
      X ^ (2 * k + 2) = ((-1 : ℝ) ^ k * r ^ (2 * k)) • (X * X) ∧
      X ^ (2 * k + 1) = ((-1 : ℝ) ^ k * r ^ (2 * k)) • X := by
    intro k; induction k with
    | zero => simp [pow_two]
    | succ k ih =>
      have ho : X ^ (2 * (k + 1) + 1) = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • X := by
        calc X ^ (2 * (k + 1) + 1) = X ^ (2 * k + 2) * X := by rw [← pow_succ]; ring_nf
          _ = (((-1 : ℝ) ^ k * r ^ (2 * k)) • (X * X)) * X := by rw [ih.1]
          _ = ((-1 : ℝ) ^ k * r ^ (2 * k)) • (X * X * X) := by rw [smul_mul_assoc]
          _ = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • X := by rw [hcub, smul_smul]; congr 1; ring
      have he : X ^ (2 * (k + 1) + 2) = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • (X * X) := by
        calc X ^ (2 * (k + 1) + 2) = X ^ (2 * (k + 1) + 1) * X := by rw [← pow_succ]
          _ = (((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • X) * X := by rw [ho]
          _ = ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1))) • (X * X) := by rw [smul_mul_assoc]
      exact ⟨he, ho⟩
  have hE : HasSum (fun k : ℕ => ((2 * k).factorial : ℝ)⁻¹ • X ^ (2 * k))
      ((1 : Matrix (Fin n) (Fin n) ℝ) + ((1 - Real.cos r) / r ^ 2) • (X * X)) := by
    have hcos_tail' : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (2 * k) / ((2 * k + 2).factorial : ℝ))
        ((1 - Real.cos r) / r ^ 2) := by
      have h1 : HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
          (Real.cos r - 1) := by
        have h := (hasSum_nat_add_iff' 1).mpr (hasSum_even_cos r)
        simpa using h
      have h2 := h1.div_const (-(r ^ 2))
      have heq_rhs : (Real.cos r - 1) / -(r ^ 2) = (1 - Real.cos r) / r ^ 2 := by field_simp; ring
      rw [heq_rhs] at h2
      refine h2.congr_fun fun k => ?_
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_succ, pow_add]; field_simp
    have htail_mat : HasSum (fun k : ℕ => ((2 * (k + 1)).factorial : ℝ)⁻¹ • X ^ (2 * (k + 1)))
        (((1 - Real.cos r) / r ^ 2) • (X * X)) := by
      refine (hcos_tail'.smul_const (X * X)).congr_fun fun k => ?_
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, (hpow k).1, smul_smul]; congr 1; ring
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using htail_mat
  have hO : HasSum (fun k : ℕ => ((2 * k + 1).factorial : ℝ)⁻¹ • X ^ (2 * k + 1))
      ((Real.sin r / r) • X) := by
    refine (((hasSum_odd_sin r).div_const r).smul_const X).congr_fun fun k => ?_
    rw [(hpow k).2, smul_smul]; congr 1; field_simp; ring
  have h := exp_split_even_odd X _ _ _ _ (fun _ => rfl) (fun _ => rfl) hE hO
  rw [h]; abel

private lemma sym0_sq (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    X * X = (X 0 0 ^ 2 + X 0 1 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have htr : X 0 0 + X 1 1 = 0 := by
    have : X.trace = 0 := hX.1
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using this
  have hsym : X 1 0 = X 0 1 := by have := congrFun (congrFun hX.2 0) 1; simpa [Matrix.transpose_apply] using this
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hsym, show X 1 1 = -X 0 0 by linarith] <;> ring

private lemma sl2_sq (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sl2R) :
    X * X = (X 0 0 ^ 2 + X 0 1 * X 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have htr : X 0 0 + X 1 1 = 0 := by
    have : X.trace = 0 := hX
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using this
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, show X 1 1 = -X 0 0 by linarith] <;> ring

private lemma sym0_exp_formula (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    let r := Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2)
    expM X = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (if r = 0 then 1 else Real.sinh r / r) • X := by
  intro r
  have hr2 : r ^ 2 = X 0 0 ^ 2 + X 0 1 ^ 2 := Real.sq_sqrt (by positivity)
  exact exp_eq_cosh_sinh X r (by rw [hr2]; exact sym0_sq X hX)

private lemma sym0_exp_isSL (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    isSL 2 (expM X) := by
  unfold isSL
  set r := Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2)
  have hf := sym0_exp_formula X hX
  dsimp only at hf; rw [hf]
  have htr : X 0 0 + X 1 1 = 0 := by
    have : X.trace = 0 := hX.1
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using this
  have hsym : X 1 0 = X 0 1 := by have := congrFun (congrFun hX.2 0) 1; simpa [Matrix.transpose_apply] using this
  have hr2 : r ^ 2 = X 0 0 ^ 2 + X 0 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [Matrix.det_fin_two]
  by_cases hr : r = 0
  · rw [if_pos hr]
    have hcosh : Real.cosh r = 1 := by rw [hr, Real.cosh_zero]
    rw [hcosh]
    rw [hr] at hr2
    have h0 : X 0 0 = 0 ∧ X 0 1 = 0 := ⟨by nlinarith [hr2, sq_nonneg (X 0 0), sq_nonneg (X 0 1)],
      by nlinarith [hr2, sq_nonneg (X 0 0), sq_nonneg (X 0 1)]⟩
    simp [h0.1, h0.2, hsym, show X 1 1 = 0 by linarith]
  · rw [if_neg hr]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, zero_add]
    have h11 : X 1 1 = -X 0 0 := by linarith
    rw [h11, hsym]
    have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    have : (Real.cosh r + Real.sinh r / r * X 0 0) * (Real.cosh r + Real.sinh r / r * -X 0 0) -
        Real.sinh r / r * X 0 1 * (Real.sinh r / r * X 0 1) =
        Real.cosh r ^ 2 - (Real.sinh r / r) ^ 2 * (X 0 0 ^ 2 + X 0 1 ^ 2) := by ring
    rw [this, ← hr2, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr), hcs]

private lemma so2_decomp : Disjoint so2Lie sym0 ∧ so2Lie ⊔ sym0 = sl2R := by
  constructor
  · rw [disjoint_iff]; ext X; constructor
    · intro ⟨h1, h2⟩
      change X = 0
      have : X = -X := h2.2.symm.trans h1.2
      ext i j; have hij := congrFun (congrFun this i) j; simp at hij; change X i j = 0; linarith
    · intro hX; simp only [Submodule.mem_bot] at hX; rw [hX]; exact ⟨zero_mem _, zero_mem _⟩
  · ext X; constructor
    · intro hX
      rw [Submodule.mem_sup] at hX; obtain ⟨A, hA, B, hB, rfl⟩ := hX
      change (A + B).trace = 0; rw [Matrix.trace_add, hA.1, hB.1, add_zero]
    · intro hX
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℝ) • (X - X.transpose), ?_, (1 / 2 : ℝ) • (X + X.transpose), ?_, ?_⟩
      · exact ⟨by change ((1 / 2 : ℝ) • (X - X.transpose)).trace = 0; rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_transpose, hX]; simp,
          by ext i j; simp; ring⟩
      · exact ⟨by change ((1 / 2 : ℝ) • (X + X.transpose)).trace = 0; rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, hX]; simp,
          by ext i j; simp; ring⟩
      · ext i j; simp; ring

private lemma so2_ad_sym0 (g X : Matrix (Fin 2) (Fin 2) ℝ) (hg : so2Sub g) (hX : X ∈ sym0) :
    g * X * g.transpose ∈ sym0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, hg.1, Matrix.one_mul]; exact hX.1
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.2, Matrix.mul_assoc]

private lemma exp_sym0_symm (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    (expM X).transpose = expM X := by
  unfold expM; rw [← Matrix.exp_transpose, hX.2]

private lemma exp_sym0_mul_self (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    expM X * expM X = expM ((2 : ℝ) • X) := by
  unfold expM
  rw [← Matrix.exp_add_of_commute X X (Commute.refl X), two_smul]

private lemma sym0_inj (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ) (h₁ : X₁ ∈ sym0) (h₂ : X₂ ∈ sym0)
    (heq : ∃ h : Matrix (Fin 2) (Fin 2) ℝ, so2Sub h ∧ expM X₂ = expM X₁ * h) :
    X₁ = X₂ := by
  obtain ⟨h, hh, hmul⟩ := heq
  have hsq_eq : expM ((2 : ℝ) • X₂) = expM ((2 : ℝ) • X₁) := by
    rw [← exp_sym0_mul_self X₂ h₂, ← exp_sym0_mul_self X₁ h₁]
    calc expM X₂ * expM X₂ = expM X₂ * (expM X₂).transpose := by rw [exp_sym0_symm X₂ h₂]
      _ = (expM X₁ * h) * (expM X₁ * h).transpose := by rw [hmul]
      _ = expM X₁ * (h * h.transpose) * (expM X₁).transpose := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = expM X₁ * expM X₁ := by
          have hht : h * h.transpose = 1 := mul_eq_one_comm.mp hh.1
          rw [hht, Matrix.mul_one, exp_sym0_symm X₁ h₁]
  have hf1 := sym0_exp_formula ((2 : ℝ) • X₁) (Submodule.smul_mem _ 2 h₁)
  have hf2 := sym0_exp_formula ((2 : ℝ) • X₂) (Submodule.smul_mem _ 2 h₂)
  dsimp only at hf1 hf2
  set r₁ := Real.sqrt (((2 : ℝ) • X₁) 0 0 ^ 2 + ((2 : ℝ) • X₁) 0 1 ^ 2)
  set r₂ := Real.sqrt (((2 : ℝ) • X₂) 0 0 ^ 2 + ((2 : ℝ) • X₂) 0 1 ^ 2)
  have htr1 : (expM ((2 : ℝ) • X₁)).trace = 2 * Real.cosh r₁ := by
    rw [hf1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, h₁.1]
    simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]; ring
  have htr2 : (expM ((2 : ℝ) • X₂)).trace = 2 * Real.cosh r₂ := by
    rw [hf2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, h₂.1]
    simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]; ring
  have hcosh_eq : Real.cosh r₁ = Real.cosh r₂ := by linarith [congrArg Matrix.trace hsq_eq]
  have hr_eq : r₁ = r₂ := by
    have hnn1 : 0 ≤ r₁ := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ r₂ := Real.sqrt_nonneg _
    have h1 : Real.exp r₁ + Real.exp (-r₁) = Real.exp r₂ + Real.exp (-r₂) := by
      rw [Real.cosh_eq, Real.cosh_eq] at hcosh_eq; linarith
    have h2 : (Real.exp r₁ - Real.exp r₂) * (1 - Real.exp (-r₁ - r₂)) = 0 := by
      rw [show Real.exp (-r₁ - r₂) = Real.exp (-r₁) * Real.exp (-r₂) by rw [sub_eq_add_neg, Real.exp_add]]
      have ha : Real.exp r₁ * Real.exp (-r₁) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hb : Real.exp r₂ * Real.exp (-r₂) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination h1 - Real.exp (-r₂) * ha + Real.exp (-r₁) * hb
    rcases mul_eq_zero.mp h2 with he | hm
    · exact Real.exp_injective (sub_eq_zero.mp he)
    · have : -r₁ - r₂ = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
      linarith
  by_cases hr0 : r₁ = 0
  · have hr20 : r₂ = 0 := hr_eq ▸ hr0
    rw [hr0, if_pos rfl, Real.cosh_zero] at hf1
    rw [hr20, if_pos rfl, Real.cosh_zero] at hf2
    have h2eq : (2 : ℝ) • X₁ = (2 : ℝ) • X₂ := by
      have := hf1.symm.trans (hsq_eq.symm.trans hf2)
      simpa using this
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2eq
  · have hr2n : r₂ ≠ 0 := hr_eq ▸ hr0
    rw [if_neg hr0] at hf1; rw [if_neg hr2n, ← hr_eq] at hf2
    have hsh_pos : Real.sinh r₁ / r₁ ≠ 0 := by
      have hrp : 0 < r₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      exact div_ne_zero (ne_of_gt (Real.sinh_pos_iff.mpr hrp)) hr0
    have hsm : (Real.sinh r₁ / r₁) • ((2 : ℝ) • X₁) = (Real.sinh r₁ / r₁) • ((2 : ℝ) • X₂) :=
      add_left_cancel (hf1.symm.trans (hsq_eq.symm.trans hf2))
    have h2eq : (2 : ℝ) • X₁ = (2 : ℝ) • X₂ := smul_right_injective _ hsh_pos hsm
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2eq

private lemma sym0_surj (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : isSL 2 g) :
    ∃ (X h : Matrix (Fin 2) (Fin 2) ℝ), X ∈ sym0 ∧ so2Sub h ∧ g = expM X * h := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := g * g.transpose
  have hS_sym : S.transpose = S := by simp [S, Matrix.transpose_mul]
  have hS_det : S.det = 1 := by simp [S, Matrix.det_mul, Matrix.det_transpose, show g.det = 1 from hg]
  have hS00 : 0 < S 0 0 := by
    have : S 0 0 = g 0 0 ^ 2 + g 0 1 ^ 2 := by simp [S, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [this]; by_contra hle; push Not at hle
    have h0 : g 0 0 = 0 ∧ g 0 1 = 0 := ⟨by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)], by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]⟩
    have hd := hg; unfold isSL at hd; rw [Matrix.det_fin_two, h0.1, h0.2] at hd; norm_num at hd
  have hS11 : 0 < S 1 1 := by
    have : S 1 1 = g 1 0 ^ 2 + g 1 1 ^ 2 := by simp [S, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [this]; by_contra hle; push Not at hle
    have h0 : g 1 0 = 0 ∧ g 1 1 = 0 := ⟨by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)], by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]⟩
    have hd := hg; unfold isSL at hd; rw [Matrix.det_fin_two, h0.1, h0.2] at hd; norm_num at hd
  have hS10 : S 1 0 = S 0 1 := by have := congrFun (congrFun hS_sym 0) 1; simpa [Matrix.transpose_apply] using this
  have hprod_S : S 0 0 * S 1 1 = 1 + S 0 1 ^ 2 := by
    have := hS_det; rw [Matrix.det_fin_two, hS10] at this; nlinarith
  let u : ℝ := (S 0 0 + S 1 1) / 2
  have hu : 1 ≤ u := by dsimp [u]; nlinarith [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]
  have hbuild : ∃ X : Matrix (Fin 2) (Fin 2) ℝ, X ∈ sym0 ∧ expM ((2 : ℝ) • X) = S := by
    by_cases hu1 : u = 1
    · refine ⟨0, zero_mem _, ?_⟩
      rw [smul_zero]; unfold expM; rw [NormedSpace.exp_zero]
      have hs01 : S 0 1 = 0 := by dsimp [u] at hu1; nlinarith [sq_nonneg (S 0 0 - S 1 1)]
      have hs00 : S 0 0 = 1 := by dsimp [u] at hu1; nlinarith [sq_nonneg (S 0 0 - 1)]
      have hs11 : S 1 1 = 1 := by dsimp [u] at hu1; linarith
      ext i j; fin_cases i <;> fin_cases j <;> simp [hs00, hs11, hs01, hS10]
    · have hugt : 1 < u := lt_of_le_of_ne hu (Ne.symm hu1)
      let t : ℝ := Real.arcosh u
      have ht_pos : 0 < t := by
        have h1 : Real.cosh t = u := Real.cosh_arcosh hu
        by_contra hle; push Not at hle
        have h0 : t = 0 := le_antisymm hle (Real.arcosh_nonneg hu)
        rw [h0, Real.cosh_zero] at h1; linarith
      have hcosh : Real.cosh t = u := Real.cosh_arcosh hu
      have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
      have hsinh_sq : Real.sinh t ^ 2 = u ^ 2 - 1 := by nlinarith [Real.cosh_sq_sub_sinh_sq t, hcosh]
      let X : Matrix (Fin 2) (Fin 2) ℝ := (t / (2 * Real.sinh t)) • (S - u • 1)
      have hX : X ∈ sym0 := by
        refine ⟨?_, ?_⟩
        · dsimp [X]; rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
          simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, u]
        · dsimp [X]; rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hS_sym]
      have h2X : (2 : ℝ) • X = (t / Real.sinh t) • (S - u • 1) := by
        dsimp [X]; rw [smul_smul]; congr 1; field_simp
      have hrad : ((2 : ℝ) • X) 0 0 ^ 2 + ((2 : ℝ) • X) 0 1 ^ 2 = t ^ 2 := by
        rw [h2X]
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, sub_zero]
        have hnum : (S 0 0 - u) ^ 2 + S 0 1 ^ 2 = u ^ 2 - 1 := by dsimp [u]; nlinarith [hprod_S]
        have : (t / Real.sinh t * (S 0 0 - u)) ^ 2 + (t / Real.sinh t * S 0 1) ^ 2 =
            (t / Real.sinh t) ^ 2 * ((S 0 0 - u) ^ 2 + S 0 1 ^ 2) := by ring
        rw [this, hnum, ← hsinh_sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hsinh_pos))]
      refine ⟨X, hX, ?_⟩
      have hf := sym0_exp_formula ((2 : ℝ) • X) (Submodule.smul_mem _ 2 hX)
      dsimp only at hf; rw [hf, hrad, Real.sqrt_sq (le_of_lt ht_pos), if_neg (ne_of_gt ht_pos), hcosh, h2X, smul_smul]
      have hcancel : Real.sinh t / t * (t / Real.sinh t) = 1 := by field_simp
      rw [hcancel, one_smul]; abel
  obtain ⟨X, hX, hexp2⟩ := hbuild
  let P := expM X
  let h := P⁻¹ * g
  have hP_sl : isSL 2 P := sym0_exp_isSL X hX
  have hP_sym : P.transpose = P := exp_sym0_symm X hX
  have hP_unit : IsUnit P.det := by rw [hP_sl]; exact isUnit_one
  have hh_so : so2Sub h := by
    constructor
    · dsimp [h]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hP_sym]
      calc g.transpose * P⁻¹ * (P⁻¹ * g)
          = (g.transpose * P⁻¹) * (P⁻¹ * g) := rfl
        _ = 1 := by
            have hinvS : P⁻¹ * P⁻¹ = S⁻¹ := by
              have hPP : P * P = S := by rw [← hexp2]; exact exp_sym0_mul_self X hX
              have hmul : (P⁻¹ * P⁻¹) * S = 1 := by
                rw [← hPP, ← Matrix.mul_assoc, Matrix.mul_assoc P⁻¹ P⁻¹ P,
                  Matrix.nonsing_inv_mul P hP_unit, Matrix.mul_one, Matrix.nonsing_inv_mul P hP_unit]
              exact Matrix.inv_eq_left_inv hmul |>.symm
            have hS_unit : IsUnit S.det := by rw [hS_det]; exact isUnit_one
            have : (g.transpose * P⁻¹) * (P⁻¹ * g) = g.transpose * (P⁻¹ * P⁻¹) * g := by simp [Matrix.mul_assoc]
            rw [this, hinvS]
            have hg_unit : IsUnit g.det := by rw [hg]; exact isUnit_one
            have hg_invS : S⁻¹ = (g.transpose)⁻¹ * g⁻¹ := by
              apply Matrix.inv_eq_right_inv
              dsimp [S]
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.transpose, Matrix.mul_nonsing_inv g.transpose (by rw [Matrix.det_transpose]; exact hg_unit),
                Matrix.one_mul, Matrix.mul_nonsing_inv g hg_unit]
            rw [hg_invS, show g.transpose * (g.transpose⁻¹ * g⁻¹) * g = (g.transpose * g.transpose⁻¹) * (g⁻¹ * g) by simp only [Matrix.mul_assoc],
              Matrix.mul_nonsing_inv g.transpose (by rw [Matrix.det_transpose]; exact hg_unit),
              Matrix.nonsing_inv_mul g hg_unit, Matrix.mul_one]
    · dsimp [h]; rw [Matrix.det_mul, Matrix.det_nonsing_inv, hP_sl, hg]; simp
  refine ⟨X, h, hX, hh_so, ?_⟩
  dsimp [h, P]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]

private lemma sl2_exp_not_inj :
    ∃ X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ, X₁ ∈ sl2R ∧ X₂ ∈ sl2R ∧ X₁ ≠ X₂ ∧ expM X₁ = expM X₂ := by
  refine ⟨0, (2 * Real.pi) • J2, zero_mem _, ?_, ?_, ?_⟩
  · change ((2 * Real.pi) • J2).trace = 0
    rw [Matrix.trace_smul, smul_eq_mul, mul_eq_zero]; right
    rw [Matrix.trace, Fin.sum_univ_two]; change J2 0 0 + J2 1 1 = 0; norm_num [J2]
  · intro h; have h10 := congrFun (congrFun h 1) 0
    have h10' : (0 : ℝ) = (2 * Real.pi) * J2 1 0 := by simpa [Matrix.zero_apply] using h10
    have hJ10 : J2 1 0 = 1 := rfl
    rw [hJ10, mul_one] at h10'; linarith [Real.pi_pos]
  · have hsq : ((2 * Real.pi) • J2) * ((2 * Real.pi) • J2) = -((2 * Real.pi) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hJ2 : J2 * J2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [J2]
      rw [hJ2, smul_neg, ← neg_smul]; congr 1; ring
    rw [exp_eq_cos_sin ((2 * Real.pi) • J2) (2 * Real.pi) (by linarith [Real.pi_pos]) hsq,
      Real.cos_two_pi, Real.sin_two_pi]
    unfold expM; simp [NormedSpace.exp_zero]

private lemma sl2_exp_not_surj :
    ∃ g : Matrix (Fin 2) (Fin 2) ℝ, isSL 2 g ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X ∈ sl2R → expM X ≠ g := by
  let g : Matrix (Fin 2) (Fin 2) ℝ := ![![-2, 0], ![0, -(1 / 2)]]
  refine ⟨g, ?_, ?_⟩
  · unfold isSL; rw [Matrix.det_fin_two]; simp [g]
  · intro X hX heq
    have htr_ge : -2 ≤ (expM X).trace := by
      set d := X 0 0 ^ 2 + X 0 1 * X 1 0
      have hsq : X * X = d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := sl2_sq X hX
      rcases lt_trichotomy d 0 with hd | hd | hd
      · set r := Real.sqrt (-d)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hsq' : X * X = -(r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [hsq, Real.sq_sqrt (by linarith), neg_neg]
        rw [exp_eq_cos_sin X r (ne_of_gt hr_pos) hsq', Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hX]
        simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
        linarith [Real.neg_one_le_cos r]
      · have hsq' : X * X = ((0 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hsq, hd]; simp
        rw [exp_eq_cosh_sinh X 0 hsq', Real.cosh_zero, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hX]
        simp
      · set r := Real.sqrt d
        have hsq' : X * X = (r ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hsq, Real.sq_sqrt (le_of_lt hd)]
        rw [exp_eq_cosh_sinh X r hsq', Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hX]
        simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
        linarith [Real.one_le_cosh r]
    rw [heq] at htr_ge
    have htrg : g.trace = -(5 / 2) := by
      rw [Matrix.trace, Fin.sum_univ_two]; change g 0 0 + g 1 1 = -(5 / 2); norm_num [g]
    rw [htrg] at htr_ge; linarith

private lemma so3_decomp : Disjoint so2In3 m3 ∧ so2In3 ⊔ m3 = so3Lie := by
  constructor
  · rw [disjoint_iff]; ext X; constructor
    · intro ⟨h1, h2⟩
      change X = 0
      have hskew := h1.1
      have hdiag : ∀ i : Fin 3, X i i = 0 := fun i => by
        have := congrFun (congrFun hskew i) i; simp at this; linarith
      have hsym : ∀ i j : Fin 3, X j i = -X i j := fun i j => by
        have := congrFun (congrFun hskew i) j; simpa using this
      ext i j; fin_cases i <;> fin_cases j
      · exact hdiag 0
      · exact h2.2
      · exact h1.2.1
      · change X 1 0 = 0; rw [hsym 0 1, h2.2, neg_zero]
      · exact hdiag 1
      · exact h1.2.2
      · change X 2 0 = 0; rw [hsym 0 2, h1.2.1, neg_zero]
      · change X 2 1 = 0; rw [hsym 1 2, h1.2.2, neg_zero]
      · exact hdiag 2
    · intro hX; simp only [Submodule.mem_bot] at hX; rw [hX]; exact ⟨zero_mem _, zero_mem _⟩
  · ext X; constructor
    · intro hX; rw [Submodule.mem_sup] at hX; obtain ⟨A, hA, B, hB, rfl⟩ := hX
      change (A + B).transpose = -(A + B); rw [Matrix.transpose_add, hA.1, hB.1, neg_add]
    · intro hX
      rw [Submodule.mem_sup]
      let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, X 0 1, 0], ![-(X 0 1), 0, 0], ![0, 0, 0]]
      have hA_skew : A.transpose = -A := by
        ext i j; show A j i = -A i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecHead, Matrix.vecTail]
      refine ⟨A, ⟨hA_skew, by simp [A, Matrix.vecHead, Matrix.vecTail], by simp [A, Matrix.vecHead, Matrix.vecTail]⟩,
        X - A, ?_, by abel⟩
      · have h10 : X 1 0 = -X 0 1 := by have := congrFun (congrFun hX 0) 1; simpa using this
        exact ⟨by change (X - A).transpose = -(X - A); rw [Matrix.transpose_sub, hX, hA_skew]; abel,
          by show X 0 1 - A 0 1 = 0; simp [A]⟩

private lemma so2InSO3_ad_m3 (g X : Matrix (Fin 3) (Fin 3) ℝ) (hg : so2InSO3 g) (hX : X ∈ m3) :
    g * X * g.transpose ∈ m3 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.1,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have hg02 := hg.2.2.1; have hg12 := hg.2.2.2.1
    have hX00 : X 0 0 = 0 := by have := congrFun (congrFun hX.1 0) 0; simp at this; linarith
    have hX11 : X 1 1 = 0 := by have := congrFun (congrFun hX.1 1) 1; simp at this; linarith
    have hX22 : X 2 2 = 0 := by have := congrFun (congrFun hX.1 2) 2; simp at this; linarith
    have hX10 : X 1 0 = -X 0 1 := by have := congrFun (congrFun hX.1 0) 1; simpa using this
    simp [Matrix.mul_apply, Fin.sum_univ_three, hg02, hg12, hX00, hX11, hX22, hX.2, hX10]

private lemma m3_exp_isSO (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X ∈ m3) :
    isSO 3 (expM X) := by
  have hX00 : X 0 0 = 0 := by have := congrFun (congrFun hX.1 0) 0; simp at this; linarith
  have hX11 : X 1 1 = 0 := by have := congrFun (congrFun hX.1 1) 1; simp at this; linarith
  have hX22 : X 2 2 = 0 := by have := congrFun (congrFun hX.1 2) 2; simp at this; linarith
  have hX10 : X 1 0 = 0 := by have := congrFun (congrFun hX.1 0) 1; simpa [hX.2] using this
  have hX20 : X 2 0 = -X 0 2 := by have := congrFun (congrFun hX.1 0) 2; simpa using this
  have hX21 : X 2 1 = -X 1 2 := by have := congrFun (congrFun hX.1 1) 2; simpa using this
  have horth : (expM X).transpose * expM X = 1 := by
    unfold expM
    rw [← Matrix.exp_transpose, hX.1, ← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)),
      neg_add_cancel, NormedSpace.exp_zero]
  refine ⟨horth, ?_⟩
  set a := X 0 2; set b := X 1 2
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have ha : a = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    have hb : b = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    have hX0 : X = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      · exact hX00
      · exact hX.2
      · exact ha
      · exact hX10
      · exact hX11
      · exact hb
      · change X 2 0 = 0; rw [hX20, ha, neg_zero]
      · change X 2 1 = 0; rw [hX21, hb, neg_zero]
      · exact hX22
    rw [hX0]; unfold expM; simp [NormedSpace.exp_zero]
  · have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hcub : X * X * X = -(r ^ 2) • X := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, hX00, hX11, hX22, hX.2, hX10, hX20, hX21, hr2];
         try dsimp only [a, b]; try ring; try tauto)
    rw [exp_eq_rodrigues X r hr hcub]
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ite_true, ite_false, Fin.reduceEq, hX00, hX11, hX22, hX.2, hX10, hX20, hX21]
    set s := Real.sin r / r
    set c := (1 - Real.cos r) / r ^ 2
    have hcs : Real.cos r ^ 2 + Real.sin r ^ 2 = 1 := Real.cos_sq_add_sin_sq r
    have hsr : s * r = Real.sin r := div_mul_cancel₀ _ hr
    have hcr : c * r ^ 2 = 1 - Real.cos r := div_mul_cancel₀ _ (pow_ne_zero 2 hr)
    have hgoal : (1 + s * 0 + c * (-a * a)) * ((1 + s * 0 + c * (-b * b)) * (1 + s * 0 + c * (-a * a - b * b)) -
        (s * b + c * 0) * (s * -b + c * 0)) -
        (s * 0 + c * (-a * b)) * ((s * 0 + c * (-b * a)) * (1 + s * 0 + c * (-a * a - b * b)) -
          (s * b + c * 0) * (s * -a + c * 0)) +
        (s * a + c * 0) * ((s * 0 + c * (-b * a)) * (s * -b + c * 0) -
          (1 + s * 0 + c * (-b * b)) * (s * -a + c * 0)) = 1 := by
      have hcr' : c * (a ^ 2 + b ^ 2) = 1 - Real.cos r := by rw [← hr2]; exact hcr
      have hsr' : s ^ 2 * (a ^ 2 + b ^ 2) = Real.sin r ^ 2 := by
        rw [← hr2, ← mul_pow, hsr]
      calc _ = (1 - c * (a ^ 2 + b ^ 2)) ^ 2 + s ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = Real.cos r ^ 2 + Real.sin r ^ 2 := by rw [hcr', hsr']; ring
        _ = 1 := hcs
    convert hgoal using 1; dsimp only [a, b]; ring

private lemma so3_sigma_not_inj :
    ∃ X₁ X₂ : Matrix (Fin 3) (Fin 3) ℝ, X₁ ∈ m3 ∧ X₂ ∈ m3 ∧ X₁ ≠ X₂ ∧
      ∃ h : Matrix (Fin 3) (Fin 3) ℝ, so2InSO3 h ∧ expM X₂ = expM X₁ * h := by
  have hLx_e : ∀ i j : Fin 3, Lx i j = match i, j with | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hLx_skew : Lx.transpose = -Lx := by
    ext i j; show Lx j i = -Lx i j; fin_cases i <;> fin_cases j <;> simp [hLx_e]
  refine ⟨0, (2 * Real.pi) • Lx, zero_mem _, ?_, ?_, 1, ?_, ?_⟩
  · exact ⟨by change ((2 * Real.pi) • Lx).transpose = -((2 * Real.pi) • Lx); rw [Matrix.transpose_smul, hLx_skew, smul_neg],
      by change (2 * Real.pi) * Lx 0 1 = 0; simp [hLx_e]⟩
  · intro h; have h21 := congrFun (congrFun h 2) 1
    have h21' : (0 : ℝ) = (2 * Real.pi) * 1 := by
      simpa [Matrix.zero_apply, hLx_e] using h21
    linarith [Real.pi_pos]
  · refine ⟨⟨by simp, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩
  · have hLx3 : Lx * Lx * Lx = -Lx := by
      have hLx2 : ∀ i j : Fin 3, (Lx * Lx) i j = match i, j with
          | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0 := by
        intro i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [hLx_e]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [hLx2, hLx_e]
    have hcub : ((2 * Real.pi) • Lx) * ((2 * Real.pi) • Lx) * ((2 * Real.pi) • Lx) =
        -((2 * Real.pi) ^ 2) • ((2 * Real.pi) • Lx) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hLx3, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    rw [exp_eq_rodrigues ((2 * Real.pi) • Lx) (2 * Real.pi) (by linarith [Real.pi_pos]) hcub,
      Real.sin_two_pi, Real.cos_two_pi]
    unfold expM; simp [NormedSpace.exp_zero]

end OMAMo309548Proof

theorem OMA.solution : type_of% @OMA.S_mo_309548.main :=
  ⟨OMAMo309548Proof.so2_decomp,
   OMAMo309548Proof.so2_ad_sym0,
   OMAMo309548Proof.sym0_exp_isSL,
   OMAMo309548Proof.sym0_exp_formula,
   OMAMo309548Proof.sym0_inj,
   OMAMo309548Proof.sym0_surj,
   OMAMo309548Proof.sl2_exp_not_inj,
   OMAMo309548Proof.sl2_exp_not_surj,
   OMAMo309548Proof.so3_decomp,
   OMAMo309548Proof.so2InSO3_ad_m3,
   OMAMo309548Proof.m3_exp_isSO,
   OMAMo309548Proof.so3_sigma_not_inj⟩
