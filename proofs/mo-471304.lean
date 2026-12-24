import OMAStatements.S_mo_471304
import Mathlib

namespace OMA.S_mo_471304

open scoped Matrix

theorem W16_key {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℂ) :
    (r : ℂ) * (A * Aᴴ).trace - A.trace * Aᴴ.trace =
      (r : ℂ) * ((A - (A.trace / r) • (1 : Matrix (Fin r) (Fin r) ℂ)) *
        (A - (A.trace / r) • (1 : Matrix (Fin r) (Fin r) ℂ))ᴴ).trace := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_smul, smul_eq_mul, Matrix.trace_conjTranspose, Complex.star_def, map_div₀, map_natCast]
  field_simp
  ring

theorem W16_normtr {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    (B * Bᴴ).trace = ((∑ i, ∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]
  push_cast
  rfl

end OMA.S_mo_471304

open OMA.S_mo_471304

theorem OMA.solution : type_of% @OMA.S_mo_471304.main := by
  intro r n hr R hH lam hsum
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set A₀ : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ :=
    fun α β => R α β - ((R α β).trace / r) • (1 : Matrix (Fin r) (Fin r) ℂ) with hA₀
  set Q : Fin n → Fin n → ℝ := fun α β => ∑ i, ∑ j, Complex.normSq (A₀ α β i j) with hQ
  have hQnn : ∀ α β, 0 ≤ Q α β := fun α β =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
  have hL : lubkeIntegrand R = -((r : ℂ) * ((∑ α, ∑ β, Q α β : ℝ) : ℂ)) := by
    unfold lubkeIntegrand
    have e1 : ∑ α : Fin n, ∑ β : Fin n, (R α α * R β β).trace = ((lam : ℂ) * lam) * r := by
      have : ∑ α : Fin n, ∑ β : Fin n, (R α α * R β β).trace =
          ((∑ α, R α α) * (∑ β, R β β)).trace := by
        rw [Finset.sum_mul_sum, Matrix.trace_sum]; simp only [Matrix.trace_sum]
      rw [this, hsum]
      simp [Matrix.trace_smul, Matrix.trace_one, smul_smul]
    have e2 : ∑ α : Fin n, ∑ β : Fin n, (R α α).trace * (R β β).trace =
        ((lam : ℂ) * r) * ((lam : ℂ) * r) := by
      rw [← Finset.sum_mul_sum, ← Matrix.trace_sum, hsum]
      simp [Matrix.trace_smul, Matrix.trace_one]
    have e3 : ∀ α β, (r : ℂ) * (R α β * R β α).trace - (R α β).trace * (R β α).trace =
        (r : ℂ) * ((Q α β : ℝ) : ℂ) := by
      intro α β
      rw [hH α β, W16_key hr, W16_normtr]
    have e4 : (r : ℂ) * ∑ α, ∑ β, (R α β * R β α).trace -
        ∑ α, ∑ β, (R α β).trace * (R β α).trace =
        (r : ℂ) * ((∑ α, ∑ β, Q α β : ℝ) : ℂ) := by
      have h5 : ∀ α, (r : ℂ) * ∑ β, (R α β * R β α).trace -
          ∑ β, (R α β).trace * (R β α).trace = ∑ β, (r : ℂ) * ((Q α β : ℝ) : ℂ) := by
        intro α
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun β _ => e3 α β)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun α _ => h5 α)]
      push_cast
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
    rw [e1, e2, e4]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hL]; simp
  · rw [hL]
    simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h6 : (0 : ℝ) ≤ ∑ α, ∑ β, Q α β :=
      Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hQnn α β
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h6
    linarith
  · constructor
    · intro h0
      rw [hL, neg_eq_zero, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact absurd h0 hr'
      have h0' : (∑ α, ∑ β, Q α β : ℝ) = 0 := by exact_mod_cast h0
      intro α β
      have hαβ : Q α β = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun α _ => Finset.sum_nonneg (fun β _ => hQnn α β))).mp h0' α (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => hQnn α β)).mp this β
          (Finset.mem_univ _)
      have hz : A₀ α β = 0 := by
        ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
          (fun j _ => Complex.normSq_nonneg _))).mp hαβ i (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Complex.normSq_nonneg _)).mp h1 j (Finset.mem_univ _)
        rw [Matrix.zero_apply]
        exact Complex.normSq_eq_zero.mp h2
      exact sub_eq_zero.mp hz
    · intro hall
      rw [hL]
      have hq : ∀ α β, Q α β = 0 := by
        intro α β
        have : A₀ α β = 0 := sub_eq_zero.mpr (hall α β)
        simp only [hQ, this, Matrix.zero_apply, map_zero, Finset.sum_const_zero]
      simp [hq]
  · constructor
    · intro hall α β X
      rw [hall α β]
      simp
    · intro hcomm α β
      have hsc : R α β ∈ Set.range (Matrix.scalar (Fin r)) := by
        apply Matrix.mem_range_scalar_of_commute_single
        intro i j _
        have := hcomm α β (Matrix.single i j 1)
        exact (sub_eq_zero.mp this).symm
      obtain ⟨c, hc⟩ := hsc
      have htr : (R α β).trace = c * r := by
        rw [← hc]; simp [Matrix.trace_diagonal, mul_comm]
      rw [htr, mul_div_cancel_right₀ c hr', ← hc]
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
