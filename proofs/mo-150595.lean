import OMAStatements.S_mo_150595
import Mathlib


open ComplexConjugate in
theorem Y150595_orth (N : ℕ) (hN : 0 < N) (j l : Fin N) :
    (∑ k : Fin N, Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : Complex) * (k.val : Complex) / (N : Complex))) *
      conj (Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (l.val : Complex) * (k.val : Complex) / (N : Complex))))) =
      if j = l then (N : ℂ) else 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) / N) with hw
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm : ∀ k : Fin N, Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : Complex) * (k.val : Complex) / (N : Complex))) *
      conj (Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (l.val : Complex) * (k.val : Complex) / (N : Complex)))) = w ^ (k.val) := by
    intro k
    rw [← Complex.exp_conj, ← Complex.exp_add, hw, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) N]
  split_ifs with hjl
  · subst hjl
    have : w = 1 := by rw [hw]; simp
    simp [this]
  · have hwN : w ^ N = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) / N) =
          (((l.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hw1 : w ≠ 1 := by
      intro h1
      rw [hw, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : ((l.val : ℂ) - (j.val : ℂ)) = n * N := by
        have h3 : 2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) =
            2 * Real.pi * Complex.I * (n * N) := by
          rw [div_eq_iff hNc] at hn
          rw [hn]; ring
        exact mul_left_cancel₀ (by simp [hπ, Complex.I_ne_zero]) h3
      have h4 : ((l.val : ℤ) - (j.val : ℤ)) = n * N := by exact_mod_cast h2
      have hl := l.isLt
      have hj := j.isLt
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with h | h | h
        · have : n * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
          omega
        · exact h
        · have : n * (N : ℤ) ≥ (N : ℤ) := by nlinarith
          omega
      subst hn0
      apply hjl
      ext
      omega
    have hgeom := geom_sum_mul w N
    rw [hwN, sub_self] at hgeom
    rcases mul_eq_zero.1 hgeom with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hw1

open ComplexConjugate in
theorem Y150595_inner (N : ℕ) (hN : 0 < N) (A B : Finset (Fin N)) :
    (∑ k : Fin N, OMA.S_mo_150595.fourier N A k * conj (OMA.S_mo_150595.fourier N B k)) =
      ((A ∩ B).card : ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsq : (Complex.ofReal (Real.sqrt (N : ℝ))) * Complex.ofReal (Real.sqrt (N : ℝ)) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  calc (∑ k : Fin N, OMA.S_mo_150595.fourier N A k * conj (OMA.S_mo_150595.fourier N B k))
      = ∑ k : Fin N, (∑ j ∈ A, ∑ l ∈ B, Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : Complex) * (k.val : Complex) / (N : Complex))) *
      conj (Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (l.val : Complex) * (k.val : Complex) / (N : Complex))))) / N := by
        apply Finset.sum_congr rfl
        intro k _
        unfold OMA.S_mo_150595.fourier
        rw [map_div₀, map_sum, Complex.conj_ofReal, div_mul_div_comm, Finset.sum_mul_sum, hsq]
    _ = (∑ j ∈ A, ∑ l ∈ B, ∑ k : Fin N, Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (j.val : Complex) * (k.val : Complex) / (N : Complex))) *
      conj (Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
      (l.val : Complex) * (k.val : Complex) / (N : Complex))))) / N := by
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
    _ = (∑ j ∈ A, ∑ l ∈ B, if j = l then (N : ℂ) else 0) / N := by
        simp only [Y150595_orth N hN]
    _ = ((A ∩ B).card : ℂ) := by
        simp only [Finset.sum_ite_eq]
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        field_simp

theorem Y150595_ineq (N a b : ℝ) (hN : 0 < N) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    a * b / N + Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) ≤ Real.sqrt (a * b) ∧
    (0 < a → a < b → a * b / N + Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) <
      Real.sqrt (a * b)) := by
  set s := Real.sqrt (a * b) with hs
  have hab0 : 0 ≤ a * b := by nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = a * b := Real.sq_sqrt hab0
  have hsN : s ≤ N := by nlinarith
  have h2s : 2 * s ≤ a + b := by nlinarith [sq_nonneg (a - b)]
  have hQ : (a - a ^ 2 / N) * (b - b ^ 2 / N) = ((N * a - a ^ 2) * (N * b - b ^ 2)) / N ^ 2 := by
    field_simp
  have hR : s - a * b / N = (N * s - a * b) / N := by field_simp
  have hR0 : 0 ≤ N * s - a * b := by nlinarith
  have key : (N * a - a ^ 2) * (N * b - b ^ 2) + N * (a * b) * (a + b - 2 * s) =
      (N * s - a * b) ^ 2 := by nlinarith
  constructor
  · have : Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) ≤ s - a * b / N := by
      rw [Real.sqrt_le_iff, hQ, hR, div_pow]
      refine ⟨div_nonneg hR0 hN.le, ?_⟩
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (mul_nonneg hN.le hab0) (sub_nonneg.2 h2s)]
    linarith
  · intro ha0 hab'
    have h2s' : 2 * s < a + b := by nlinarith [mul_pos (sub_pos.2 hab') (sub_pos.2 hab')]
    have hpos : 0 < N * (a * b) * (a + b - 2 * s) := by
      apply mul_pos (mul_pos hN (by nlinarith)); linarith
    have hQ0 : 0 ≤ (N * a - a ^ 2) * (N * b - b ^ 2) := by
      apply mul_nonneg <;> nlinarith
    have hR1 : 0 < N * s - a * b := by nlinarith
    have : Real.sqrt ((a - a ^ 2 / N) * (b - b ^ 2 / N)) < s - a * b / N := by
      rw [hR, Real.sqrt_lt' (div_pos hR1 hN), hQ, div_pow]
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    linarith

open ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_150595.main := by
  intro N A B hN hAB
  have hsub : A ⊆ B := fun j hj => hAB j hj
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcardA : (A.card : ℝ) ≤ N := by
    have := Finset.card_le_univ A; simp at this; exact_mod_cast this
  have hcardB : (B.card : ℝ) ≤ N := by
    have := Finset.card_le_univ B; simp at this; exact_mod_cast this
  have hAB' : (A.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  have hpars : ∀ C : Finset (Fin N),
      ∑ k : Fin N, ‖OMA.S_mo_150595.fourier N C k‖ ^ 2 = (C.card : ℝ) := by
    intro C
    have h := Y150595_inner N hN C C
    rw [Finset.inter_self] at h
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  have hcorr : OMA.S_mo_150595.corr N A B =
      ∑ k : Fin N, ‖OMA.S_mo_150595.fourier N A k‖ * ‖OMA.S_mo_150595.fourier N B k‖ := by
    unfold OMA.S_mo_150595.corr
    simp only [norm_mul]
  set k0 : Fin N := ⟨0, hN⟩
  have hF0 : ∀ C : Finset (Fin N), ‖OMA.S_mo_150595.fourier N C k0‖ =
      (C.card : ℝ) / Real.sqrt N := by
    intro C
    unfold OMA.S_mo_150595.fourier
    simp [k0, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsplit : ∀ f : Fin N → ℝ, ∑ k : Fin N, f k = f k0 + ∑ k ∈ Finset.univ.erase k0, f k :=
    fun f => (Finset.add_sum_erase _ f (Finset.mem_univ k0)).symm
  have hrest : ∀ C : Finset (Fin N), ∑ k ∈ Finset.univ.erase k0,
      ‖OMA.S_mo_150595.fourier N C k‖ ^ 2 = (C.card : ℝ) - (C.card : ℝ) ^ 2 / N := by
    intro C
    have h1 := hpars C
    rw [hsplit, hF0, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    linarith
  have hineq := Y150595_ineq N A.card B.card hNr (Nat.cast_nonneg _) hAB' hcardB
  refine ⟨?_, ?_, hineq.1, ?_⟩
  · rw [hcorr]
    have h := Y150595_inner N hN A B
    rw [Finset.inter_eq_left.2 hsub] at h
    have h2 : ‖((A.card : ℂ))‖ ≤ ∑ k : Fin N,
        ‖OMA.S_mo_150595.fourier N A k * conj (OMA.S_mo_150595.fourier N B k)‖ := by
      rw [← h]; exact norm_sum_le _ _
    simp only [norm_mul, Complex.norm_conj, Complex.norm_natCast] at h2
    exact h2
  · rw [hcorr, hsplit, hF0, hF0]
    unfold OMA.S_mo_150595.upper
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k0)
      (fun k => ‖OMA.S_mo_150595.fourier N A k‖) (fun k => ‖OMA.S_mo_150595.fourier N B k‖)
    rw [hrest, hrest] at hcs
    have h3 := Real.abs_le_sqrt hcs
    have h4 : (A.card : ℝ) / Real.sqrt N * ((B.card : ℝ) / Real.sqrt N) =
        (A.card : ℝ) * B.card / N := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [h4]
    linarith [le_abs_self (∑ k ∈ Finset.univ.erase k0,
      ‖OMA.S_mo_150595.fourier N A k‖ * ‖OMA.S_mo_150595.fourier N B k‖)]
  · intro h1 h2
    exact hineq.2 (by exact_mod_cast h1) (by exact_mod_cast h2)
