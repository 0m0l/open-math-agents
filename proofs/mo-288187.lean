import OMAStatements.S_mo_288187
import Mathlib

open OMA.S_mo_288187 in
theorem OMA.aux_sub (K : Type*) [Field K] : X' K ⊆ X K := by
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  show v 1 ^ 2 = v 2 ^ 3
  rw [h1, h2]; ring

theorem OMA.aux_coeff (K : Type*) [Field K] (P : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X ^ 3, Polynomial.X ^ 2] P).coeff 1
      = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    rw [map_mul, MvPolynomial.aeval_X]
    fin_cases i
    · simp
    · simp [Polynomial.coeff_mul_X_pow']
    · simp [Polynomial.coeff_mul_X_pow']

theorem OMA.aux_eval (K : Type*) [Field K] (P : MvPolynomial (Fin 3) K) (s : K) :
    (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X ^ 3, Polynomial.X ^ 2] P).eval s
      = MvPolynomial.eval ![0, s ^ 3, s ^ 2] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    fin_cases i <;> simp

open OMA.S_mo_288187 in
theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  refine ⟨OMA.aux_sub K, ?_, ?_, ?_, ?_⟩
  · intro t v hv
    have hv' : v 1 ^ 2 = v 2 ^ 3 := hv
    show (act t v) 1 ^ 2 = (act t v) 2 ^ 3
    simpa [act] using hv'
  · intro v w
    constructor
    · rintro ⟨t, rfl⟩
      simp [act]
    · rintro ⟨h1, h2⟩
      refine ⟨w 0 - v 0, ?_⟩
      funext i
      fin_cases i <;> simp [act, h1, h2]
  · intro v hv
    have hv' : v 1 ^ 2 = v 2 ^ 3 := hv
    obtain ⟨s, hs3, hs2⟩ : ∃ s : K, v 1 = s ^ 3 ∧ v 2 = s ^ 2 := by
      by_cases h2 : v 2 = 0
      · have h1 : v 1 = 0 := by
          have : v 1 ^ 2 = 0 := by rw [hv', h2]; simp
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        exact ⟨0, by simp [h1], by simp [h2]⟩
      · have h1 : v 1 ^ 2 ≠ 0 := by rw [hv']; exact pow_ne_zero 3 h2
        refine ⟨v 1 / v 2, ?_, ?_⟩
        · rw [div_pow, ← hv', eq_div_iff h1]; ring
        · rw [div_pow, hv', eq_div_iff (pow_ne_zero 2 h2)]; ring
    refine ⟨![s, v 1, v 2], ⟨⟨?_, ?_⟩, s - v 0, ?_⟩, ?_⟩
    · simpa using hs3
    · simpa using hs2
    · simp [act]
    · rintro w ⟨⟨hw1, hw2⟩, t, rfl⟩
      simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hw1 hw2
      have hw1' : v 1 = (v 0 + t) ^ 3 := by simpa [act] using hw1
      have hw2' : v 2 = (v 0 + t) ^ 2 := by simpa [act] using hw2
      have key : v 0 + t = s := by
        by_cases h2 : v 2 = 0
        · have ha : v 0 + t = 0 := by
            have : (v 0 + t) ^ 2 = 0 := by rw [← hw2', h2]
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          have hb : s = 0 := by
            have : s ^ 2 = 0 := by rw [← hs2, h2]
            exact pow_eq_zero_iff (two_ne_zero) |>.mp this
          rw [ha, hb]
        · apply mul_right_cancel₀ h2
          calc (v 0 + t) * v 2 = (v 0 + t) ^ 3 := by rw [hw2']; ring
            _ = s ^ 3 := by rw [← hw1', hs3]
            _ = s * v 2 := by rw [hs2]; ring
      simp [act, key]
  · rintro ⟨P, hinv, hres⟩
    have hQ : ∀ s : K,
        (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X ^ 3, Polynomial.X ^ 2] P).eval s
          = (Polynomial.X : Polynomial K).eval s := by
      intro s
      have hmem : (![s, s ^ 3, s ^ 2] : Fin 3 → K) ∈ X' K := by
        show (![s, s ^ 3, s ^ 2] : Fin 3 → K) 1 = (![s, s ^ 3, s ^ 2] : Fin 3 → K) 0 ^ 3 ∧
          (![s, s ^ 3, s ^ 2] : Fin 3 → K) 2 = (![s, s ^ 3, s ^ 2] : Fin 3 → K) 0 ^ 2
        simp
      have h1 := hres _ hmem
      have h2 := hinv (-s) _ (OMA.aux_sub K hmem)
      have h3 : act (-s) ![s, s ^ 3, s ^ 2] = ![0, s ^ 3, s ^ 2] := by simp [act]
      rw [h3] at h2
      rw [OMA.aux_eval, h2, h1]
      simp
    have hX := Polynomial.funext hQ
    have hc := OMA.aux_coeff K P
    rw [hX] at hc
    simp at hc
