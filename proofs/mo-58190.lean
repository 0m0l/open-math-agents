import OMAStatements.S_mo_58190
import Mathlib

open MvPolynomial OMA.S_mo_58190

namespace OMA.P58190

noncomputable abbrev A := Algebra.adjoin ℂ ({X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3} :
  Set (MvPolynomial (Fin 2) ℂ))

lemma mono_eq (s : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial s c = C c * (X 0 ^ s 0 * X 1 ^ s 1 : MvPolynomial (Fin 2) ℂ) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

lemma sigma_mono (ω : ℂ) (s : Fin 2 →₀ ℕ) (c : ℂ) :
    sigma ω (monomial s c) = monomial s (ω ^ (s 0 + s 1) * c) := by
  rw [mono_eq, mono_eq, sigma, map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X,
    algebraMap_eq, map_mul, map_pow, pow_add, mul_pow, mul_pow]
  ring

lemma coeff_sigma (ω : ℂ) (f : MvPolynomial (Fin 2) ℂ) (s : Fin 2 →₀ ℕ) :
    coeff s (sigma ω f) = ω ^ (s 0 + s 1) * coeff s f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  simp only [sigma_mono, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

lemma mem_A (a b : ℕ) (h : 3 ∣ a + b) : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ) ∈ A := by
  have g1 : (X 0 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ A := Algebra.subset_adjoin (by simp)
  have g2 : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ A := Algebra.subset_adjoin (by simp)
  have g3 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∈ A := Algebra.subset_adjoin (by simp)
  have g4 : (X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ A := Algebra.subset_adjoin (by simp)
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ a = 3 * q + r := ⟨a / 3, a % 3, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod a 3).symm⟩
  obtain ⟨q', r', hr', rfl⟩ : ∃ q r, r < 3 ∧ b = 3 * q + r := ⟨b / 3, b % 3, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod b 3).symm⟩
  have e : (X 0 ^ (3 * q + r) * X 1 ^ (3 * q' + r') : MvPolynomial (Fin 2) ℂ) =
      (X 0 ^ 3) ^ q * (X 1 ^ 3) ^ q' * (X 0 ^ r * X 1 ^ r') := by
    rw [pow_add, pow_add, pow_mul, pow_mul]; ring
  rw [e]
  refine A.mul_mem (A.mul_mem (A.pow_mem g1 _) (A.pow_mem g4 _)) ?_
  have : (r = 0 ∧ r' = 0) ∨ (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using A.one_mem
  · simpa using g3
  · simpa using g2

end OMA.P58190

open OMA.P58190

theorem OMA.solution : type_of% @OMA.S_mo_58190.main := by
  intro ω hω
  ext f
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hf
    rw [f.as_sum]
    refine A.sum_mem fun s hs => ?_
    have h3 : 3 ∣ s 0 + s 1 := by
      have hc := coeff_sigma ω f s
      rw [hf] at hc
      have hne : coeff s f ≠ 0 := mem_support_iff.mp hs
      have : ω ^ (s 0 + s 1) = 1 := by
        have : (ω ^ (s 0 + s 1) - 1) * coeff s f = 0 := by linear_combination -hc
        rcases mul_eq_zero.mp this with h | h
        · linear_combination h
        · exact absurd h hne
      exact (hω.pow_eq_one_iff_dvd _).mp this
    rw [mono_eq, ← smul_eq_C_mul]
    exact A.smul_mem (mem_A _ _ h3) _
  · intro hf
    have hle : A ≤ AlgHom.equalizer (sigma ω) (AlgHom.id ℂ _) := by
      rw [Algebra.adjoin_le_iff]
      have h3 : ω ^ 3 = 1 := hω.pow_eq_one
      have hC : (C ω : MvPolynomial (Fin 2) ℂ) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      simp only [SetLike.mem_coe, AlgHom.mem_equalizer, AlgHom.id_apply]
      rcases hg with rfl | rfl | rfl | rfl <;> simp only [sigma, map_mul, map_pow, aeval_X]
      · linear_combination (X 0 ^ 3 : MvPolynomial (Fin 2) ℂ) * hC
      · linear_combination (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ) * hC
      · linear_combination (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) * hC
      · linear_combination (X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) * hC
    exact hle hf
