import OMAStatements.S_oeis_a369833

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a369833
open PowerSeries

private def pSmall : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 7

private def toeplitzSmall {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    pSmall (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩ : ℕ)

private def aSmall (n : ℕ) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => (toeplitzSmall σ).permanent).card

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide : Nat.Prime 7)

private lemma toeplitz_eq_small {n : ℕ} (hn : n ≤ 4) (σ : Equiv.Perm (Fin n)) :
    toeplitz σ = toeplitzSmall σ := by
  ext i j
  simp only [toeplitz, toeplitzSmall, Matrix.of_apply]
  set k : ℕ := (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩ : ℕ)
  have hk : k < 4 := lt_of_lt_of_le (σ _).isLt hn
  interval_cases k
  · simp [pSmall]
  · simp [pSmall]
  · simp [pSmall]
  · rw [nth_prime_three]; rfl

private lemma a_eq_small {n : ℕ} (hn : n ≤ 4) : a n = aSmall n := by
  unfold a aSmall
  congr 1
  ext v
  simp [toeplitz_eq_small hn]

set_option maxHeartbeats 2000000 in
private lemma aSmall_vals :
    aSmall 0 = 1 ∧ aSmall 1 = 1 ∧ aSmall 2 = 1 ∧ aSmall 3 = 6 ∧ aSmall 4 = 24 := by
  decide

private lemma main_from_hyps
    (h₁ : ∀ n : ℕ, 5 ≤ n → ∀ σ τ : Equiv.Perm (Fin n),
      (∃ h : 0 < n, σ ⟨0, h⟩ ≠ τ ⟨0, h⟩) →
      (toeplitz σ).permanent ≠ (toeplitz τ).permanent)
    (h₂ : ∀ n : ℕ, 5 ≤ n → ∀ σ τ : Equiv.Perm (Fin n),
      σ ≠ τ → (∀ h : 0 < n, σ ⟨0, h⟩ = τ ⟨0, h⟩) →
      (toeplitz σ).permanent ≠ (toeplitz τ).permanent) :
    type_of% @OMA.S_oeis_a369833.main := by
  have ha_ge5 : ∀ n : ℕ, 5 ≤ n → a n = n.factorial := by
    intro n hn5
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) => (toeplitz σ).permanent) := by
      intro σ τ hperm
      by_contra hne
      have h0 : 0 < n := by omega
      by_cases hdiag : σ ⟨0, h0⟩ = τ ⟨0, h0⟩
      · exact h₂ n hn5 σ τ hne (fun _ => hdiag) hperm
      · exact h₁ n hn5 σ τ ⟨h0, hdiag⟩ hperm
    unfold a
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hrat : ∀ n : ℕ, (a n : ℚ) / (n.factorial : ℚ) = if n = 2 then 1 / 2 else 1 := by
    intro n
    by_cases hn4 : n ≤ 4
    · obtain ⟨s0, s1, s2, s3, s4⟩ := aSmall_vals
      interval_cases n
      · rw [a_eq_small (by omega), s0]; norm_num
      · rw [a_eq_small (by omega), s1]; norm_num
      · rw [a_eq_small (by omega), s2]; norm_num
      · rw [a_eq_small (by omega), s3]; norm_num
      · rw [a_eq_small (by omega), s4]; norm_num
    · rw [ha_ge5 n (by omega), if_neg (by omega)]
      have hf0 : (n.factorial : ℚ) ≠ 0 := by positivity
      exact div_self hf0
  have hmk :
      (PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)) =
        PowerSeries.mk fun n => if n = 2 then (1 / 2 : ℚ) else 1 := by
    ext n
    simp [hrat n]
  rw [hmk]
  set G : PowerSeries ℚ := PowerSeries.mk fun n => if n = 2 then (1 / 2 : ℚ) else 1 with hG
  have hlhs : 2 * G * (1 - X) = (2 : ℤ) • G + (-2 : ℤ) • (G * X ^ 1) := by
    simp only [zsmul_eq_mul]
    ring
  have hrhs : (2 - (1 - X) * X ^ 2 : PowerSeries ℚ) =
      (2 : ℤ) • X ^ 0 + (-1 : ℤ) • X ^ 2 + (1 : ℤ) • X ^ 3 := by
    simp only [zsmul_eq_mul]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hG, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn4 : 4 ≤ n
  · simp only [show 1 ≤ n by omega, show n ≠ 2 by omega, show n - 1 ≠ 2 by omega,
      show n ≠ 0 by omega, show n ≠ 3 by omega, ite_true, ite_false]
    norm_num
  · interval_cases n <;> norm_num

namespace OMA.R_oeis_a369833_R1

/-- For n ≥ 5, symmetric prime-Toeplitz matrices with distinct diagonal primes have distinct permanents. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ σ τ : Equiv.Perm (Fin n),
    (∃ h : 0 < n, σ ⟨0, h⟩ ≠ τ ⟨0, h⟩) →
    (OMA.S_oeis_a369833.toeplitz σ).permanent ≠ (OMA.S_oeis_a369833.toeplitz τ).permanent

/-- For n ≥ 5, distinct permutations sharing the same diagonal prime still yield symmetric prime-Toeplitz matrices with distinct permanents. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ σ τ : Equiv.Perm (Fin n),
    σ ≠ τ → (∀ h : 0 < n, σ ⟨0, h⟩ = τ ⟨0, h⟩) →
    (OMA.S_oeis_a369833.toeplitz σ).permanent ≠ (OMA.S_oeis_a369833.toeplitz τ).permanent

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369833.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hegf : 2 * (PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)) * (1 - X) =
      2 - (1 - X) * X ^ 2) : H1 ∧ H2 := by
  set F : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ) with hF
  have hlhs : 2 * F * (1 - X) = (2 : ℤ) • F + (-2 : ℤ) • (F * X ^ 1) := by
    simp only [zsmul_eq_mul]; ring
  have hrhs : (2 - (1 - X) * X ^ 2 : PowerSeries ℚ) =
      (2 : ℤ) • X ^ 0 + (-1 : ℤ) • X ^ 2 + (1 : ℤ) • X ^ 3 := by
    simp only [zsmul_eq_mul]; ring
  rw [hlhs, hrhs] at hegf
  have hstep : ∀ k : ℕ, (a (k + 3) : ℚ) / ((k + 3).factorial : ℚ) = 1 := by
    intro k
    induction k with
    | zero =>
      rw [show 0 + 3 = 3 from rfl, a_eq_small (by omega), aSmall_vals.2.2.2.1]
      norm_num
    | succ k ih =>
      have hc := congrArg (PowerSeries.coeff (k + 4)) hegf
      simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow,
        show 1 ≤ k + 4 by omega, show k + 4 - 1 = k + 3 by omega,
        show k + 4 ≠ 0 by omega, show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega,
        ite_true, ite_false] at hc
      simp only [zsmul_eq_mul] at hc
      norm_num at hc
      rw [ih] at hc
      rw [show k + 1 + 3 = k + 4 by omega]
      linarith
  have hinj_ge5 : ∀ n : ℕ, 5 ≤ n →
      Function.Injective (fun σ : Equiv.Perm (Fin n) => (toeplitz σ).permanent) := by
    intro n hn5
    have hdiv := hstep (n - 3)
    rw [show n - 3 + 3 = n by omega] at hdiv
    have hf0 : (n.factorial : ℚ) ≠ 0 := by positivity
    have ha_q : (a n : ℚ) = (n.factorial : ℚ) := (div_eq_one_iff_eq hf0).mp hdiv
    have ha_nat : a n = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast ha_q
    have hinjOn := Finset.card_image_iff.mp ha_nat
    intro σ τ hperm
    exact hinjOn (Finset.mem_univ σ) (Finset.mem_univ τ) hperm
  exact ⟨fun n hn5 σ τ ⟨h0, hne0⟩ hp => hne0 (by rw [hinj_ge5 n hn5 hp]),
         fun n hn5 σ τ hne _ hp => hne (hinj_ge5 n hn5 hp)⟩

end OMA.R_oeis_a369833_R1
