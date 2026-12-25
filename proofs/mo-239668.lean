import OMAStatements.S_mo_239668
import Mathlib

namespace OMA.P_mo_239668
open OMA.S_mo_239668

theorem det (p : Int) (a : Nat → Int) (b : Nat → Nat) : ∀ n,
    schneiderP p a b (n + 1) * schneiderQ p a b n -
      schneiderP p a b n * schneiderQ p a b (n + 1) =
      (-1 : Int) ^ n * p ^ schneiderValSum b (n + 1) := by
  intro n
  induction n with
  | zero => simp [schneiderP, schneiderQ, schneiderValSum]
  | succ n ih =>
    have e1 : schneiderP p a b (n + 2) = a (n + 2) * schneiderP p a b (n + 1) +
        p ^ b (n + 2) * schneiderP p a b n := rfl
    have e2 : schneiderQ p a b (n + 2) = a (n + 2) * schneiderQ p a b (n + 1) +
        p ^ b (n + 2) * schneiderQ p a b n := rfl
    have e3 : schneiderValSum b (n + 2) = schneiderValSum b (n + 1) + b (n + 2) := rfl
    rw [e1, e2, e3, pow_add, pow_succ]
    linear_combination (-(p ^ b (n + 2))) * ih

theorem unit1 (p : Int) (a : Nat → Int) (b : Nat → Nat)
    (ha : ∀ k, 1 ≤ k → ∃ u v : Int, u * a k + v * p = 1) (hb : ∀ k, 1 ≤ k → 1 ≤ b k) :
    ∀ n, ∃ u v : Int, u * schneiderQ p a b (n + 1) + v * p = 1 := by
  intro n
  induction n with
  | zero => exact ha 1 le_rfl
  | succ n ih =>
    obtain ⟨u1, v1, h1⟩ := ha (n + 2) (by omega)
    obtain ⟨u2, v2, h2⟩ := ih
    have e2 : schneiderQ p a b (n + 2) = a (n + 2) * schneiderQ p a b (n + 1) +
        p ^ b (n + 2) * schneiderQ p a b n := rfl
    have hbn := hb (n + 2) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, b (n + 2) = c + 1 := ⟨b (n + 2) - 1, by omega⟩
    refine ⟨u1 * u2, v1 + v2 - v1 * v2 * p - u1 * u2 * p ^ c * schneiderQ p a b n, ?_⟩
    show u1 * u2 * schneiderQ p a b (n + 2) + _ = 1
    rw [e2, hc, pow_succ]
    linear_combination (1 - v2 * p) * h1 + u1 * a (n + 2) * h2

theorem cauchy (p : Int) (a : Nat → Int) (b : Nat → Nat) (n : Nat) : ∀ j,
    p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b (n + j) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + j)) ∧
    p ^ schneiderValSum b (n + 1) ∣
        (schneiderP p a b (n + j + 1) * schneiderQ p a b n -
         schneiderP p a b n * schneiderQ p a b (n + j + 1)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [Nat.add_zero, det]
    exact Dvd.intro_left _ rfl
  | succ j ih =>
    refine ⟨by rw [show n + (j + 1) = n + j + 1 by omega]; exact ih.2, ?_⟩
    have e1 : schneiderP p a b (n + (j + 1) + 1) = a (n + j + 2) * schneiderP p a b (n + j + 1) +
        p ^ b (n + j + 2) * schneiderP p a b (n + j) := by
      rw [show n + (j + 1) + 1 = n + j + 2 by omega]; rfl
    have e2 : schneiderQ p a b (n + (j + 1) + 1) = a (n + j + 2) * schneiderQ p a b (n + j + 1) +
        p ^ b (n + j + 2) * schneiderQ p a b (n + j) := by
      rw [show n + (j + 1) + 1 = n + j + 2 by omega]; rfl
    rw [e1, e2]
    have key : (a (n + j + 2) * schneiderP p a b (n + j + 1) + p ^ b (n + j + 2) * schneiderP p a b (n + j)) * schneiderQ p a b n - schneiderP p a b n * (a (n + j + 2) * schneiderQ p a b (n + j + 1) + p ^ b (n + j + 2) * schneiderQ p a b (n + j)) = a (n + j + 2) * (schneiderP p a b (n + j + 1) * schneiderQ p a b n - schneiderP p a b n * schneiderQ p a b (n + j + 1)) + p ^ b (n + j + 2) * (schneiderP p a b (n + j) * schneiderQ p a b n - schneiderP p a b n * schneiderQ p a b (n + j)) := by ring
    rw [key]
    exact dvd_add (dvd_mul_of_dvd_right ih.2 _) (dvd_mul_of_dvd_right ih.1 _)

theorem isum (f : Nat → Int) (n : Nat) : intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

theorem pmc (f g : Nat → Int) (k : Nat) :
    polyMulCoeff f g k = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, f q.1 * g q.2 := by
  rw [polyMulCoeff, isum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem pmc' (f g : Nat → Int) (k : Nat) :
    polyMulCoeff f g k = PowerSeries.coeff k (PowerSeries.mk f * PowerSeries.mk g) := by
  rw [pmc, PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_mk]

theorem pade (m n : Nat) (A P₁ P₂ Q₁ Q₂ : Nat → Int)
    (h1 : ∀ i, m < i → P₁ i = 0) (h2 : ∀ i, m < i → P₂ i = 0)
    (h3 : ∀ j, n < j → Q₁ j = 0) (h4 : ∀ j, n < j → Q₂ j = 0)
    (h5 : ∀ k, k ≤ m + n → polyMulCoeff Q₁ A k = P₁ k)
    (h6 : ∀ k, k ≤ m + n → polyMulCoeff Q₂ A k = P₂ k) :
    ∀ k, polyMulCoeff P₁ Q₂ k = polyMulCoeff P₂ Q₁ k := by
  intro k
  by_cases hk : k ≤ m + n
  · have L : ∀ (P Q R : Nat → Int), (∀ i, i ≤ m + n → polyMulCoeff Q A i = P i) →
        polyMulCoeff P R k =
          PowerSeries.coeff k ((PowerSeries.mk Q * PowerSeries.mk A) * PowerSeries.mk R) := by
      intro P Q R hQ
      rw [pmc, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [← hQ q.1 (by omega), pmc', PowerSeries.coeff_mk]
    rw [L P₁ Q₁ Q₂ h5, L P₂ Q₂ Q₁ h6]
    congr 1; ring
  · rw [pmc, pmc]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases hi : m < q.1
    · rw [h1 _ hi, h2 _ hi]; ring
    · rw [h4 _ (by omega), h3 _ (by omega)]; ring

end OMA.P_mo_239668

open OMA.S_mo_239668 OMA.P_mo_239668 in
/-- Determinant/Cauchy by the convergent recurrence, units by Bezout induction, Dirichlet by pigeonhole into ZMod M, Pade via power-series coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_239668.main := by
  refine ⟨?_, ?_, pade⟩
  · intro p a b ha hb
    refine ⟨det p a b, ?_, ?_⟩
    · intro n
      cases n with
      | zero => exact ⟨1, 0, by simp [schneiderQ]⟩
      | succ n => exact unit1 p a b ha hb n
    · intro n m hnm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact (cauchy p a b n j).1
  · intro M H r hM hH hMH
    have : NeZero M := ⟨by omega⟩
    let f : Fin H × Fin H → ZMod M := fun st => (((st.1 : Nat) : Int) * r - ((st.2 : Nat) : Int) : Int)
    have hc : Fintype.card (ZMod M) < Fintype.card (Fin H × Fin H) := by
      simp [ZMod.card]; exact hMH
    obtain ⟨⟨s1, t1⟩, ⟨s2, t2⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
    refine ⟨((t1 : Nat) : Int) - ((t2 : Nat) : Int), ((s1 : Nat) : Int) - ((s2 : Nat) : Int),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      apply hne
      have h1 : (s1 : Nat) = s2 := by omega
      have h2 : (t1 : Nat) = t2 := by omega
      rw [Prod.mk.injEq]; exact ⟨Fin.ext h1, Fin.ext h2⟩
    · have := t1.2; have := t2.2; omega
    · have := t1.2; have := t2.2; omega
    · have := s1.2; have := s2.2; omega
    · have := s1.2; have := s2.2; omega
    · have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 heq.symm
      convert this using 1
      ring
