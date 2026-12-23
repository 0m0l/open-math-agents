import OMAReductions.R_Erdos396_erdos_396_R20
import Mathlib

open Finset

namespace OMAR20Aux

theorem vdesc (p m r b : ℕ) [Fact p.Prime] (hr : r ≤ m) (hb : Nat.log p m < b) :
    padicValNat p (m.descFactorial r) + ∑ j ∈ Ico 1 b, (m - r) / p ^ j =
      ∑ j ∈ Ico 1 b, m / p ^ j := by
  have h := Nat.factorial_mul_descFactorial hr
  have hlog : Nat.log p (m - r) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  rw [← padicValNat_factorial hb, ← padicValNat_factorial hlog, ← h,
    padicValNat.mul (Nat.factorial_ne_zero _) (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega),
    add_comm]

theorem t1 (m r Q : ℕ) (hQ : 0 < Q) (hr : r ≤ m)
    (h : Q ∣ m - r ∨ ∀ x, m - r < x → x ≤ m → ¬ Q ∣ x) : m / Q ≤ (m - r) / Q + r / Q := by
  rcases h with ⟨c, hc⟩ | h
  · have e : m = r + Q * c := by omega
    rw [e, Nat.add_mul_div_left _ _ hQ, show r + Q * c - r = Q * c by omega,
      Nat.mul_div_cancel_left _ hQ]
    omega
  · have h1 := Nat.div_mul_le_self m Q
    by_cases hc : m - r < m / Q * Q
    · exact absurd (Dvd.intro_left _ rfl) (h _ hc h1)
    · push_neg at hc
      have : m / Q ≤ (m - r) / Q := (Nat.le_div_iff_mul_le hQ).mpr hc
      exact le_trans this (Nat.le_add_right _ _)

theorem t2 (m r Q : ℕ) (hQ : 0 < Q) (hr : r ≤ m)
    (h : Q ∣ m + 1 ∨ ∀ x, m - r < x → x ≤ m → ¬ Q ∣ x) : m / Q ≤ (m - r) / Q + r / Q := by
  rcases h with ⟨c, hc⟩ | h
  · have hm : m / Q ≤ c - 1 := by
      by_contra hcc
      push_neg at hcc
      have h1 : Q * c ≤ Q * (m / Q) := Nat.mul_le_mul_left _ (by omega)
      have h2 := Nat.mul_div_le m Q
      omega
    have hr' := Nat.div_add_mod r Q
    have hu := Nat.mod_lt r hQ
    have hmr : (c - 1 - r / Q) * Q ≤ m - r := by
      rw [Nat.sub_mul, Nat.sub_mul, one_mul]
      have e1 : c * Q = Q * c := mul_comm _ _
      have e2 : r / Q * Q = Q * (r / Q) := mul_comm _ _
      omega
    have : c - 1 - r / Q ≤ (m - r) / Q := (Nat.le_div_iff_mul_le hQ).mpr hmr
    generalize (m - r) / Q = A at *
    generalize r / Q = s0 at *
    generalize m / Q = B0 at *
    omega
  · have h1 := Nat.div_mul_le_self m Q
    by_cases hc : m - r < m / Q * Q
    · exact absurd (Dvd.intro_left _ rfl) (h _ hc h1)
    · push_neg at hc
      have : m / Q ≤ (m - r) / Q := (Nat.le_div_iff_mul_le hQ).mpr hc
      exact le_trans this (Nat.le_add_right _ _)

theorem key (k n p : ℕ) (hkn : k < n) (hp : p.Prime) :
    ∃ i₀ ≤ k,
      (∀ i ≤ k, (n - i).factorization p ≤ (n - i₀).factorization p) ∧
      (n.descFactorial (k + 1)).factorization p ≤
        (n - i₀).factorization p + (i₀.factorial).factorization p +
          ((k - i₀).factorial).factorization p ∧
      (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ≤
        (k.factorial).factorization p := by
  haveI := Fact.mk hp
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (range (k + 1))
    (fun i => (n - i).factorization p) ⟨0, by simp⟩
  rw [mem_range] at hi₀
  have hmax' : ∀ i ≤ k, (n - i).factorization p ≤ (n - i₀).factorization p :=
    fun i hi => hmax i (mem_range.mpr (by omega))
  refine ⟨i₀, by omega, hmax', ?_, ?_⟩
  · have hno : ∀ j x, n - k ≤ x → x ≤ n → p ^ j ∣ x → p ^ j ∣ n - i₀ := by
      intro j x hx1 hx2 hd
      have hx0 : x ≠ 0 := by omega
      have h1 := (hp.pow_dvd_iff_le_factorization hx0).mp hd
      have h2 := hmax' (n - x) (by omega)
      rw [show n - (n - x) = x by omega] at h2
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr (h1.trans h2)
    have h1 : (n - (i₀ + 1)).descFactorial (k + 1 - (i₀ + 1)) * n.descFactorial (i₀ + 1) =
        n.descFactorial (k + 1) := Nat.descFactorial_mul_descFactorial (by omega)
    have h2 : n.descFactorial (i₀ + 1) = (n - i₀) * n.descFactorial i₀ := Nat.descFactorial_succ n i₀
    rw [h2, show k + 1 - (i₀ + 1) = k - i₀ by omega] at h1
    simp only [Nat.factorization_def _ hp]
    rw [← h1, padicValNat.mul (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
      (mul_ne_zero (by omega) (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)),
      padicValNat.mul (by omega) (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]
    have hb : Nat.log p n < n + 1 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · omega
      · exact Nat.log_lt_of_lt_pow (by omega)
          (lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.pow_le_pow_right hp.pos (by omega)))
    -- side A
    have hA := vdesc p n i₀ (n + 1) (by omega) hb
    have hfA := padicValNat_factorial (p := p) (n := i₀) (b := n + 1)
      (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)
    have sA : ∑ j ∈ Ico 1 (n + 1), n / p ^ j ≤
        ∑ j ∈ Ico 1 (n + 1), ((n - i₀) / p ^ j + i₀ / p ^ j) := by
      apply sum_le_sum
      intro j _
      apply t1 n i₀ (p ^ j) (pow_pos hp.pos j) (by omega)
      by_cases hd : p ^ j ∣ n - i₀
      · exact Or.inl hd
      · right
        intro x hx1 hx2 hx
        exact hd (hno j x (by omega) hx2 hx)
    rw [sum_add_distrib] at sA
    -- side B
    have hB := vdesc p (n - (i₀ + 1)) (k - i₀) (n + 1) (by omega)
      (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)
    have hfB := padicValNat_factorial (p := p) (n := k - i₀) (b := n + 1)
      (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)
    have sB : ∑ j ∈ Ico 1 (n + 1), (n - (i₀ + 1)) / p ^ j ≤
        ∑ j ∈ Ico 1 (n + 1), ((n - (i₀ + 1) - (k - i₀)) / p ^ j + (k - i₀) / p ^ j) := by
      apply sum_le_sum
      intro j _
      apply t2 (n - (i₀ + 1)) (k - i₀) (p ^ j) (pow_pos hp.pos j) (by omega)
      by_cases hd : p ^ j ∣ n - i₀
      · left
        rwa [show n - (i₀ + 1) + 1 = n - i₀ by omega]
      · right
        intro x hx1 hx2 hx
        exact hd (hno j x (by omega) (by omega) hx)
    rw [sum_add_distrib] at sB
    omega
  · have hd := Nat.factorial_mul_factorial_dvd_factorial (show i₀ ≤ k by omega)
    have h := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero k)).mpr hd p
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    simpa using h

theorem part2 (k n : ℕ) (hkn : k < n) :
    n.descFactorial (k + 1) ∣ ((Finset.range (k + 1)).lcm (fun i => n - i)) * k.factorial := by
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hl0 : (Finset.range (k + 1)).lcm (fun i => n - i) ≠ 0 := by
    intro h
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨i, hi, hi0⟩ := h
    have hi' : i < k + 1 := by simpa using hi
    have hi0' : n - i = 0 := hi0
    omega
  rw [← Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hl0 (Nat.factorial_ne_zero k))]
  intro p
  by_cases hp : p.Prime
  · obtain ⟨i₀, hi₀, _, hv, hf⟩ := key k n p hkn hp
    rw [Nat.factorization_mul hl0 (Nat.factorial_ne_zero k), Finsupp.add_apply]
    have : (n - i₀).factorization p ≤ ((Finset.range (k + 1)).lcm (fun i => n - i)).factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) hl0).mpr
        (Finset.dvd_lcm (s := range (k + 1)) (f := fun i => n - i) (mem_range.mpr (by omega))) p
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMAR20Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R20.H1 :=
  ⟨OMAR20Aux.key, OMAR20Aux.part2⟩
