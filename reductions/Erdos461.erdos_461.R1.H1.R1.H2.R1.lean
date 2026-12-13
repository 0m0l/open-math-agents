import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1_H2_R1

open Filter Erdos461 Finset

/-- Reciprocal mass, accessible by summing over distinct prime tuples. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℕ in atTop,
    a ≤ ∑ d ∈ ((Icc (t + 1) (t ^ 2)).filter fun d =>
    d.primeFactorsList.length = 2 * q ∧ d.primeFactorsList.Nodup ∧
    ∀ p ∈ d.primeFactorsList, p < t ∧
      t ^ ((100 * (2 ^ q - 2) : ℕ) + 1) < p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) ∧
      p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) < t ^ ((100 * (2 ^ q - 2) : ℕ) + 2)), (1 : ℝ) / d

/-- Only boundedly many primes above t^(1/(2q)) can divide m. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ B : ℕ, 0 < B ∧ ∀ᶠ t : ℕ in atTop,
    ∀ m : ℕ, 0 < m → m ≤ t ^ q + t → ((((Icc (t + 1) (t ^ 2)).filter fun d =>
    d.primeFactorsList.length = 2 * q ∧ d.primeFactorsList.Nodup ∧
    ∀ p ∈ d.primeFactorsList, p < t ∧
      t ^ ((100 * (2 ^ q - 2) : ℕ) + 1) < p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) ∧
      p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) < t ^ ((100 * (2 ^ q - 2) : ℕ) + 2))).filter (· ∣ m)).card ≤ B

/-- Signed discrepancy of the multiples counts (differences of two floor functions).
Only an o(t) estimate is needed. -/
def H3 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∀ n : ℕ, t ^ (q - 1) ≤ n → n ≤ t ^ q →
      |∑ d ∈ ((Icc (t + 1) (t ^ 2)).filter fun d =>
    d.primeFactorsList.length = 2 * q ∧ d.primeFactorsList.Nodup ∧
    ∀ p ∈ d.primeFactorsList, p < t ∧
      t ^ ((100 * (2 ^ q - 2) : ℕ) + 1) < p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) ∧
      p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) < t ^ ((100 * (2 ^ q - 2) : ℕ) + 2)), ((((Icc (n + 1) (n + t)).filter (d ∣ ·)).card : ℝ) - (t : ℝ) / d)| ≤ ε * t

lemma transfer (q t d m : ℕ) (hd : d ∈ ((Icc (t + 1) (t ^ 2)).filter fun d =>
    d.primeFactorsList.length = 2 * q ∧ d.primeFactorsList.Nodup ∧
    ∀ p ∈ d.primeFactorsList, p < t ∧
      t ^ ((100 * (2 ^ q - 2) : ℕ) + 1) < p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) ∧
      p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) < t ^ ((100 * (2 ^ q - 2) : ℕ) + 2))) (hm : 0 < m) (h : d ∣ m) :
    d ∣ smoothComponent t m := by
  obtain ⟨k, rfl⟩ := h
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hm.ne'
  have hk : k ≠ 0 := right_ne_zero_of_mul hm.ne'
  have he : (d.primeFactorsList.filter (· < t)) = d.primeFactorsList :=
    List.filter_eq_self.mpr fun p hp => decide_eq_true ((mem_filter.mp hd).2.2.2 p hp).1
  unfold smoothComponent
  rw [((Nat.perm_primeFactorsList_mul hd0 hk).filter (· < t)).prod_eq,
    List.filter_append, he, List.prod_append, Nat.prod_primeFactorsList hd0]
  exact dvd_mul_right _ _

lemma back (t m : ℕ) (hm : 0 < m) : smoothComponent t m ∣ m := by
  have h := (List.filter_sublist (p := fun p : ℕ => decide (p < t))
    (l := m.primeFactorsList)).prod_dvd_prod
  rw [Nat.prod_primeFactorsList hm.ne'] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_Erdos461_erdos_461_R1_H1_R1.H2 := by
  intro mass overlap err q hq
  obtain ⟨a, ha, ea⟩ := mass q hq
  obtain ⟨B, hB, eb⟩ := overlap q hq
  refine ⟨(a / 2) / B, by positivity, ?_⟩
  filter_upwards [ea, eb, err q hq (a / 2) (by positivity)] with t ht hb he
  intro n hn hn'
  let D := ((Icc (t + 1) (t ^ 2)).filter fun d =>
    d.primeFactorsList.length = 2 * q ∧ d.primeFactorsList.Nodup ∧
    ∀ p ∈ d.primeFactorsList, p < t ∧
      t ^ ((100 * (2 ^ q - 2) : ℕ) + 1) < p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) ∧
      p ^ (2 * q * (100 * (2 ^ q - 2) : ℕ)) < t ^ ((100 * (2 ^ q - 2) : ℕ) + 2))
  let I := Icc (n + 1) (n + t)
  let S := I.filter fun m => ∃ d ∈ D, d ∣ m
  have inj : Set.InjOn (smoothComponent t) (S : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨hx', d, hd, hdx⟩ := mem_filter.mp hx
    obtain ⟨x1, x2⟩ := mem_Icc.mp hx'
    obtain ⟨y1, y2⟩ := mem_Icc.mp (mem_filter.mp hy).1
    have hdy := transfer q t d x hd (by omega) hdx
    rw [eq] at hdy
    have dy := hdy.trans (back t y (by omega))
    have dt := (mem_Icc.mp (mem_filter.mp hd).1).1
    rcases lt_trichotomy x y with h | h | h
    · have := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub dy hdx)
      omega
    · exact h
    · have := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub hdx dy)
      omega
  have size : S.card ≤ f n t := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_mono (smoothComponent t) (filter_subset _ I))
  have upper : ∑ d ∈ D, (((Icc (n + 1) (n + t)).filter (d ∣ ·)).card : ℝ) ≤ (f n t : ℝ) * B := by
    calc
      _ = ∑ d ∈ D, ∑ m ∈ S, if d ∣ m then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have e : S.filter (d ∣ ·) = I.filter (d ∣ ·) := by
          ext m
          simp only [S, mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, d, hd, h.2⟩, h.2⟩⟩
        rw [sum_boole, e]
      _ ≤ ∑ _m ∈ S, (B : ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun m hm => ?_
        rw [sum_boole]
        obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hm).1
        exact_mod_cast hb m (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have low := (abs_le.mp (he n hn hn')).1
  rw [sum_sub_distrib] at low
  have hmass := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) t)
  rw [mul_sum] at hmass
  simp only [← mul_div_assoc, mul_one] at hmass
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < B)]
  dsimp [D] at upper
  linarith

end OMA.R_Erdos461_erdos_461_R1_H1_R1_H2_R1
