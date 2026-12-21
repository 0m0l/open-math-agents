import OMAReductions.R_OeisA261307_conjecture_R1_H1_R1

/-
Control a reset block by charging a factor of two only for large decrements.
If D(j) = 7j+6-a(j), the gcd divides D(j), so it can at most double
the existing lag before the fixed clock increment of seven. Other steps
are charged additively. This estimate works at every cutoff.
-/

open Finset OeisA261307
open OMA.R_OeisA261307_conjecture_R1
open OMA.R_OeisA261307_conjecture_R1_H1_R1

namespace OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1

/-- Truncated loss up to a noninitial nonunit step, including the clock cost. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → a m = 0 → m+1 ≤ n →
    (∀ j : ℕ, m < j → j ≤ n → 0 < a j) →
    1 < Nat.gcd (a n) (7*n+6) →
    (∃ i : ℕ, m < i ∧ i < n ∧ 1 < Nat.gcd (a i) (7*i+6)) →
    let P := 7*m+6
    let A := 7 + ∑ j ∈ Ico (m+1) n,
      (7 + if 8*P+7 < (Nat.gcd (a j) (7*j+6))^2 then 0 else Nat.gcd (a j) (7*j+6))
    A^4 < 81*P^3

/-- Frequency of decrements above the square root of the initial potential.
No bound on the total number of nonunit steps is imposed here. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → a m = 0 → m+1 ≤ n →
    (∀ j : ℕ, m < j → j ≤ n → 0 < a j) →
    1 < Nat.gcd (a n) (7*n+6) →
    (∃ i : ℕ, m < i ∧ i < n ∧ 1 < Nat.gcd (a i) (7*i+6)) →
    let P := 7*m+6
    let B := ∑ j ∈ Ico (m+1) n,
      if 8*P+7 < (Nat.gcd (a j) (7*j+6))^2 then 1 else 0
    (6 * 2^B)^4 ≤ P

theorem lag_bound (m n C : ℕ) (hm : 0 < m) (hz : a m = 0) (hn : m+1 ≤ n)
    (hp : ∀ j : ℕ, m < j → j ≤ n → 0 < a j) :
    let A := 7 + ∑ j ∈ Ico (m+1) n,
      (7 + if C < (Nat.gcd (a j) (7*j+6))^2 then 0 else Nat.gcd (a j) (7*j+6))
    let B := ∑ j ∈ Ico (m+1) n,
      if C < (Nat.gcd (a j) (7*j+6))^2 then 1 else 0
    a n < 7*n+6 ∧ 7*n+6 ≤ a n + A * 2^B := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, add_zero, pow_zero, mul_one, restart_value m hm hz]
    omega
  | succ n hn ih =>
    specialize ih (fun j hj he => hp j hj (by omega))
    let g := Nat.gcd (a n) (7*n+6)
    have hpos := hp n (by omega) (by omega)
    have hle : g ≤ a n := Nat.gcd_le_left _ hpos
    have hg : g ≤ 7*n+6 - a n :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have step : a (n+1) = a n - g := positive_step n (by omega) hpos
    let A := 7 + ∑ j ∈ Ico (m+1) n,
      (7 + if C < (Nat.gcd (a j) (7*j+6))^2 then 0 else Nat.gcd (a j) (7*j+6))
    let B := ∑ j ∈ Ico (m+1) n,
      if C < (Nat.gcd (a j) (7*j+6))^2 then 1 else 0
    have old : 7*n+6 ≤ a n + A * 2^B := ih.2
    have one : 1 ≤ 2^B := Nat.one_le_pow _ _ (by decide)
    dsimp only
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, ← add_assoc 7]
    change a (n+1) < 7*(n+1)+6 ∧ 7*(n+1)+6 ≤ a (n+1) +
      (A + (7 + if C < g^2 then 0 else g)) * 2^(B + if C < g^2 then 1 else 0)
    constructor
    · omega
    by_cases h : C < g^2
    · simp only [if_pos h, add_zero]
      rw [pow_succ, ← Nat.mul_assoc, Nat.add_mul]
      omega
    · simp only [if_neg h, add_zero, Nat.add_mul]
      have := Nat.mul_le_mul_left g one
      rw [mul_one] at this
      omega

theorem impossible_budget {A B P : ℕ} (hA : A^4 < 81*P^3)
    (hB : (6 * 2^B)^4 ≤ P) : 2*(A*2^B) < P := by
  have h : (2*(A*2^B))^4 < P^4 := by
    calc
      _ = A^4 * (16 * (2^B)^4) := by ring
      _ < 81*P^3 * (16 * (2^B)^4) := Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = P^3 * (6 * 2^B)^4 := by ring
      _ ≤ P^3 * P := Nat.mul_le_mul_left _ hB
      _ = P^4 := by ring
  exact lt_of_not_ge (fun he => (not_le_of_gt h) (Nat.pow_le_pow_left he _))

theorem preceding_zero (i : ℕ) (hi : 2 < i) (h : 0 < a i) :
    ∃ m : ℕ, 0 < m ∧ a m = 0 ∧ m < i ∧ ∀ j : ℕ, m < j → j ≤ i → 0 < a j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : a i = 0
    · refine ⟨i, by omega, hz, by omega, ?_⟩
      intro j hj hj'
      rwa [show j = i+1 by omega]
    have hi' : 2 < i := by
      by_contra! hle
      have : i = 2 := by omega
      exact hz (this ▸ (by decide : a 2 = 0))
    obtain ⟨m,hm,hmz,hmi,hp⟩ := ih hi' (Nat.pos_of_ne_zero hz)
    refine ⟨m,hm,hmz,by omega,?_⟩
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj' with rfl | lt
    · exact h
    · exact hp j hj (by omega)

/-- Recover the omitted unit steps on the actual orbit, including positivity. -/
theorem clear_tail (j x d : ℕ) (hj : 0 < j) (hx : 1 < x)
    (hv : a j = x+d)
    (hc : ∀ s : ℕ, 0 < s → s ≤ d → Nat.Coprime (x+s) (7*(j+d+x)+6)) :
    a (j+d) = x ∧ ∀ r : ℕ, j ≤ r → r ≤ j+d → 0 < a r := by
  induction d generalizing j with
  | zero =>
    simp only [add_zero] at hv ⊢
    refine ⟨hv, fun r hr hr' => ?_⟩
    rw [show r = j by omega, hv]
    omega
  | succ d ih =>
    have hgood := (hc (d+1) (by omega) le_rfl).gcd_eq_one
    have hg : Nat.gcd (a j) (7*j+6) = 1 := by
      rw [constant_gcd, hv, show j+(x+d.succ) = j+d.succ+x by omega]
      exact hgood
    have step := positive_step j hj (by omega)
    have hn : a (j+1) = x+d := by omega
    obtain ⟨hval,hpos⟩ := ih (j+1) (by omega) hn (by
      intro s hs hsd
      rw [show j+1+d+x=j+d.succ+x by omega]
      exact hc s hs (by omega))
    rw [show j+d.succ=j+1+d by omega]
    refine ⟨hval, fun r hr hr' => ?_⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | lt
    · omega
    · exact hpos r (by omega) hr'

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1_H1_R1.H2 := by
  intro small rare i x t k hi hx ht _ _ g hg ha hk _ _ _ clear _ _
  have hi' : 2 < i := by
    by_contra! hi2
    interval_cases i <;> norm_num [a] at ha <;> omega
  have step : a (i+1) = a i - g := positive_step i hi (by omega)
  let n := i+1+t
  have pot : 7*(i+1+t+x)+6 = (k+7)*x := by rw [Nat.add_mul, hk]; omega
  obtain ⟨hval,hpos⟩ := clear_tail (i+1) x t (by omega) hx (by omega) (by rw [pot]; exact clear)
  change a n = x at hval
  have hd : a n ∣ 7*n+6 := by rw [hval]; exact ⟨k, hk.symm.trans (Nat.mul_comm _ _)⟩
  have hn : 1 < Nat.gcd (a n) (7*n+6) := by rw [Nat.gcd_eq_left hd, hval]; exact hx
  obtain ⟨m,hm,hz,hmi,hpre⟩ := preceding_zero i hi' (by omega)
  have hmn : m+1 ≤ n := by unfold n; omega
  have hp : ∀ j : ℕ, m < j → j ≤ n → 0 < a j := by
    intro j hj hj'
    by_cases b : j ≤ i
    · exact hpre j hj b
    · exact hpos j (by omega) hj'
  have prior : ∃ j : ℕ, m < j ∧ j < n ∧ 1 < Nat.gcd (a j) (7*j+6) :=
    ⟨i,hmi,by unfold n; omega,hg⟩
  have bound := impossible_budget (small m n hm hz hmn hp hn prior) (rare m n hm hz hmn hp hn prior)
  have hlag := lag_bound m n (8*(7*m+6)+7) hm hz hmn hp
  have hxle : a n ≤ 7*n+6 - a n :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub hd (dvd_refl _))
  exfalso
  omega

end OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1
