import OMAStatements.S_oeis_a229088

/-!
# OEIS A229088 and odd multiperfect numbers

Max Alekseyev observed the equivalence in https://oeis.org/A229088. The task-desk
note by @shaivsaga outlines the parity split used here.
Credit: @blakewest
-/

namespace OMA.R_oeis_a229088_R2
open Finset OMA.S_oeis_a229088

theorem total {k : ℕ} (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k + antisigma k = k * (k + 1) / 2 := by
  have split : (Icc 1 k).filter (fun d => d ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩
  have interval : (∑ i ∈ Icc 1 k, i) = ∑ i ∈ range (k+1), i := by
    apply sum_subset
    · intro a ha
      simp only [mem_Icc, mem_range] at *
      omega
    · intro a ha hb
      simp only [mem_range, mem_Icc] at *
      omega
  rw [ArithmeticFunction.sigma_one_apply, ← split, antisigma, sum_filter_add_sum_filter_not,
    interval, sum_range_id]
  simp [Nat.mul_comm]

theorem rem_options {u k : ℕ} (_hk : 0 < k) (hu : u < 2*k) :
    u % k = u ∨ u % k = u - k ∧ k ≤ u := by
  by_cases h : u < k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · exact Or.inr ⟨(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)), by omega⟩

private theorem odd_case (h s a : ℕ) (sum : s+a = (2*h+1)*(h+1)) :
    (s % (2*h+1) = a % (2*h+1)) ↔ (2*h+1) ∣ s := by
  let k := 2*h+1
  let r := s%k
  let t := a%k
  have hk : 0 < k := by dsimp [k]; omega
  have hr : r < k := Nat.mod_lt _ hk
  have ht : t < k := Nat.mod_lt _ hk
  have hsum : (r+t)%k = 0 := by
    dsimp [r,t,k]
    rw [← Nat.add_mod, sum]
    simp
  have cases : r+t = 0 ∨ r+t = k := by
    rcases rem_options (k := k) (u := r+t) hk (by omega) with h' | ⟨h',hle⟩ <;> omega
  rw [Nat.dvd_iff_mod_eq_zero]
  change r=t ↔ r=0
  dsimp [k] at cases hr ht
  omega


/-- On odd inputs the two residues agree exactly at multiperfect integers. -/
theorem odd_term {k : ℕ} (ho : Odd k) : IsTerm k ↔ k ∣ ArithmeticFunction.sigma 1 k := by
  obtain ⟨j,hj⟩ := ho
  have eqn : k = 2*j+1 := by omega
  clear hj
  subst k
  have hsum := total (k := 2*j+1) (by omega)
  have htotal : ArithmeticFunction.sigma 1 (2*j+1) + antisigma (2*j+1) = (2*j+1)*(j+1) := by
    have : (2*j+1)*(2*j+1+1) = ((2*j+1)*(j+1))*2 := by ring
    simpa [this] using hsum
  rw [IsTerm, and_iff_right (by omega : 0 < 2*j+1)]
  exact odd_case j _ _ htotal

/-- The divisor-sum congruence for even integers. -/
def H1 : Prop := ∀ k : ℕ, 1 < k → Even k →
  (IsTerm k ↔ 4 * Nat.gcd (ArithmeticFunction.sigma 1 k) k = k)

/-- There is no odd multiperfect integer greater than one. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → Odd k → ¬ k ∣ ArithmeticFunction.sigma 1 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229088.main := by
  intro even_case no_odd k hk
  rcases Nat.even_or_odd k with he | ho
  · exact even_case k hk he
  · rw [odd_term ho]
    have no := no_odd k hk ho
    obtain ⟨j,hj⟩ := ho
    omega

/-- Conversely the original classification rules out every odd multiperfect integer. -/
theorem odd_obstruction (target : type_of% @OMA.S_oeis_a229088.main) : H2 := by
  intro k hk ho hd
  have heq := (target k hk).1 ((odd_term ho).2 hd)
  obtain ⟨j,hj⟩ := ho
  omega

end OMA.R_oeis_a229088_R2
