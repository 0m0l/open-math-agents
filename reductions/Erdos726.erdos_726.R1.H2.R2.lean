-- Credit: @MBimrose
import OMAReductions.R_Erdos726_erdos_726_R1
-- Builds on reductions/Erdos726.erdos_726.R1.H1.R1.lean (lefttosolve main).

/-! The high-band estimate `Erdos726.erdos_726.R1.H2` via the floor identity
`(2*x)/p - 2*(x/p) = 1_{p/2 < x % p}` for odd primes `p`.  With the centered floor
deviations `phi_a(p) = (a*x)/p - (a*x)/p + 1/2`, this rewrites the upper-half indicator
sum as `(1/2) W - 2 F_1 + F_2`, where `W` is the reciprocal mass of the high prime band.
Thus `R1.H2` follows from (H1) small centered floor deviations for `a = 1, 2` and
(H2) the total reciprocal mass `W = (1/4) log k + o(log k)`. -/

namespace OMA.R_Erdos726_erdos_726_R1_H2_R2

/-- Centered floor deviations of `a*x/p` over the high prime band, for `a = 1, 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
    let x := 2^k + j*(k+1)^2
    let B := (k+3)^4
    let T := 2^(k.sqrt.sqrt^3)
    x < 2^(k+1) → ∀ a : ℕ, a = 1 ∨ a = 2 →
      |∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ T<p),
        (((((a*x)/p : ℕ) : ℝ) - ((a*x : ℕ) : ℝ)/(p:ℝ) + 1/2)/(p:ℝ))| ≤
        ε*Real.log (k:ℝ)

/-- The total reciprocal mass of the high prime band. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
    let x := 2^k + j*(k+1)^2
    let B := (k+3)^4
    let T := 2^(k.sqrt.sqrt^3)
    x < 2^(k+1) →
      |(∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ T<p),
        (1:ℝ)/p) - (1:ℝ)/4*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ)


lemma odd_mod_two {p : ℕ} (hp : p.Prime) (hlarge : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h2 | ho
  · omega
  · exact ho

lemma div_sub_div_eq_indicator (x p : ℕ) (hp : p.Prime) (hlarge : 2 < p) :
    (((2*x)/p : ℕ) : ℝ) - 2*((x/p : ℕ) : ℝ) =
      if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ) else 0 := by
  have hpodd : p % 2 = 1 := odd_mod_two hp hlarge
  have hx : p * (x / p) + x % p = x := Nat.div_add_mod x p
  have hx' : 2*x = p * (2*(x / p)) + 2*(x % p) := by
    calc
      2*x = 2*(p*(x/p) + x%p) := by rw [hx]
      _ = p*(2*(x/p)) + 2*(x%p) := by ring
  have hdiv : (2*x)/p = 2*(x/p) + (2*(x%p))/p := by
    rw [hx', Nat.mul_add_div hp.pos]
  have hrlt := Nat.mod_lt x hp.pos
  rw [hdiv]
  push_cast
  ring_nf
  by_cases h : p < 2*(x%p)
  · have hlt2 : 2*(x%p) < 2*p := by omega
    have hdiv1 : (2*(x%p))/p = 1 := by
      have := Nat.div_eq_of_lt_le (k := 1) (n := p) (m := 2*(x%p)) (by omega) (by omega)
      simpa using this
    have hdiv1x : (x % p * 2) / p = 1 := by simpa [mul_comm] using hdiv1
    rw [hdiv1x]
    have hreal : (p:ℝ)*(1/2) < ((x%p:ℕ):ℝ) := by
      have : (p:ℝ) < 2*((x%p:ℕ):ℝ) := by exact_mod_cast h
      linarith
    rw [if_pos hreal]
    norm_num
  · have hle : 2*(x%p) ≤ p := Nat.le_of_not_gt h
    have hne : 2*(x%p) ≠ p := by
      intro he
      have hdvd : 2 ∣ p := ⟨x%p, by omega⟩
      have hzero : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hlt : 2*(x%p) < p := by omega
    have hdiv0 : (2*(x%p))/p = 0 := Nat.div_eq_of_lt hlt
    have hdiv0x : (x % p * 2) / p = 0 := by simpa [mul_comm] using hdiv0
    rw [hdiv0x]
    have hreal : ¬ (p:ℝ)*(1/2) < ((x%p:ℕ):ℝ) := by
      have : 2*((x%p:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast hle
      linarith
    rw [if_neg hreal]
    norm_num

theorem main : H1 → H2 → OMA.R_Erdos726_erdos_726_R1.H2 := by
  intro hFloor hMass ε hε
  obtain ⟨K1, hK1⟩ := hFloor (ε/8) (by positivity)
  obtain ⟨K2, hK2⟩ := hMass (ε/8) (by positivity)
  refine ⟨max (max K1 K2) 2, ?_⟩
  intro k hk j
  dsimp only
  intro hx
  let x := 2^k + j*(k+1)^2
  let B := (k+3)^4
  let T := 2^(k.sqrt.sqrt^3)
  let P := (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ T<p)
  let W := ∑ p ∈ P, (1:ℝ)/p
  let F1 := ∑ p ∈ P,
    ((((x/p : ℕ) : ℝ) - ((x : ℕ) : ℝ)/(p:ℝ) + 1/2)/(p:ℝ))
  let F2 := ∑ p ∈ P,
    (((((2*x)/p : ℕ) : ℝ) - ((2*x : ℕ) : ℝ)/(p:ℝ) + 1/2)/(p:ℝ))
  let S := ∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ =>
    p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧ B<p ∧ T<p), (1:ℝ)/p
  change |S - (1:ℝ)/8*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ)
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left K1 K2) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right K1 K2) (le_max_left _ _)) hk
  have hk2' : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hP : ∀ p ∈ P, 2 < p := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_range] at hp
    have hT : 2 ≤ T := by
      simp only [T]
      have h0 : 0 < k.sqrt.sqrt := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
      have hm : 1 ≤ k.sqrt.sqrt := Nat.succ_le_of_lt h0
      have hs : 1 ≤ k.sqrt.sqrt ^ 3 := by
        calc 1 = 1^3 := by norm_num
          _ ≤ k.sqrt.sqrt ^ 3 := Nat.pow_le_pow_left hm 3
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(k.sqrt.sqrt^3) := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have hC := hK1 k hk1 j hx
  have hW0 := hK2 k hk2 j hx
  have hF1 : |F1| ≤ ε/8*Real.log (k:ℝ) := by
    simpa [F1, P, x, B, T, one_mul] using hC 1 (Or.inl rfl)
  have hF2 : |F2| ≤ ε/8*Real.log (k:ℝ) := by
    simpa [F2, P, x, B, T, two_mul] using hC 2 (Or.inr rfl)
  have hW : |W - (1:ℝ)/4*Real.log (k:ℝ)| ≤ ε/8*Real.log (k:ℝ) := by
    simpa [W, P, x, B, T] using hW0
  have hset : (Finset.range (x+1)).filter (fun p : ℕ =>
      p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧ B<p ∧ T<p) =
      P.filter (fun p : ℕ => (p:ℝ)/2 < ((x%p:ℕ):ℝ)) := by
    ext p
    simp only [P, Finset.mem_filter]
    tauto
  have hSsum : S = ∑ p ∈ P,
      (if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ)/p else 0) := by
    dsimp only [S]
    rw [hset, Finset.sum_filter]
  have hterm : ∀ p ∈ P,
      (if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ)/p else 0) =
        (1/2)*(1/p) - 2*((((x/p : ℕ) : ℝ) - ((x : ℕ) : ℝ)/(p:ℝ) + 1/2)/(p:ℝ))
          + (((((2*x)/p : ℕ) : ℝ) - ((2*x : ℕ) : ℝ)/(p:ℝ) + 1/2)/(p:ℝ)) := by
    intro p hpP
    have hpprime : p.Prime := by
      simp only [P, Finset.mem_filter, Finset.mem_range] at hpP
      exact hpP.2.1
    have hplarge : 2 < p := hP p hpP
    have hpos : (p:ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
    have hnum := div_sub_div_eq_indicator x p hpprime hplarge
    have hlhs : (if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ)/p else 0) =
        (if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ) else 0) / (p:ℝ) := by
      by_cases hc : (p:ℝ)/2 < ((x%p:ℕ):ℝ) <;> simp [hc]
    rw [hlhs, ← hnum]
    field_simp [hpos]
    push_cast
    ring
  have hS : S = (1/2)*W - 2*F1 + F2 := by
    rw [hSsum]
    dsimp only [F1, F2, W]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := hterm p hp
    linarith
  have hlog : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hF1b := abs_le.mp hF1
  have hF2b := abs_le.mp hF2
  have hWb := abs_le.mp hW
  have hId : S - (1:ℝ)/8*Real.log (k:ℝ) =
      (1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2 := by
    rw [hS]
    ring
  rw [hId]
  have h1 : (1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2 ≤
      |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2| := le_abs_self _
  -- direct bound
  have hWabs : |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))| ≤ (1/2)*(ε/8*Real.log (k:ℝ)) := by
    rw [abs_mul]
    have hhalf : |(1/2:ℝ)| = 1/2 := by norm_num
    rw [hhalf]
    nlinarith [abs_nonneg (W - (1:ℝ)/4*Real.log (k:ℝ))]
  have h2F : |(-2)*F1| ≤ 2*(ε/8*Real.log (k:ℝ)) := by
    rw [abs_mul, abs_neg]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]
    nlinarith [abs_nonneg F1]
  have htri : |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2| ≤
      |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))| + |(-2)*F1| + |F2| := by
    calc
      |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2|
          = |((1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))) + (-2)*F1 + F2| := by ring_nf
      _ ≤ |((1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))) + (-2)*F1| + |F2| := abs_add_le _ _
      _ ≤ |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))| + |(-2)*F1| + |F2| := by
        linarith [abs_add_le ((1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ))) ((-2)*F1)]
  have hle : |(1/2)*(W - (1:ℝ)/4*Real.log (k:ℝ)) - 2*F1 + F2| ≤
      (7/8)*ε*Real.log (k:ℝ) := by
    have := add_le_add (add_le_add hWabs h2F) hF2
    nlinarith
  have hcoef : (7/8:ℝ)*ε*Real.log (k:ℝ) ≤ ε*Real.log (k:ℝ) := by
    nlinarith [mul_nonneg hε.le hlog]
  exact le_trans hle hcoef

end OMA.R_Erdos726_erdos_726_R1_H2_R2
