import FormalConjectures.ErdosProblems.«409»

/-! A divisor-sum sieve formula for the conditional stopping time. -/

open scoped ArithmeticFunction.sigma BigOperators Topology

namespace OMA

def sigmaStep (n : ℕ) : ℕ := σ 1 n - 1

lemma sigmaStep_prime {n : ℕ} (hp : n.Prime) : sigmaStep n = n := by
  rw [sigmaStep, ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  exact Nat.add_sub_cancel n 1

lemma sigmaStep_lt {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) : n < sigmaStep n := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have hd := Nat.minFac_dvd n
  have hdl := (Nat.not_prime_iff_minFac_lt hn).mp hp
  have hd1 : n.minFac ≠ 1 := (Nat.minFac_prime h1).ne_one
  have hsub : ({n.minFac, n, 1} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd, h0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, h0⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, h0⟩
  have hle := Finset.sum_le_sum_of_subset hsub (f := id)
  have hne : n.minFac ≠ n := ne_of_lt hdl
  have hpos := (Nat.minFac_prime h1).pos
  simp [Finset.sum_insert, hne, hd1, h1, id] at hle
  rw [sigmaStep, ArithmeticFunction.sigma_one_apply]
  omega

-- The sieve processes integers in increasing order. It puts unit mass
-- at the starting integer and transmits half the mass on each forward edge.
noncomputable def mass (n m : ℕ) : ℝ :=
  (if m = n then 1 else 0) + ∑ v : Fin m, if sigmaStep v = m then (1/2) * mass n v else 0
termination_by m
decreasing_by exact v.isLt

lemma incoming_seed (n m : ℕ) :
    (∑ v : Fin m, if sigmaStep v = m then (if (v : ℕ) = n then (1/2 : ℝ) else 0) else 0) =
      if n < m ∧ sigmaStep n = m then (1/2 : ℝ) else 0 := by
  by_cases hn : n < m
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
    · simp [hn]
    · intro b _ hb
      have he : (b : ℕ) ≠ n := fun e => hb (Fin.ext e)
      simp [he]
    · simp
  · rw [if_neg fun h => hn h.1]
    apply Finset.sum_eq_zero
    intro v _
    have hv : (v : ℕ) ≠ n := fun e => hn (e ▸ v.isLt)
    simp [hv]

lemma mass_fixed {n : ℕ} (h : sigmaStep n = n) (m : ℕ) :
    mass n m = if m = n then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [mass]
    have hs : (∑ v : Fin m, if sigmaStep v = m then (1/2) * mass n v else 0) =
        (∑ v : Fin m, if sigmaStep v = m then (if (v : ℕ) = n then (1/2 : ℝ) else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [ih v v.isLt]
      split_ifs <;> simp
    rw [hs, incoming_seed, h, if_neg (by omega : ¬ (n < m ∧ n = m)), add_zero]

lemma mass_step {n : ℕ} (h : n < sigmaStep n) (m : ℕ) :
    mass n m = (if m = n then 1 else 0) + (1/2) * mass (sigmaStep n) m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    conv_lhs => rw [mass]
    have hs : (∑ v : Fin m, if sigmaStep v = m then (1/2) * mass n v else 0) =
        (∑ v : Fin m, if sigmaStep v = m then (if (v : ℕ) = n then (1/2 : ℝ) else 0) else 0) +
          (1/2) * (∑ v : Fin m, if sigmaStep v = m then (1/2) * mass (sigmaStep n) v else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [ih v v.isLt]
      split_ifs <;> ring
    rw [hs, incoming_seed]
    conv_rhs => rw [mass]
    by_cases he : m = sigmaStep n
    · simp [he, h, mul_add]
    · have he' : sigmaStep n ≠ m := Ne.symm he
      simp [he, he']

lemma mass_sum {k n : ℕ} (hn : 1 < n) (hp : (sigmaStep^[k] n).Prime)
    (hbefore : ∀ j < k, ¬ (sigmaStep^[j] n).Prime) :
    HasSum (mass n) (2 - (1/2 : ℝ)^k) := by
  induction k generalizing n with
  | zero =>
    have hp' : n.Prime := by simpa using hp
    rw [show mass n = (fun m => if m = n then 1 else 0) from
      funext (mass_fixed (sigmaStep_prime hp'))]
    simpa only [pow_zero, show (2 : ℝ) - 1 = 1 by norm_num] using hasSum_ite_eq n (1 : ℝ)
  | succ k ih =>
    have hnp : ¬ n.Prime := by simpa using hbefore 0 (Nat.zero_lt_succ k)
    have hlt := sigmaStep_lt hn hnp
    have hp' : (sigmaStep^[k] (sigmaStep n)).Prime := by
      simpa only [Function.iterate_succ_apply] using hp
    have hb : ∀ j < k, ¬ (sigmaStep^[j] (sigmaStep n)).Prime := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using hbefore (j + 1) (Nat.succ_lt_succ hj)
    have hsum := (hasSum_ite_eq n (1 : ℝ)).add ((ih (hn.trans hlt) hp' hb).mul_left (1/2 : ℝ))
    rw [show mass n = (fun m => (if m = n then 1 else 0) + (1/2) * mass (sigmaStep n) m) from
      funext (mass_step hlt)]
    convert hsum using 1
    rw [pow_succ]
    ring

end OMA

noncomputable def OMA.answer : ℕ → ℕ := fun n =>
  Nat.log 2 ⌊(2 - ∑' m, OMA.mass n m)⁻¹⌋₊

theorem OMA.solution : Erdos409.erdos_409.variants.sigma.answer = OMA.answer → type_of% @Erdos409.erdos_409.variants.sigma := by
  intro h
  rw [h]
  intro n hn hterm
  change ∃ i, (OMA.sigmaStep^[i] n).Prime at hterm
  let k := Nat.find hterm
  have hk : (OMA.sigmaStep^[k] n).Prime := Nat.find_spec hterm
  have hb : ∀ j < k, ¬ (OMA.sigmaStep^[j] n).Prime := fun j hj => Nat.find_min hterm hj
  have hs := (OMA.mass_sum hn hk hb).tsum_eq
  have ha : OMA.answer n = k := by
    rw [OMA.answer, hs, sub_sub_cancel, ← inv_pow]
    have htwo : (1/2 : ℝ)⁻¹ = 2 := by norm_num
    have hcast : (2 : ℝ)^k = ((2^k : ℕ) : ℝ) := by norm_cast
    rw [htwo, hcast, Nat.floor_natCast, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  change IsLeast {i | (OMA.sigmaStep^[i] n).Prime} (OMA.answer n)
  rw [ha]
  exact ⟨hk, fun _ hj => Nat.find_min' hterm hj⟩