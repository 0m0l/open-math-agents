import OMAStatements.S_oeis_a131617
import Mathlib

/-! Strip the highest decimal digit from a least putative counterexample.
The last j+1 places survive when a new leading digit is inserted at position j ≥ 2.
The first step only concerns the 92 possible small remainders.
The second concerns a smaller power that has a five, all of whose fives are above the preserved places. -/
namespace A131617LeadingDigit

private lemma linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨n+z+z*x, by rw [pow_succ,hz]; ring⟩

private theorem mem_of_place (x j : ℕ) (h : x/10^j%10=5) : 5 ∈ Nat.digits 10 x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem _
    apply ih
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h

private theorem position_mod (x w i : ℕ) (hi : i < w) :
    (x % 10^w) / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨s,hs⟩ : ∃ s, w=i+(s+1) := ⟨w-i-1,by omega⟩
  have hd : 10 ∣ (10 : ℕ)^(s+1) := ⟨10^s,by rw [pow_succ']⟩
  rw [hs,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

private theorem period (t : ℕ) : ∃ z : ℕ, 3^(10^(2+t)) = 1+10^(3+t)*z := by
  induction t with
  | zero => exact ⟨3^100/1000, by decide⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨s,hs⟩ := linear (10^(3+t)*z) 10
    refine ⟨z+10^(2+t)*z^2*s, ?_⟩
    rw [← Nat.add_assoc, pow_succ, pow_mul, hz, hs]
    rw [show 3+(t+1)=(3+t)+1 by omega,pow_succ 10 (3+t)]
    rw [show 3+t=(2+t)+1 by omega,pow_succ 10 (2+t)]
    ring

theorem inherit_position (r a j p : ℕ) (hj : 2 ≤ j) (hp : p < j+1)
    (hd : 3^r/10^p%10=5) : 5 ∈ Nat.digits 10 (3^(r+a*10^j)) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=2+t := ⟨j-2,by omega⟩
  obtain ⟨z,hz⟩ := period t
  have h : 3^(10^(2+t)) ≡ 1 [MOD 10^(3+t)] := by
    rw [hz]; exact Nat.add_mul_mod_self_left _ _ _
  have he : 3^(r+a*10^(2+t)) ≡ 3^r [MOD 10^(3+t)] := by
    rw [pow_add 3 r, Nat.mul_comm a (10^(2+t)), pow_mul]
    simpa only [one_pow,Nat.mul_one] using (h.pow a).mul_left (3^r)
  have hp' : p < 3+t := by omega
  apply mem_of_place _ p
  rw [← position_mod _ (3+t) p hp',show _ % 10^(3+t) = _ from he,position_mod _ (3+t) p hp']
  exact hd

end A131617LeadingDigit

namespace OMA.R_oeis_a131617_R2

/-- Add one leading digit to a remainder among 0 through 91. -/
def H1 : Prop := ∀ r a j : ℕ, r ≤ 91 → 0 < a → a < 10 → 91 < r+a*10^j →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

/-- Propagation from a smaller good power when none of its fives lies in the inherited suffix. -/
def H2 : Prop := ∀ r a j : ℕ, 91 < r → r < 10^j → 2 ≤ j → 0 < a → a < 10 →
    5 ∈ Nat.digits 10 (3^r) → (∀ p < j+1, 3^r/10^p%10 ≠ 5) →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131617.main := by
  intro small propagate
  have good (k : ℕ) : 91 < k → 5 ∈ Nat.digits 10 (3^k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases low : k < 100
      · interval_cases k <;> decide
      let j := Nat.log 10 k
      let r := k % 10^j
      let a := k / 10^j
      have hpos : 0 < (10:ℕ)^j := by positivity
      have lo : 10^j ≤ k := Nat.pow_log_le_self 10 (by omega)
      have hi : k < 10^j * 10 := by
        rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
      have hj : 2 ≤ j := by
        by_contra! hn
        interval_cases j <;> norm_num at hi <;> omega
      have hr : r < 10^j := Nat.mod_lt _ hpos
      have hap : 0 < a := Nat.div_pos lo hpos
      have ha : a < 10 := (Nat.div_lt_iff_lt_mul hpos).2 (by simpa [Nat.mul_comm] using hi)
      have decomp : k = r+a*10^j := by
        simpa only [r,a,Nat.mul_comm (k / 10^j)] using (Nat.mod_add_div k (10^j)).symm
      rw [decomp]
      by_cases hs : r ≤ 91
      · exact small r a j hs hap ha (decomp ▸ hk)
      have before := ih r (hr.trans_le lo) (by omega)
      by_cases hit : ∃ p < j+1, 3^r/10^p%10=5
      · obtain ⟨p,hp,hd⟩ := hit
        exact A131617LeadingDigit.inherit_position r a j p hj hp hd
      · exact propagate r a j (by omega) hr hj hap ha before (by simpa using hit)
  refine ⟨?_, ?_⟩
  · show 5 ∉ Nat.digits 10 (3^91)
    decide
  · intro k hk
    by_contra! h
    exact hk (good k h)

end OMA.R_oeis_a131617_R2
