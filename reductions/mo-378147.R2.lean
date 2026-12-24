import OMAStatements.S_mo_378147

/-!
Prime residue tests for the restricted divisor sum. For each prime p
we select shifts j with small cofactor h for which hp is 1 modulo
2j+1 and h divides n-j. The test only asks if n mod p lies in this set.
H1 converts passed tests into distinct divisors with their shifts.
H2 is an open pointwise square root lower bound for the number of successes.
The expected count diverges already from the shift j = 0.
-/
namespace OMA.R_mo_378147_R2
open OMA.S_mo_378147 Finset Filter

private theorem divergence : Tendsto (fun y : ℕ =>
    ∑ p ∈ (range y).filter Nat.Prime, (1:ℝ) / p) atTop atTop := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := {p : ℕ | Nat.Prime p}.indicator (fun n => (1:ℝ) / n))
    (fun i => by simp only [Set.indicator]; split <;> positivity)).mp
      not_summable_one_div_on_primes
  simpa only [sum_filter, Set.indicator, Set.mem_ofPred_eq] using t

private theorem grow : Tendsto (fun n : ℕ => 2 ^ (Nat.log 2 n).sqrt : ℕ → ℕ)
    atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (f := fun n : ℕ => (Nat.log 2 n).sqrt)
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(b*b))] with n hn
  exact Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) hn)

def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≤ n ∧
    ∃ j h : ℕ, j < p ∧ 0 < h ∧ h < p ∧ h ∣ n-j ∧ p ∣ n-j ∧ 2*j+1 ∣ h*p-1) →
    1 + #S ≤ a n

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
  let y := 2 ^ (Nat.log 2 n).sqrt
  let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
    ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
  let P := (range y).filter Nat.Prime
  (∑ p ∈ P, ((R p).card : ℝ) / p) ≤ (1 + ((P.filter (fun p => n % p ∈ R p)).card : ℝ))^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_378147.main := by
  intro h₁ h₂
  apply tendsto_atTop.2
  intro b
  filter_upwards [h₂, (divergence.comp grow).eventually (eventually_ge_atTop ((b:ℝ)^2)),
    eventually_ge_atTop 1] with n hn large pos
  let y := 2 ^ (Nat.log 2 n).sqrt
  let R (p : ℕ) := (range p).filter (fun j => (2*j+1)^3 ≤ p ∧
    ∃ h ∈ Icc 1 (2*j+1), h < p ∧ h^4 ≤ 2*j+1 ∧ h ∣ n-j ∧ 2*j+1 ∣ h*p-1)
  let P := (range y).filter Nat.Prime
  let S := P.filter (fun p => n % p ∈ R p)
  have byn : y ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sqrt_le_self (Nat.log 2 n))).trans (Nat.pow_log_le_self _ (by omega))
  have tests : 1 + #S ≤ a n := by
    apply h₁
    intro p hp
    obtain ⟨mem,hpR⟩ := mem_filter.mp hp
    obtain ⟨lt,pr⟩ := mem_filter.mp mem
    have le := (mem_range.mp lt).le.trans byn
    obtain ⟨hj,_,h,hi,hl,_,hd,cong⟩ := mem_filter.mp hpR
    have ltj := mem_range.mp hj
    have eq : n % p ≡ n [MOD p] := Nat.mod_mod _ _
    exact ⟨pr,le,_,h,ltj,(mem_Icc.mp hi).1,hl,hd,
      (Nat.modEq_iff_dvd' (ltj.le.trans le)).mp eq,cong⟩
  have mass : (∑ p ∈ P, (1:ℝ)/p) ≤ ∑ p ∈ P, ((R p).card : ℝ)/p := by
    apply sum_le_sum
    intro p hp
    have pr := (mem_filter.mp hp).2
    have z : 0 ∈ R p := by
      exact mem_filter.mpr ⟨mem_range.mpr pr.pos,by simpa using (show 1 ≤ p from pr.pos),
        1,by simp,pr.one_lt,by simp,one_dvd _,by simp⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ (R p).card from
      card_pos.mpr ⟨0,z⟩)) (by positivity)
  have l : (b:ℝ)^2 ≤ (1+(#S:ℝ))^2 := le_trans large (le_trans mass hn)
  have : b ≤ 1 + #S := by
    have g : (b:ℝ) ≤ 1 + (#S:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (#S)]
    exact_mod_cast g
  omega

end OMA.R_mo_378147_R2
