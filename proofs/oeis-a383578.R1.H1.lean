import OMAReductions.R_oeis_a383578_R1
import Mathlib

-- Step oeis-a383578.R1.H1: hypothesis H1 of reduction oeis-a383578.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → smooth (pr n) ((pr n - 1).factorial + 1) = if n = 3 ∨ n = 6 ∨ n = 103 then pr n ^ 2 else pr n

namespace A383578H1

/-- Trial division by `2 ≤ m < 36`; agrees with primality below `36 ^ 2`. -/
def isP (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m < 36, 2 ≤ m → m < p → ¬ m ∣ p

instance (p : ℕ) : Decidable (isP p) := by unfold isP; infer_instance

theorem isP_iff {p : ℕ} (hp : p < 1296) : isP p ↔ p.Prime := by
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hpos : 0 < p := by omega
    have hsq := Nat.minFac_sq_le_self hpos hnp
    have hmf : p.minFac < 36 := by
      by_contra hc
      push Not at hc
      have : 36 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hc 2
      omega
    have h1 : p ≠ 1 := by omega
    have hlt : p.minFac < p := (Nat.not_prime_iff_minFac_lt h2).mp hnp
    exact h _ hmf (Nat.Prime.two_le (Nat.minFac_prime h1)) hlt (Nat.minFac_dvd p)
  · intro hp'
    refine ⟨hp'.two_le, fun m _ hm hmp hdvd => ?_⟩
    rcases (Nat.dvd_prime hp').mp hdvd with h | h <;> omega

theorem count_eq (n : ℕ) (hn : n ≤ 1296) : Nat.count Nat.Prime n = Nat.count isP n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact (isP_iff (by omega)).symm

theorem nthP {k n : ℕ} (hp : n.Prime) (hc : Nat.count isP n = k) (hn : n < 1296) :
    Nat.nth Nat.Prime k = n := by
  rw [← hc, ← count_eq n (by omega)]
  exact Nat.nth_count hp

theorem pr3 : OMA.S_oeis_a383578.pr 3 = 5 := nthP (by norm_num) (by decide) (by norm_num)
theorem pr6 : OMA.S_oeis_a383578.pr 6 = 13 := nthP (by norm_num) (by decide) (by norm_num)
theorem pr103 : OMA.S_oeis_a383578.pr 103 = 563 :=
  nthP (by norm_num) (by decide +kernel) (by norm_num)
theorem pr200 : OMA.S_oeis_a383578.pr 200 = 1223 :=
  nthP (by norm_num) (by decide +kernel) (by norm_num)

/-- `n! mod p^3`, computed with small numbers. -/
def fm (p n : ℕ) : ℕ := Nat.rec (1 % p ^ 3) (fun i acc => acc * (i + 1) % p ^ 3) n

theorem fm_eq (p n : ℕ) : fm p n = n.factorial % p ^ 3 := by
  induction n with
  | zero => simp [fm]
  | succ i ih =>
    show fm p i * (i + 1) % p ^ 3 = _
    rw [ih, Nat.factorial_succ, Nat.mod_mul_mod, mul_comm]

theorem modlink (p e : ℕ) (he : e ≤ 3) :
    (fm p (p - 1) + 1) % p ^ e = ((p - 1).factorial + 1) % p ^ e := by
  have h : p ^ e ∣ p ^ 3 := pow_dvd_pow p he
  rw [fm_eq, Nat.add_mod, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

theorem fac_eq {p k e : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h1 : p ^ e ∣ k) (h2 : ¬ p ^ (e + 1) ∣ k) :
    k.factorization p = e := by
  have a := (hp.pow_dvd_iff_le_factorization hk).mp h1
  have b : ¬ e + 1 ≤ k.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hk).mpr h)
  omega

theorem sp5 : (fm 5 (5 - 1) + 1) % 5 ^ 2 = 0 ∧ (fm 5 (5 - 1) + 1) % 5 ^ 3 ≠ 0 := by decide +kernel
theorem sp13 : (fm 13 (13 - 1) + 1) % 13 ^ 2 = 0 ∧ (fm 13 (13 - 1) + 1) % 13 ^ 3 ≠ 0 := by decide +kernel
theorem sp563 : (fm 563 (563 - 1) + 1) % 563 ^ 2 = 0 ∧ (fm 563 (563 - 1) + 1) % 563 ^ 3 ≠ 0 := by
  decide +kernel

theorem special (p : ℕ) (h : p = 5 ∨ p = 13 ∨ p = 563) :
    p ^ 2 ∣ (p - 1).factorial + 1 ∧ ¬ p ^ 3 ∣ (p - 1).factorial + 1 := by
  have key : (fm p (p - 1) + 1) % p ^ 2 = 0 ∧ (fm p (p - 1) + 1) % p ^ 3 ≠ 0 := by
    rcases h with rfl | rfl | rfl
    · exact sp5
    · exact sp13
    · exact sp563
  rw [modlink p 2 (by norm_num), modlink p 3 le_rfl] at key
  exact ⟨Nat.dvd_of_mod_eq_zero key.1, fun hd => key.2 (Nat.mod_eq_zero_of_dvd hd)⟩

theorem chk1 : ∀ p < 400, ¬ isP p ∨ p = 5 ∨ p = 13 ∨ p = 563 ∨
    (fm p (p - 1) + 1) % p ^ 2 ≠ 0 := by decide +kernel
theorem chk2 : ∀ p < 400, ¬ isP (p + 400) ∨ p + 400 = 563 ∨
    (fm (p + 400) (p + 399) + 1) % (p + 400) ^ 2 ≠ 0 := by decide +kernel
theorem chk3 : ∀ p < 424, ¬ isP (p + 800) ∨
    (fm (p + 800) (p + 799) + 1) % (p + 800) ^ 2 ≠ 0 := by decide +kernel
theorem chk (p : ℕ) (hp : p.Prime) (hle : p ≤ 1223) (hs : ¬ (p = 5 ∨ p = 13 ∨ p = 563)) :
    ¬ p ^ 2 ∣ (p - 1).factorial + 1 := by
  have hi : isP p := (isP_iff (by omega)).mpr hp
  have key : (fm p (p - 1) + 1) % p ^ 2 ≠ 0 := by
    rcases Nat.lt_or_ge p 400 with h | h
    · rcases chk1 p h with h' | h' | h' | h' | h'
      · exact absurd hi h'
      · exact absurd (Or.inl h') hs
      · exact absurd (Or.inr (Or.inl h')) hs
      · exact absurd (Or.inr (Or.inr h')) hs
      · exact h'
    rcases Nat.lt_or_ge p 800 with h2 | h2
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 400 := ⟨p - 400, by omega⟩
      rcases chk2 q (by omega) with h' | h' | h'
      · exact absurd hi h'
      · exact absurd (Or.inr (Or.inr h')) hs
      · simpa using h'
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 800 := ⟨p - 800, by omega⟩
      rcases chk3 q (by omega) with h' | h'
      · exact absurd hi h'
      · simpa using h'
  intro hd
  apply key
  rw [modlink p 2 (by norm_num)]
  exact Nat.mod_eq_zero_of_dvd hd

end A383578H1

open A383578H1 OMA.S_oeis_a383578 in
theorem OMA.solution : OMA.R_oeis_a383578_R1.H1 := by
  intro n hn1 hn200
  have hinf := Nat.infinite_setOfPred_prime
  have hp : (pr n).Prime := Nat.prime_nth_prime (n - 1)
  have hle : pr n ≤ 1223 := by
    rw [← pr200]; exact (Nat.nth_le_nth hinf).mpr (by omega)
  have inj : ∀ m, 1 ≤ m → (pr n = pr m ↔ n = m) := fun m hm => by
    constructor
    · intro h
      have := Nat.nth_injective hinf h
      omega
    · rintro rfl; rfl
  have hcond : (n = 3 ∨ n = 6 ∨ n = 103) ↔ (pr n = 5 ∨ pr n = 13 ∨ pr n = 563) := by
    rw [← pr3, ← pr6, ← pr103, inj 3 (by norm_num), inj 6 (by norm_num), inj 103 (by norm_num)]
  generalize hP : pr n = p at hp hle hcond
  have hk0 : (p - 1).factorial + 1 ≠ 0 := by omega
  have hw : p ∣ (p - 1).factorial + 1 := by
    have h := (Nat.prime_iff_fac_equiv_neg_one hp.one_lt.ne').mp hp
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h]; ring
  have hsm : smooth p ((p - 1).factorial + 1) = p ^ ((p - 1).factorial + 1).factorization p := by
    unfold smooth
    have : ((p - 1).factorial + 1).primeFactors.filter (· ≤ p) = {p} := by
      ext q
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hq, hqd, -⟩, hqp⟩
        by_contra hne
        have hqlt : q ≤ p - 1 := by omega
        have h1 : q ∣ (p - 1).factorial := Nat.dvd_factorial hq.pos hqlt
        have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hqd
        exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
      · rintro rfl
        exact ⟨⟨hp, hw, hk0⟩, le_rfl⟩
    rw [this, Finset.prod_singleton]
  rw [hsm]
  by_cases hs : n = 3 ∨ n = 6 ∨ n = 103
  · rw [if_pos hs]
    have hs' := hcond.mp hs
    obtain ⟨h2, h3⟩ := special p hs'
    rw [fac_eq hp hk0 h2 h3]
  · rw [if_neg hs]
    have hs' : ¬ (p = 5 ∨ p = 13 ∨ p = 563) := fun h => hs (hcond.mpr h)
    have h2 := chk p hp hle hs'
    rw [fac_eq (e := 1) hp hk0 (by rwa [pow_one]) (by simpa using h2), pow_one]

