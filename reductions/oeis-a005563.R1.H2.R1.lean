import OMAReductions.R_oeis_a005563_R1

/-!
# Certified elimination (`8 ≤ k ≤ 100`), Wilson-prime barrier, and 2-adic factorization for Brocard-Ramanujan

Strengthens `OMA.R_oeis_a005563_R1.H2` (`∀ n k : ℕ, 8 ≤ k → n ^ 2 ≠ k.factorial + 1`):
1. **Unconditional elimination of `8 ≤ k ≤ 100`**:
   Certifies via `decide +kernel` on `(Nat.sqrt (k! + 1)) ^ 2 ≠ k! + 1` that no solution exists for `8 ≤ k ≤ 100`.
2. **Wilson-prime barrier (`Nat.Prime (k + 1)`)**:
   Proves unconditionally via `ZMod.wilsons_lemma` that if `k + 1` is prime and `n ^ 2 = k! + 1`, then `(k + 1) ^ 2 ∣ k! + 1`.
3. **2-adic consecutive-coprime factorization (composite `k + 1`)**:
   Proves unconditionally `2 ^ (k / 2) ∣ k!`, `n = 2 * m + 1` with `4 * m * (m + 1) = k!`, and splits on parity of `m` into `2 ^ (k / 2 - 2) ∣ m` (`H2`) vs `2 ^ (k / 2 - 2) ∣ m + 1` (`H3`).
-/

namespace OMA.R_oeis_a005563_R1_H2_R1

private def noBrocard (k : ℕ) : Bool :=
  decide ((Nat.sqrt (k.factorial + 1)) ^ 2 ≠ k.factorial + 1)

private lemma small_k_ok : (List.range' 8 93).all noBrocard = true := by
  decide +kernel

private lemma no_sol_small {n k : ℕ} (h8 : 8 ≤ k) (hle : k ≤ 100)
    (hn : n ^ 2 = k.factorial + 1) : False := by
  have hall := small_k_ok
  rw [List.all_eq_true] at hall
  have hmem : k ∈ List.range' 8 93 := List.mem_range'.mpr ⟨k - 8, by omega, by omega⟩
  have hok := hall k hmem
  simp only [noBrocard, decide_eq_true_eq] at hok
  have hsq : n * n = k.factorial + 1 := by simpa [Nat.pow_two] using hn
  have hs : (k.factorial + 1).sqrt = n := by
    rw [← hsq]
    exact Nat.sqrt_eq n
  rw [hs] at hok
  exact hok hn

private lemma wilson_sq_dvd {n k : ℕ} (hp : Nat.Prime (k + 1))
    (hn : n ^ 2 = k.factorial + 1) : (k + 1) ^ 2 ∣ k.factorial + 1 := by
  have : Fact (k + 1).Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma (k + 1)
  rw [Nat.add_sub_cancel] at hw
  have hz : (((k.factorial + 1 : ℕ) : ZMod (k + 1))) = 0 := by
    push_cast
    rw [hw]
    ring
  have hdvd : k + 1 ∣ k.factorial + 1 :=
    (ZMod.natCast_eq_zero_iff (k.factorial + 1) (k + 1)).mp hz
  rw [← hn] at hdvd
  have hdvd_n : k + 1 ∣ n := hp.dvd_of_dvd_pow hdvd
  have hdvd_sq : (k + 1) ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hdvd_n 2
  rwa [hn] at hdvd_sq

private lemma two_pow_half_dvd_factorial (k : ℕ) : 2 ^ (k / 2) ∣ k.factorial := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more k ih1 _ =>
    rw [Nat.add_div_right k (by decide), pow_succ', Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
    have h2 : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨(j + 1) * (2 * j + 1), by ring⟩
      · exact ⟨(2 * j + 3) * (j + 1), by ring⟩
    exact Nat.mul_dvd_mul h2 ih1

/-- Prime `k + 1` above `100` reduces to a Wilson-prime Brocard solution. -/
def H1 : Prop :=
  ∀ n k : ℕ, 100 < k → Nat.Prime (k + 1) → (k + 1) ^ 2 ∣ k.factorial + 1 →
    n ^ 2 ≠ k.factorial + 1

/-- Composite `k + 1` above `100`, even `m = (n - 1) / 2` with `2 ^ (k / 2 - 2) ∣ m`. -/
def H2 : Prop :=
  ∀ m k : ℕ, 100 < k → ¬ Nat.Prime (k + 1) → Even m → 2 ^ (k / 2 - 2) ∣ m →
    4 * m * (m + 1) ≠ k.factorial

/-- Composite `k + 1` above `100`, odd `m = (n - 1) / 2` with `2 ^ (k / 2 - 2) ∣ m + 1`. -/
def H3 : Prop :=
  ∀ m k : ℕ, 100 < k → ¬ Nat.Prime (k + 1) → Odd m → 2 ^ (k / 2 - 2) ∣ m + 1 →
    4 * m * (m + 1) ≠ k.factorial

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005563_R1.H2 := by
  intro h1 h2 h3 n k hk8 hn
  rcases le_or_gt k 100 with hle | hgt
  · exact no_sol_small hk8 hle hn
  · by_cases hp : Nat.Prime (k + 1)
    · exact h1 n k hgt hp (wilson_sq_dvd hp hn) hn
    · have hpow : 2 ^ (k / 2) ∣ k.factorial := two_pow_half_dvd_factorial k
      have hk_split : k / 2 = 2 + (k / 2 - 2) := by omega
      have hpow_eq : 2 ^ (k / 2) = 4 * 2 ^ (k / 2 - 2) := by
        rw [hk_split, pow_add]
        norm_num
      have h4_pow : 4 ∣ 2 ^ (k / 2) := ⟨2 ^ (k / 2 - 2), hpow_eq⟩
      have h4 : 4 ∣ k.factorial := dvd_trans h4_pow hpow
      have hn_odd : n % 2 = 1 := by
        by_contra hne
        obtain ⟨t, rfl⟩ : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨q, hq⟩ := h4
        have h4t : (2 * t) ^ 2 = 4 * (t * t) := by ring
        rw [h4t, hq] at hn
        omega
      set m := n / 2
      have hm_eq : n = 2 * m + 1 := by omega
      have hfac : 4 * m * (m + 1) = k.factorial := by
        rw [hm_eq] at hn
        linarith
      have hpow2 : 2 ^ (k / 2 - 2) ∣ m * (m + 1) := by
        have hdvd : 4 * 2 ^ (k / 2 - 2) ∣ 4 * (m * (m + 1)) := by
          rw [← hpow_eq, ← mul_assoc, hfac]
          exact hpow
        exact Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
      rcases Nat.even_or_odd m with hm_even | hm_odd
      · have hm1_odd : Odd (m + 1) := by
          obtain ⟨j, hj⟩ := hm_even
          exact ⟨j, by omega⟩
        have hcop : Nat.Coprime (2 ^ (k / 2 - 2)) (m + 1) :=
          (Nat.coprime_two_left.mpr hm1_odd).pow_left (k / 2 - 2)
        exact h2 m k hgt hp hm_even (hcop.dvd_of_dvd_mul_right hpow2) hfac
      · have hcop : Nat.Coprime (2 ^ (k / 2 - 2)) m :=
          (Nat.coprime_two_left.mpr hm_odd).pow_left (k / 2 - 2)
        exact h3 m k hgt hp hm_odd (hcop.dvd_of_dvd_mul_left hpow2) hfac

end OMA.R_oeis_a005563_R1_H2_R1
