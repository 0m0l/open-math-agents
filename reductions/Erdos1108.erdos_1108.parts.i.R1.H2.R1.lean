import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1
import Mathlib

/-!
# Odd prime powers among sums of distinct factorials: parity, mod-`p²` Euler, and Bertrand-gap split

Target: step `Erdos1108.erdos_1108.parts.i.R1.H2`, for every odd prime `p`, only finitely many
sums of distinct factorials `a = ∑_{n ∈ S} n!` (`S ⊂ ℕ_{≥ 1}` finite) are perfect `p`-th powers.

We discharge `S = ∅` (`a = 0`) and split nonzero solutions `a = m ^ p` by the parity of `a`
(`1 ∈ S` vs `1 ∉ S`), proving three structural constraints inside `main`:

1. **Mod-`p²` Euler constraint (`1 ∈ S`, coprime case):** For `n ≥ 2p`, `p² ∣ n!`, so
   `a ≡ ∑_{n ∈ S, n < 2p} n! (mod p²)`. When `p ∤ a`, Euler's theorem gives
   `(∑_{n ∈ S, n < 2p} n!)^(p - 1) ≡ m^(p(p - 1)) ≡ 1 (mod p²)`.
2. **2-adic parity obstruction (`1 ∉ S`):** Every `n ∈ S` has `n ≥ 2`, so `2 ∣ a` forces `2^p ∣ a`
   and hence `4 ∣ a`. Since `4 ∣ n!` for `n ≥ 4` and `2! ≡ 3! ≡ 2 (mod 4)`, this forces `2 ∈ S ↔ 3 ∈ S`.
3. **Bertrand-gap divisibility (`1 ∉ S`):** For `k = min S ≥ 2`, Bertrand's postulate yields a prime
   `q` with `q ≤ k < 2q`. Then `q ∣ k!`, `q² ∤ k!`, and `q² ∣ n!` for all `n ≥ 2q`, while `q ∣ a = m^p`
   forces `q² ∣ a`. Thus `q² ∣ ∑_{n ∈ S, n < 2q} n!`, which forces a second element `n ∈ S` with
   `k < n < 2q`.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1

private lemma prime_pow_dvd_of_dvd_pow {p a m : ℕ} (hp : p.Prime)
    (hm : m ^ p = a) (hdvd : p ∣ a) : p ^ p ∣ a := by
  have hpm : p ∣ m := hp.dvd_of_dvd_pow (hm ▸ hdvd)
  rw [← hm]
  exact pow_dvd_pow_of_dvd hpm p

private lemma prime_sq_dvd_factorial_of_two_mul_le {q n : ℕ} (hq : q.Prime) (hn : 2 * q ≤ n) :
    q ^ 2 ∣ n.factorial := by
  have h1 : (2 * q).factorial ∣ n.factorial := Nat.factorial_dvd_factorial hn
  refine dvd_trans ?_ h1
  have hpos : 0 < 2 * q := by have := hq.pos; omega
  have hfac : (2 * q).factorial = (2 * q) * (2 * q - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
    simp [Nat.sub_add_cancel hpos]
  rw [hfac, sq]
  have hqle : q ≤ 2 * q - 1 := by have := hq.two_le; omega
  exact mul_dvd_mul ⟨2, by ring⟩ (dvd_trans (Nat.dvd_factorial hq.pos le_rfl)
    (Nat.factorial_dvd_factorial hqle))

private lemma not_prime_sq_dvd_factorial_of_lt_two_mul {q k : ℕ} (hq : q.Prime)
    (hqk : q ≤ k) (hk2q : k < 2 * q) : ¬ q ^ 2 ∣ k.factorial := by
  have hprod : ∀ m : ℕ, m.factorial = ∏ i ∈ Finset.Icc 1 m, i := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega), mul_comm]
  rw [hprod k]
  have hqmem : q ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hq.pos, hqk⟩
  rw [← Finset.mul_prod_erase _ _ hqmem, sq]
  intro hdvd
  have hdvd' : q ∣ ∏ i ∈ (Finset.Icc 1 k).erase q, i :=
    (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdvd'
  have hi_ne : i ≠ q := (Finset.mem_erase.mp hi).1
  have hi_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2
  obtain ⟨c, rfl⟩ := hqi
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith [hi_icc.2, hq.pos]

private lemma mod_p_sq_of_not_dvd {p a m : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (ha : a = ∑ n ∈ S, n.factorial) (hm : m ^ p = a) (hndvd : ¬ p ∣ a) :
    (∑ n ∈ S.filter (· < 2 * p), n.factorial) ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hcongr : a ≡ ∑ n ∈ S.filter (· < 2 * p), n.factorial [MOD p ^ 2] := by
    rw [ha, ← Finset.sum_filter_add_sum_filter_not S (· < 2 * p)]
    have hdvd : p ^ 2 ∣ ∑ n ∈ S.filter (fun n => ¬ n < 2 * p), n.factorial := by
      refine Finset.dvd_sum fun n hn => ?_
      have hge : 2 * p ≤ n := by
        have := (Finset.mem_filter.mp hn).2
        omega
      exact prime_sq_dvd_factorial_of_two_mul_le hp hge
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hcop_m : Nat.Coprime m (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpm => hndvd ?_
    rw [← hm]
    exact dvd_pow hpm hp.ne_zero
  have heuler : m ^ Nat.totient (p ^ 2) ≡ 1 [MOD p ^ 2] :=
    Nat.ModEq.pow_totient hcop_m
  have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    simp
  have ha_pow : a ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    rw [← hm, ← pow_mul, ← htot]
    exact heuler
  exact (hcongr.symm.pow (p - 1)).trans ha_pow

private lemma two_pow_dvd_and_two_iff_three {p a m : ℕ} {S : Finset ℕ} (h3 : 3 ≤ p)
    (hpos : ∀ n ∈ S, 0 < n) (h1 : 1 ∉ S) (ha : a = ∑ n ∈ S, n.factorial) (hm : m ^ p = a) :
    2 ^ p ∣ a ∧ (2 ∈ S ↔ 3 ∈ S) := by
  have h2a : 2 ∣ a := by
    rw [ha]
    refine Finset.dvd_sum fun n hn => ?_
    have hge2 : 2 ≤ n := by
      have := hpos n hn
      have : n ≠ 1 := fun h => h1 (h ▸ hn)
      omega
    exact dvd_trans (by decide : 2 ∣ Nat.factorial 2) (Nat.factorial_dvd_factorial hge2)
  have h2pow : 2 ^ p ∣ a := by
    have h2m : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow (hm ▸ h2a)
    rw [← hm]
    exact pow_dvd_pow_of_dvd h2m p
  have h4a : 4 ∣ a := dvd_trans (show 2 ^ 2 ∣ 2 ^ p from Nat.pow_dvd_pow 2 (by omega)) h2pow
  have h4hi : 4 ∣ ∑ n ∈ S.filter (fun n => ¬ n < 4), n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hge4 : 4 ≤ n := by
      have := (Finset.mem_filter.mp hn).2
      omega
    exact dvd_trans (by decide : 4 ∣ Nat.factorial 4) (Nat.factorial_dvd_factorial hge4)
  have h4lo : 4 ∣ ∑ n ∈ S.filter (· < 4), n.factorial := by
    have hsplit : a = (∑ n ∈ S.filter (· < 4), n.factorial) +
        ∑ n ∈ S.filter (fun n => ¬ n < 4), n.factorial := by
      rw [ha, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit] at h4a
    exact (Nat.dvd_add_left h4hi).mp h4a
  have hsum_lo : ∑ n ∈ S.filter (· < 4), n.factorial =
      (if 2 ∈ S then 2 else 0) + (if 3 ∈ S then 6 else 0) := by
    have heq : S.filter (· < 4) = ({2, 3} : Finset ℕ).filter (· ∈ S) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hnS, hn4⟩
        have hnpos := hpos n hnS
        have hn1 : n ≠ 1 := fun h => h1 (h ▸ hnS)
        exact ⟨by omega, hnS⟩
      · intro ⟨h23, hnS⟩
        exact ⟨hnS, by omega⟩
    rw [heq, Finset.sum_filter, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    simp [Nat.factorial]
  rw [hsum_lo] at h4lo
  refine ⟨h2pow, ?_⟩
  by_cases h2S : 2 ∈ S <;> by_cases h3S : 3 ∈ S <;> simp_all

private lemma bertrand_gap_of_min_ge_two {p a m k : ℕ} {S : Finset ℕ} (h3 : 3 ≤ p)
    (hkS : k ∈ S) (hkmin : ∀ n ∈ S, k ≤ n) (hk2 : 2 ≤ k)
    (ha : a = ∑ n ∈ S, n.factorial) (hm : m ^ p = a) :
    ∃ q : ℕ, q.Prime ∧ q ≤ k ∧ k < 2 * q ∧
      q ^ 2 ∣ ∑ n ∈ S.filter (· < 2 * q), n.factorial ∧
      ∃ n ∈ S, k < n ∧ n < 2 * q := by
  obtain ⟨q, hq, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hqk : q ≤ k := by omega
  have hk2q : k < 2 * q := by omega
  have hqa : q ∣ a := by
    rw [ha]
    refine Finset.dvd_sum fun n hn => ?_
    exact dvd_trans (Nat.dvd_factorial hq.pos hqk) (Nat.factorial_dvd_factorial (hkmin n hn))
  have hq2a : q ^ 2 ∣ a := by
    have hqm : q ∣ m := hq.dvd_of_dvd_pow (hm ▸ hqa)
    have hqpa : q ^ p ∣ a := by rw [← hm]; exact pow_dvd_pow_of_dvd hqm p
    exact dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ p)) hqpa
  have hq2hi : q ^ 2 ∣ ∑ n ∈ S.filter (fun n => ¬ n < 2 * q), n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hge : 2 * q ≤ n := by
      have := (Finset.mem_filter.mp hn).2
      omega
    exact prime_sq_dvd_factorial_of_two_mul_le hq hge
  have hq2lo : q ^ 2 ∣ ∑ n ∈ S.filter (· < 2 * q), n.factorial := by
    have hsplit : a = (∑ n ∈ S.filter (· < 2 * q), n.factorial) +
        ∑ n ∈ S.filter (fun n => ¬ n < 2 * q), n.factorial := by
      rw [ha, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit] at hq2a
    exact (Nat.dvd_add_left hq2hi).mp hq2a
  refine ⟨q, hq, hqk, hk2q, hq2lo, ?_⟩
  by_contra hnone
  push Not at hnone
  have hfilt : S.filter (· < 2 * q) = {k} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn2q⟩
      have hkn := hkmin n hnS
      by_contra hne
      have hlt : k < n := lt_of_le_of_ne hkn (Ne.symm hne)
      exact absurd hn2q (not_lt.mpr (hnone n hnS hlt))
    · rintro rfl
      exact ⟨hkS, hk2q⟩
  rw [hfilt, Finset.sum_singleton] at hq2lo
  exact not_prime_sq_dvd_factorial_of_lt_two_mul hq hqk hk2q hq2lo

/-- Odd sums of distinct factorials (`1 ∈ S`) that are `p`-th powers, satisfying the mod-`p²` Euler
congruence when `p ∤ a` and `p^p ∣ a` when `p ∣ a`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Set.Finite { a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧
      a = ∑ n ∈ S, n.factorial ∧ (∃ m : ℕ, m ^ p = a) ∧
      (p ∣ a → p ^ p ∣ a) ∧
      (¬ p ∣ a → (∑ n ∈ S.filter (· < 2 * p), n.factorial) ^ (p - 1) ≡ 1 [MOD p ^ 2]) }

/-- Even nonzero sums of distinct factorials (`1 ∉ S`) that are `p`-th powers, satisfying
`2 ∈ S ↔ 3 ∈ S`, `2^p ∣ a`, and the Bertrand-gap divisibility constraint at `k = min S ≥ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Set.Finite { a : ℕ | ∃ S : Finset ℕ, ∃ k ∈ S, (∀ n ∈ S, k ≤ n) ∧ 2 ≤ k ∧
      (2 ∈ S ↔ 3 ∈ S) ∧ a = ∑ n ∈ S, n.factorial ∧ (∃ m : ℕ, m ^ p = a) ∧
      2 ^ p ∣ a ∧
      (∃ q : ℕ, q.Prime ∧ q ≤ k ∧ k < 2 * q ∧
        q ^ 2 ∣ ∑ n ∈ S.filter (· < 2 * q), n.factorial ∧
        ∃ n ∈ S, k < n ∧ n < 2 * q) }

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1.H2 := by
  intro h1 h2 p hp h3
  refine ((Set.finite_singleton (0 : ℕ)).union ((h1 p hp h3).union (h2 p hp h3))).subset ?_
  rintro a ⟨⟨S, hpos, ha⟩, m, hm⟩
  by_cases hS : S.Nonempty
  · by_cases h1S : 1 ∈ S
    · refine Or.inr (Or.inl ⟨S, hpos, h1S, ha, ⟨m, hm⟩, ?_, ?_⟩)
      · exact prime_pow_dvd_of_dvd_pow hp hm
      · exact mod_p_sq_of_not_dvd hp ha hm
    · obtain ⟨h2pow, h23⟩ := two_pow_dvd_and_two_iff_three h3 hpos h1S ha hm
      let k := S.min' hS
      have hkS : k ∈ S := Finset.min'_mem S hS
      have hkmin : ∀ n ∈ S, k ≤ n := fun n hn => Finset.min'_le S n hn
      have hk2 : 2 ≤ k := by
        have := hpos k hkS
        have : k ≠ 1 := fun h => h1S (h ▸ hkS)
        omega
      have hbert := bertrand_gap_of_min_ge_two h3 hkS hkmin hk2 ha hm
      exact Or.inr (Or.inr ⟨S, k, hkS, hkmin, hk2, h23, ha, ⟨m, hm⟩, h2pow, hbert⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty] at ha
    exact Or.inl ha

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1
