import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2
import Mathlib

/-!
# First-kind Cunningham chains: prime powers and a distinguished prime

For @perturbedmuffin's Fermat-modulus reduction of Jones's conjecture
(https://arxiv.org/abs/1104.1579). Write L = 2^r and M = 2^L + 1.

Prepend one term and take t = 12u + 4. Every term is 5 mod 6.
Lifting the exponent shows that if two successive terms are prime
powers then the second is prime. This proves H1 and lets us discard
the extra term after testing only for nonzero von Mangoldt weights.

For each position separately we prove that it can be prime at
arbitrarily large u while the entire tuple avoids any fixed finite
set of primes. The simultaneous step H2 remains open and is only a
sufficient condition, since we impose an extra term and a progression.

The last section certifies an explicit example of exact length nine.
-/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1

open Finset ArithmeticFunction CunninghamChain
open OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2
open scoped Classical

/-- Rigidity for consecutive odd prime powers away from the base 3. -/
def H1 : Prop :=
  ∀ a : ℕ, a % 2 = 1 → a % 3 = 2 → IsPrimePow a → IsPrimePow (2 * a + 1) →
    (2 * a + 1).Prime

theorem power_gap {q : ℕ} (hq : 2 ≤ q) (b : ℕ) (hb : 2 ≤ b) :
    (q - 1) * b < q ^ b - 1 := by
  induction b, hb using Nat.le_induction with
  | base =>
    have hsq : 2 * q ≤ q ^ 2 := by nlinarith
    omega
  | succ n hn ih =>
    have ho : 2 ≤ q ^ n := hq.trans (Nat.le_self_pow (by omega) _)
    rw [pow_succ, Nat.mul_succ]
    have : q ^ n + (q - 1) ≤ q ^ n * q := by
      have hq1 : q - 1 + 1 = q := by omega
      nlinarith
    omega

theorem prime_base_divides {q p a b : ℕ} (hp : p.Prime)
    (hq : 3 < q) (he : q ^ b - 1 = 2 * p ^ a) : p ∣ q - 1 := by
  have hd : q - 1 ∣ 2 * p ^ a := by
    rw [← he]
    simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd b)
  by_contra hn
  have hc := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right a
  have hx := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
  omega

theorem rigid_exponent {q p a b : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hq : q.Prime) (hq3 : 3 < q) (hb : 0 < b)
    (he : q ^ b - 1 = 2 * p ^ a) : b = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd := prime_base_divides hp hq3 he
  have hn : ¬ p ∣ q := by
    intro h
    apply hp.not_dvd_one
    exact (Nat.dvd_sub_iff_right (by omega : 1 ≤ q) h).mp hd
  have hv := padicValNat.pow_sub_pow hpo hq.one_lt hd hn hb.ne'
  rw [one_pow, he, padicValNat.mul (by decide) (pow_ne_zero _ hp.ne_zero),
    padicValNat.prime_pow] at hv
  have hpdiv : p ^ a ∣ (q - 1) * b := by
    apply (padicValNat_dvd_iff_le (by exact Nat.mul_ne_zero (by omega) hb.ne')).mpr
    rw [padicValNat.mul (by omega) hb.ne']
    omega
  have hc : Nat.Coprime 2 (p ^ a) := by
    apply Nat.Coprime.pow_right
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    obtain ⟨k, hk⟩ := hpo
    omega
  have htwo : 2 ∣ (q - 1) * b := by
    have := hq.eq_two_or_odd
    exact dvd_mul_of_dvd_left (by omega) _
  have hh := Nat.le_of_dvd (Nat.mul_pos (by omega) hb)
    (hc.mul_dvd_of_dvd_of_dvd htwo hpdiv)
  by_contra h
  exact (not_lt_of_ge (he ▸ hh : q ^ b - 1 ≤ (q - 1) * b)) (power_gap hq.two_le b (by omega))

theorem consecutive_rigidity : H1 := by
  intro x hodd hmod hx hy
  obtain ⟨p, a, hp, ha, he⟩ := (isPrimePow_nat_iff x).mp hx
  obtain ⟨q, b, hq, hb, hf⟩ := (isPrimePow_nat_iff _).mp hy
  have hpo : Odd p := by
    apply hp.odd_of_ne_two
    intro h
    have hd : 2 ∣ x := he ▸ dvd_pow (h ▸ dvd_refl p) ha.ne'
    omega
  have hqd : q ∣ 2 * x + 1 := by rw [← hf]; exact dvd_pow_self _ hb.ne'
  have hq3 : 3 < q := by
    have := hq.two_le
    by_contra! hn
    interval_cases q <;> omega
  have h1 := rigid_exponent hp hpo hq hq3 hb (by rw [hf, he]; omega)
  rwa [← hf, h1, pow_one]

/-- Combine the witnesses for an arbitrary finite list of local tests. -/
theorem simultaneous_residue {L : ℕ} (A D : ℕ → ℕ)
    (localOK : ∀ q : ℕ, q.Prime → ∃ u : ℕ, ∀ i < L, ¬ q ∣ A i * u + D i)
    (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) :
    ∃ v : ℕ, ∀ q ∈ S, ∀ i < L, ¬ q ∣ A i * v + D i := by
  have hh : ∀ q : ℕ, ∃ u : ℕ, ∀ i < L, q.Prime → ¬ q ∣ A i * u + D i := by
    intro q
    by_cases hq : q.Prime
    · obtain ⟨u, hu⟩ := localOK q hq
      exact ⟨u, fun i hi _ => hu i hi⟩
    · exact ⟨0, fun _ _ hp => (hq hp).elim⟩
  choose u hu using hh
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset u id S (fun q hq => (pr q hq).ne_zero)
    (fun q hq r hr hne => (Nat.coprime_primes (pr q hq) (pr r hr)).mpr hne)
  refine ⟨v, fun q hq i hi hd => hu q i hi (pr q hq) ?_⟩
  exact ((((hv q hq).mul_left (A i)).add_right (D i)).dvd_iff (dvd_refl q)).mp hd

/-- Fix any coordinate in an admissible tuple of positive-slope affine
forms. Dirichlet gives unbounded inputs where that coordinate is prime
and all the forms simultaneously avoid any prescribed finite prime set. -/
theorem one_prime_and_sieve {L : ℕ} (A D : ℕ → ℕ) (pos : ∀ i < L, 0 < A i)
    (localOK : ∀ q : ℕ, q.Prime → ∃ u : ℕ, ∀ i < L, ¬ q ∣ A i * u + D i)
    (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) (B j : ℕ) (hj : j < L) :
    ∃ u > B, (A j * u + D j).Prime ∧ ∀ q ∈ S, ∀ i < L, ¬ q ∣ A i * u + D i := by
  obtain ⟨v, hv⟩ := simultaneous_residue A D localOK S pr
  let W := ∏ q ∈ S, q
  let d := A j * v + D j
  have hw : 0 < W := prod_pos fun q hq => (pr q hq).pos
  have hA := pos j hj
  have hcop : d.Coprime (A j * W) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_of_dvd'
      intro q hq hd ha
      obtain ⟨u, hu⟩ := localOK q hq
      have hd' : q ∣ D j := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha v)).mpr hd
      exact (hu j hj (dvd_add (dvd_mul_of_dvd_left ha u) hd')).elim
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((pr q hq).coprime_iff_not_dvd.mpr (hv q hq j hj)).symm
  obtain ⟨p, hbig, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (A j * B + d) (Nat.mul_pos hA hw).ne' hcop
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ p)).mp hm.symm
  let u := v + W * k
  have he : p = A j * u + D j := by
    have hs : p = d + A j * W * k := by omega
    rw [hs]
    unfold d u
    ring
  refine ⟨u, ?_, he ▸ hp, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left (A j) h
    unfold d at hbig
    omega
  · intro q hq i hi hd
    have hdiv : q ∣ W := dvd_prod_of_mem (fun x => x) hq
    have hzero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdiv k)
    have huv : u ≡ v [MOD q] := by simpa only [add_zero] using hzero.add_left v
    exact hv q hq i hi ((((huv.mul_left (A i)).add_right (D i)).dvd_iff (dvd_refl q)).mp hd)

/-- The Fermat modulus at positive r is 5 modulo 12. -/
theorem fermat_mod_twelve (r : ℕ) (hr : 1 ≤ r) :
    (2 ^ (2 ^ r) + 1 : ℕ) % 12 = 5 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hm : (2 ^ (2 ^ n) : ℕ) % 12 = 4 := by omega
    rw [pow_succ 2 n, pow_mul, Nat.add_mod, sq, Nat.mul_mod, hm]

theorem prefix_residues {M : ℕ} (hm : M % 12 = 5) (u i : ℕ) :
    firstKindTerm (6 * M * u + (5 * M - 3) / 2) i % 2 = 1 ∧
    firstKindTerm (6 * M * u + (5 * M - 3) / 2) i % 3 = 2 := by
  induction i with
  | zero =>
    rw [firstKindTerm, show 6 * M * u = 6 * (M * u) by ring]
    constructor <;> omega
  | succ i ih =>
    rw [firstKindTerm]
    constructor <;> omega

theorem remove_predecessor {M : ℕ} (hm : M % 12 = 5) (u i : ℕ) :
    firstKindTerm (6 * M * u + (5 * M - 3) / 2) (i+1) =
      firstKindTerm (M * (12 * u + 4 + 1) - 2) i := by
  rw [add_comm i, ← firstKindTerm_shift]
  have h : firstKindTerm (6 * M * u + (5 * M - 3) / 2) 1 =
      M * (12 * u + 4 + 1) - 2 := by
    simp only [firstKindTerm]
    rw [show M * (12 * u + 4 + 1) = 2 * (6 * M * u) + 5 * M by ring]
    omega
  rw [h]

theorem term_affine (A D u i : ℕ) :
    firstKindTerm (A * u + D) i = (2 ^ i * A) * u + firstKindTerm D i := by
  have h := firstKindTerm_add_one (A * u + D) i
  have h' := firstKindTerm_add_one D i
  rw [show 2 ^ i * (A * u + D + 1) =
      2 ^ i * A * u + 2 ^ i * (D + 1) by ring, ← h'] at h
  omega

theorem avoid_slope_unit {q A : ℕ} (hq : q.Prime) (ha : ¬q ∣ A) (D : ℕ) :
    ∃ u : ℕ, ∀ i : ℕ, ¬ q ∣ firstKindTerm (A * u + D) i := by
  let _ : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := -((D : ZMod q) + 1) / (A : ZMod q)
  have hn : (A : ZMod q) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz : q ∣ A * z.val + D + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold z
    rw [mul_div_cancel₀ _ hn]
    ring
  refine ⟨z.val, fun i hd => hq.not_dvd_one ?_⟩
  apply (Nat.dvd_add_iff_right hd).mpr
  rw [firstKindTerm_add_one]
  exact dvd_mul_of_dvd_right hz _

theorem modulus_transfer {M q : ℕ} (hm : 2 ≤ M) (hd : q ∣ M) (s t i : ℕ) :
    firstKindTerm (M * (s + 1) - 2) i ≡ firstKindTerm (M * (t + 1) - 2) i [MOD q] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [firstKindTerm_add_one_progression M s i hm, firstKindTerm_add_one_progression M t i hm]
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.add_right_cancel' 1
  have hs := hm.trans (Nat.le_mul_of_pos_right M (show 0 < s + 1 by omega))
  have ht := hm.trans (Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M * (s + 1)),
    Nat.sub_add_cancel (by omega : 1 ≤ M * (t + 1))]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)).symm

/-- Adding the predecessor and imposing the new progression introduces no local obstruction. -/
theorem padded_local {M L : ℕ} (hm : M % 12 = 5)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
      ¬ q ∣ firstKindTerm (M * (t + 1) - 2) i)
    (q : ℕ) (hq : q.Prime) :
    ∃ u : ℕ, ∀ i < L + 1, ¬ q ∣ firstKindTerm (6 * M * u + (5 * M - 3) / 2) i := by
  by_cases ha : q ∣ 6 * M
  · rcases hq.dvd_mul.mp ha with h6 | hd
    · refine ⟨0, fun i _ he => ?_⟩
      obtain ⟨h2, h3⟩ := prefix_residues hm 0 i
      have hq2 := hq.two_le
      have hq6 := Nat.le_of_dvd (by decide : 0 < 6) h6
      interval_cases q <;> omega
    · obtain ⟨t, ht⟩ := adm q hq
      refine ⟨0, fun i hi he => ?_⟩
      cases i with
      | zero =>
        simp only [firstKindTerm, mul_zero, zero_add] at he
        have h3 : q ∣ 3 := by
          apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right he 2)).mpr
          rw [show 2 * ((5 * M - 3) / 2) + 3 = 5 * M by omega]
          exact dvd_mul_of_dvd_right hd 5
        have hq3 : q = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hq.ne_one
        subst q
        omega
      | succ i =>
        rw [remove_predecessor hm] at he
        exact ht i (by omega) (((modulus_transfer (by omega) hd (12 * 0 + 4) t i).dvd_iff
          (dvd_refl q)).mp he)
  · obtain ⟨u, hu⟩ := avoid_slope_unit hq ha ((5 * M - 3) / 2)
    exact ⟨u, fun i _ => hu i⟩

/-- Each chosen coordinate can be prime at arbitrarily large parameters
while every member of the tuple avoids the prescribed small primes. -/
theorem prime_in_each_position {M L : ℕ} (hm : M % 12 = 5)
    (adm : ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
      ¬ q ∣ firstKindTerm (M * (t + 1) - 2) i)
    (B j : ℕ) (hj : j < L + 1) :
    ∃ u > B, (firstKindTerm (6 * M * u + (5 * M - 3) / 2) j).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ∀ i < L + 1,
        ¬ q ∣ firstKindTerm (6 * M * u + (5 * M - 3) / 2) i := by
  let S := (range (B + 1)).filter Nat.Prime
  have hM : 0 < M := by omega
  have hs := one_prime_and_sieve (L := L + 1) (fun i => 2 ^ i * (6 * M))
    (fun i => firstKindTerm ((5 * M - 3) / 2) i) (fun i _ => by positivity)
    (by simpa only [term_affine] using padded_local hm adm)
    S (fun q hq => (mem_filter.mp hq).2) B j hj
  obtain ⟨u, hu, hp, hsieve⟩ := hs
  refine ⟨u, hu, ?_, fun q hq hqb i hi => ?_⟩
  · rw [term_affine]
    exact hp
  · rw [term_affine]
    exact hsieve q (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩) i hi

/-- The remaining simultaneous prime-power question. For each chosen
position there are unbounded witnesses avoiding every fixed finite sieve.
Can we make the joint von Mangoldt product nonzero at one parameter? -/
def H2 : Prop :=
  ∀ R : ℕ, 4 ≤ R → ∃ r ≥ R,
    let M := 2 ^ (2 ^ r) + 1
    let f := fun u i : ℕ => firstKindTerm (6 * M * u + (5 * M - 3) / 2) i
    (∀ B j : ℕ, j < 2 ^ r + 1 → ∃ u > B, (f u j).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ∀ i < 2 ^ r + 1, ¬ q ∣ f u i) →
    ∃ u : ℕ, (∏ i ∈ range (2 ^ r + 1), Λ (f u i)) ≠ 0

theorem strip_power_prefix (rigid : H1)
    {M L u : ℕ} (hm : M % 12 = 5)
    (hn : (∏ i ∈ range (L + 1), Λ (firstKindTerm (6 * M * u + (5 * M - 3) / 2) i)) ≠ 0) :
    ∀ i < L, (firstKindTerm (M * (12 * u + 4 + 1) - 2) i).Prime := by
  have hpow (i : ℕ) (hi : i < L + 1) :=
    vonMangoldt_ne_zero_iff.mp (prod_ne_zero_iff.mp hn i (mem_range.mpr hi))
  intro i hi
  rw [← remove_predecessor hm]
  obtain ⟨h2, h3⟩ := prefix_residues hm u i
  exact rigid _ h2 h3 (hpow i (by omega)) (hpow (i+1) (by omega))

/-- A Fermat test suffices at a safe-prime step when 3 is excluded.
Each prime factor r has ord_r(4) = q and hence is larger than half of p. -/
theorem next_safe {p q : ℕ} (hq : q.Prime) (he : p = 2 * q + 1) (h3 : p % 3 = 2)
    (hf : (4 : ZMod p) ^ q = 1) : p.Prime := by
  have hq2 := hq.two_le
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : p ≠ 1)
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hm : 4 ^ q ≡ 1 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (4 ^ q) 1 p).mp (by simpa using hf)
  have hpow : (4 : ZMod r) ^ q = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (4 ^ q) 1 r).mpr (hm.of_dvd hd)
  have hn : (4 : ZMod r) ≠ 1 := by
    intro h
    have hrd : r ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp
      ((ZMod.natCast_eq_natCast_iff 1 4 r).mp (by simpa using h.symm))
    have hr3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hrd).resolve_left hr.ne_one
    subst r
    omega
  have h0 : (4 : ZMod r) ≠ 0 := by
    intro h
    simp [h, hq.ne_zero] at hpow
  have hord : orderOf (4 : ZMod r) = q := orderOf_eq_prime hpow hn
  have hdq : q ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h0
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hdq
  obtain ⟨k, hk⟩ := hd
  have hk1 : k = 1 := by
    by_contra hn
    have h2 : 2 ≤ k := by
      have : k ≠ 0 := by intro hz; rw [hz, mul_zero] at hk; omega
      omega
    have := Nat.mul_le_mul_left r h2
    omega
  rwa [hk, hk1, mul_one]

set_option maxHeartbeats 1800000 in
theorem predecessor_prime : Nat.Prime 4533457246889 := by
  apply lucas_primality _ 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 4533457246889 - 1 = 2 ^ 3 * 41737 * 13577453 by decide] at hd
  have hcases : q = 2 ∨ q = 41737 ∨ q = 13577453 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact .inl (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)
      · exact .inr (.inl (((Nat.dvd_prime (by norm_num : Nat.Prime 41737)).mp h).resolve_left hq.ne_one))
    · exact .inr (.inr (((Nat.dvd_prime (by norm_num : Nat.Prime 13577453)).mp h).resolve_left hq.ne_one))
  rcases hcases with rfl | rfl | rfl <;> reduce_mod_char <;> decide

/- The value u = 2939985244 gives a prime predecessor and eight prime
terms of the original progression. Only modular powers are evaluated. -/
set_option maxHeartbeats 2400000 in
theorem eight_witness :
    ∀ i < 2 ^ 3,
      (firstKindTerm ((2 ^ (2 ^ 3) + 1) * (35279822932 + 1) - 2) i).Prime := by
  have h0 := predecessor_prime
  have h1 : Nat.Prime 9066914493779 :=
    next_safe h0 (by decide) (by decide) (by reduce_mod_char)
  have h2 : Nat.Prime 18133828987559 :=
    next_safe h1 (by decide) (by decide) (by reduce_mod_char)
  have h3 : Nat.Prime 36267657975119 :=
    next_safe h2 (by decide) (by decide) (by reduce_mod_char)
  have h4 : Nat.Prime 72535315950239 :=
    next_safe h3 (by decide) (by decide) (by reduce_mod_char)
  have h5 : Nat.Prime 145070631900479 :=
    next_safe h4 (by decide) (by decide) (by reduce_mod_char)
  have h6 : Nat.Prime 290141263800959 :=
    next_safe h5 (by decide) (by decide) (by reduce_mod_char)
  have h7 : Nat.Prime 580282527601919 :=
    next_safe h6 (by decide) (by decide) (by reduce_mod_char)
  have h8 : Nat.Prime 1160565055203839 :=
    next_safe h7 (by decide) (by decide) (by reduce_mod_char)
  intro i hi
  norm_num at hi
  interval_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- The term after the nine displayed primes is a proper multiple of 257. -/
theorem exact_nine : IsFirstKindChainOfLength 4533457246889 9 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact predecessor_prime
    | succ i =>
      rw [add_comm i, ← firstKindTerm_shift]
      exact eight_witness i (by omega)
  · change ¬ (firstKindTerm 4533457246889 (1 + 8)).Prime
    rw [← firstKindTerm_shift]
    exact firstKindTerm_fermat_endpoint_not_prime 8 35279822932 (by decide) (by decide)

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H1 := by
  intro rigid joint R
  by_cases hR : R ≤ 3
  · exact ⟨3, hR, fun _ => ⟨35279822932, by decide, eight_witness⟩⟩
  obtain ⟨r, hr, hc⟩ := joint R (by omega)
  refine ⟨r, hr, fun adm => ?_⟩
  have hm := fermat_mod_twelve r (by omega)
  obtain ⟨u, hu⟩ := hc (prime_in_each_position hm adm)
  exact ⟨12 * u + 4, by omega, strip_power_prefix rigid hm hu⟩

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R1
