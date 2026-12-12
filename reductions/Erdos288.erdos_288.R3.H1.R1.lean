import OMAReductions.R_Erdos288_erdos_288_R3

/-!
# A prime residue for the singleton case of Erdős 288

For large b the left endpoint is at most 5b/12. A prime p in (5b/12,b]
therefore occurs either alone or with 2p among the multiples of p in the
block. Clearing just these terms and 1/c gives
  3c ≡ -3p (mod p²)  if b < 2p,
  3c ≡ -2p (mod p²)  otherwise.

Write P for the product of these primes. Fermat's little theorem gives an
explicit sum A representing -3c modulo P². Its distance up to the next
multiple of P² is at most three times lcm(1,...,b). The two hypotheses
compare this upper bound with a lower bound computed from the primes alone.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H1_R1

open Finset

/-- Prime product estimate. By the prime number theorem the logarithms of
the two sides divided by b tend to 1 + log(2)/6 and 7/6 respectively. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    let S := (Icc 1 b).filter (fun p : ℕ => p.Prime ∧ 5 * b < 12 * p)
    2 ^ (b / 6) * (3 * (Icc 1 b).lcm id) < (∏ p ∈ S, p) ^ 2

/-- A one-sided gap estimate for a single explicit residue per endpoint.
The only inputs to the residue are the primes in (5b/12,b] and their
position relative to b/2. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    let S := (Icc 1 b).filter (fun p : ℕ => p.Prime ∧ 5 * b < 12 * p)
    let M := (∏ p ∈ S, p) ^ 2
    let A := ∑ p ∈ S, (if b < 2 * p then 3 else 2) *
      (p * (∏ q ∈ S.erase p, q) ^ (p - 1))
    M ≤ 2 ^ (b / 6) * (M - A % M)

/-- Bound the first a terms using the parent's estimate, then use 1/(2a)
for each remaining term. -/
lemma start_bound {a b c N : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hbc : b < c) (hb : 100 ≤ b)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = N) :
    12 * a ≤ 5 * b := by
  by_contra! h
  have hsplit : Icc a b = Icc a (2 * a - 1) ∪ Icc (2 * a) b := by
    ext x
    simp only [mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc a (2 * a - 1)) (Icc (2 * a) b) := by
    rw [disjoint_left]
    intro x hx hy
    rw [mem_Icc] at hx hy
    omega
  have hfirst := Erdos288.sum_range_inv_le a ha a (by omega)
  have hlen : 2 * a - 1 + 1 - a = a := by omega
  have htail := H_le (2 * a) b (by omega) hab
  have hpos := H_pos' a b ha (by omega)
  have hc : 0 < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
  have hn : 0 < (N : ℚ) := by rw [← hs]; positivity
  have hn' : 1 ≤ (N : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < N by exact_mod_cast hn)
  rw [hsplit, sum_union hd, Erdos288.H_eq_sum_range, hlen] at hs
  have haq : 40 ≤ (a : ℚ) := by exact_mod_cast (show 40 ≤ a by omega)
  have hap : 0 < (a : ℚ) := by linarith
  have hrem : 5 * ((b - 2 * a + 1 : ℕ) : ℚ) ≤ 2 * a + 5 := by
    exact_mod_cast (show 5 * (b - 2 * a + 1) ≤ 2 * a + 5 by omega)
  have hcinv : (c : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ :=
    inv_anti₀ hap (by exact_mod_cast (show a ≤ c by omega))
  push_cast only [Nat.cast_mul, Nat.cast_ofNat] at htail
  have hlt : (a : ℚ) / a - a * ((a : ℚ) - 1) / (4 * (a : ℚ) ^ 2) +
      ((b - 2 * a + 1 : ℕ) : ℚ) / (2 * a) + (a : ℚ)⁻¹ < 1 := by
    field_simp
    linarith
  linarith

lemma den_bound {a b : ℕ} (ha : 1 ≤ a) :
    (∑ x ∈ Icc a b, (x : ℚ)⁻¹).den ≤ (Icc 1 b).lcm id := by
  apply Nat.le_of_dvd
  · apply Nat.pos_of_ne_zero
    exact lcm_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1
  apply (Finset.Rat.den_sum_dvd_lcm_den _ _).trans
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hax, hxb⟩ := mem_Icc.mp hx
  rw [Rat.inv_natCast_den, if_neg (show x ≠ 0 by omega)]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨ha.trans hax, hxb⟩)

/-- If the part containing all multiples of p is p-integral, clearing
its denominator first forces p ∣ c and then yields a congruence modulo p². -/
lemma square_of_integral {p c w : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (q : ℚ) (hi : ¬ p ∣ q.den)
    (he : q * ((w * p * c : ℕ) : ℚ) = ((3 * c + w * p : ℕ) : ℚ)) :
    p ^ 2 ∣ 3 * c + w * p := by
  have he' : q.num * ((w * p * c : ℕ) : ℤ) =
      ((3 * c + w * p : ℕ) : ℤ) * q.den := by
    have hq : (q.num : ℚ) * ((w * p * c : ℕ) : ℚ) =
        ((3 * c + w * p : ℕ) : ℚ) * q.den := by
      rw [← Rat.mul_den_eq_num, mul_right_comm, he]
    exact_mod_cast hq
  have hd : ∀ d : ℕ, d ∣ w * p * c → d.Coprime q.den → d ∣ 3 * c + w * p := by
    intro d hd hcop
    apply hcop.dvd_of_dvd_mul_right
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, ← he']
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  have hcop := hp.coprime_iff_not_dvd.mpr hi
  have hwp : p ∣ w * p := dvd_mul_left _ _
  have hpc : p ∣ c := by
    have h3c : p ∣ 3 * c := (Nat.dvd_add_iff_left hwp).mpr
      (hd p (dvd_mul_of_dvd_left hwp c) hcop)
    exact (hp.dvd_mul.mp h3c).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  exact hd _ (by rw [sq]; exact Nat.mul_dvd_mul hwp hpc) (hcop.pow_left 2)

open Erdos288.NL5

lemma local_residue {a b c N p : ℕ} (ha : 1 ≤ a) (hbc : b < c)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = N)
    (hp : p.Prime) (hp3 : 3 < p) (hap : a ≤ p) (hpb : p ≤ b) (hb : b < 3 * p) :
    p ^ 2 ∣ 3 * c + (if b < 2 * p then 3 else 2) * p := by
  have hpm : p ∈ Icc a b := mem_Icc.mpr ⟨hap, hpb⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have only_two : ∀ z ∈ (Icc a b).erase p, p ∣ z → z = 2 * p := by
    intro z hz hdz
    obtain ⟨hne, hz⟩ := mem_erase.mp hz
    obtain ⟨haz, hzb⟩ := mem_Icc.mp hz
    obtain ⟨k, rfl⟩ := hdz
    have hk : k < 3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      omega
    interval_cases k <;> simp_all only [mul_zero, mul_one, mul_comm p 2] <;> omega
  rw [H_split hpm] at hs
  split_ifs with h
  · have hi := PI_sum hp ((Icc a b).erase p) (by
      intro z hz hz'
      have := only_two z hz hz'
      have := (mem_Icc.mp (mem_of_mem_erase hz)).2
      omega)
    apply square_of_integral hp hp3 _ (PI_sub hp (PI_nat hp N) hi)
    rw [← hs]
    push_cast
    field_simp
    ring
  · have h2 : 2 * p ∈ (Icc a b).erase p :=
      mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hi := PI_sum hp (((Icc a b).erase p).erase (2 * p)) (by
      intro z hz hz'
      exact ne_of_mem_erase hz (only_two z (mem_of_mem_erase hz) hz'))
    rw [← add_sum_erase _ (fun x : ℕ => (x : ℚ)⁻¹) h2] at hs
    apply square_of_integral hp hp3 _ (PI_sub hp (PI_nat hp N) hi)
    rw [← hs]
    push_cast
    field_simp
    ring

/-- Combine the congruences. At p the p-th summand is w(p) p modulo p²,
and every other summand is divisible by p². -/
lemma combine_residues (S : Finset ℕ) (w : ℕ → ℕ) (x : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p) (hx : ∀ p ∈ S, p ^ 2 ∣ x + w p * p) :
    (∏ p ∈ S, p) ^ 2 ∣ x + ∑ p ∈ S, w p * (p * (∏ q ∈ S.erase p, q) ^ (p - 1)) := by
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p ^ 2)) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne).pow 2 2
  rw [← Finset.prod_pow, ← Finset.lcm_eq_prod hpair]
  apply Finset.lcm_dvd
  intro p hp
  have hcop : (∏ q ∈ S.erase p, q).Coprime p := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    exact (Nat.coprime_primes (hS q (mem_of_mem_erase hq)).1 (hS p hp).1).mpr
      (ne_of_mem_erase hq)
  have hcong := (Nat.ModEq.pow_card_sub_one_eq_one (hS p hp).1 hcop).mul_left' p
  rw [mul_one, ← sq] at hcong
  rw [← add_sum_erase _ _ hp, ← add_assoc]
  apply dvd_add
  · exact (((hcong.mul_left (w p)).add_left x).dvd_iff dvd_rfl).mpr (hx p hp)
  · apply Finset.dvd_sum
    intro q hq
    have hdiv : p ∣ ∏ r ∈ S.erase q, r :=
      dvd_prod_of_mem (fun r : ℕ => r) (mem_erase.mpr ⟨(ne_of_mem_erase hq).symm, hp⟩)
    have hq3 := (hS q (mem_of_mem_erase hq)).2
    have hpow := (pow_dvd_pow_of_dvd hdiv 2).trans (pow_dvd_pow _ (show 2 ≤ q - 1 by omega))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpow q) _

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3.H1 := by
  rintro ⟨B, hB⟩ ⟨K, hK⟩
  refine ⟨max 100 (max B K), ?_⟩
  intro a b c N ha hab hbc hden hs
  by_contra! hbig
  have hb : 100 ≤ b := by omega
  have hstart := start_bound ha hab hbc hb hs
  let S := (Icc 1 b).filter (fun p : ℕ => p.Prime ∧ 5 * b < 12 * p)
  let w := fun p : ℕ => if b < 2 * p then 3 else 2
  let M := (∏ p ∈ S, p) ^ 2
  let A := ∑ p ∈ S, w p * (p * (∏ q ∈ S.erase p, q) ^ (p - 1))
  have hdiv : M ∣ 3 * c + A := by
    apply combine_residues S w (3 * c)
    · intro p hp
      obtain ⟨_, hprime, hsize⟩ := mem_filter.mp hp
      exact ⟨hprime, by omega⟩
    · intro p hp
      obtain ⟨hmem, hprime, hsize⟩ := mem_filter.mp hp
      exact local_residue ha hbc hs hprime (by omega) (by omega)
        (mem_Icc.mp hmem).2 (by omega)
  have hmod : M ∣ 3 * c + A % M :=
    (((Nat.mod_modEq A M).add_left (3 * c)).dvd_iff dvd_rfl).mpr hdiv
  have hle := Nat.le_of_dvd (show 0 < 3 * c + A % M by omega) hmod
  have hc : c ≤ (Icc 1 b).lcm id := hden.trans_le (den_bound ha)
  have hgap : M - A % M ≤ 3 * (Icc 1 b).lcm id := by omega
  exact (hB b (by omega)).not_ge
    (le_trans (hK b (by omega)) (Nat.mul_le_mul_left (2 ^ (b / 6)) hgap))

end OMA.R_Erdos288_erdos_288_R3_H1_R1
