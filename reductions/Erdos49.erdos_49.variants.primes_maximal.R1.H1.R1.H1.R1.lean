import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1

/-! Reduce the dyadic record count to a bound on the size of the prime layers
and a lower bound on how many layer elements contain a blocking prime. -/

-- Credit: @vinchinzu
namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1

private theorem twice_totient {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hodd : Odd p) :
    2 * (2 ^ k * p).totient = 2 ^ k * (p - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hcop := (Nat.coprime_pow_left_iff (by omega : 0 < j.succ) 2 p).2 hodd.coprime_two_left
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime hp]
  simp only [Nat.reduceSub, mul_one, pow_succ']
  ac_rfl

private theorem blocked {N k p d q : ℕ} (hk : k ∈ Finset.Icc 1 N)
    (hp : p ∈ (N / 2 ^ k).primesLE.erase 2) (hd : d ∈ Finset.Ico 1 k)
    (hq : q ∈ (2 ^ d * p).primesLE)
    (hlo : 2 ^ d * (p - 1) < q) (hhi : q < 2 ^ d * p) :
    ∃ l ∈ Finset.Icc 1 N, ∃ r ∈ (N / 2 ^ l).primesLE.erase 2,
      2 ^ l * r < 2 ^ k * p ∧ (2 ^ k * p).totient ≤ (2 ^ l * r).totient := by
  obtain ⟨hd1, hdk⟩ := Finset.mem_Ico.mp hd
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpN, hprime⟩ := Nat.mem_primesLE.mp hp
  have hqprime := (Nat.mem_primesLE.mp hq).2
  let l := k - d
  have hl : 0 < l := Nat.sub_pos_of_lt hdk
  have he : k = l + d := by dsimp [l]; omega
  have hpow : (2 : ℕ) ^ k = 2 ^ l * 2 ^ d := by rw [← pow_add, ← he]
  have hidx : 2 ^ l * q < 2 ^ k * p := by
    rw [hpow, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos _)
  have hN : 2 ^ k * p ≤ N := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hpN
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have hq2 : q ≠ 2 := by
    have := Nat.le_mul_of_pos_left (p - 1) (Nat.two_pow_pos d)
    omega
  refine ⟨l, Finset.mem_Icc.mpr ⟨hl, (Nat.sub_le _ _).trans hkN⟩, q,
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primesLE.mpr ⟨?_, hqprime⟩⟩, hidx, ?_⟩
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    simpa only [Nat.mul_comm] using hidx.le.trans hN
  · have h := Nat.mul_le_mul_left (2 ^ l) (show 2 ^ d * (p - 1) ≤ q - 1 by omega)
    rw [← mul_assoc, ← hpow, ← twice_totient hk1 hprime (hprime.odd_of_ne_two hne),
      ← twice_totient hl hqprime (hqprime.odd_of_ne_two hq2)] at h
    omega

-- Count all layers before imposing the record condition.
def H1 : Prop :=
  ∀ N ≥ 2, (∑ k ∈ Finset.Icc 1 N, ((N / 2 ^ k).primesLE.erase 2).card) + 1 ≤
    Nat.primeCounting N + (6 * N / (N.log2 + 1) ^ 2 - 4)

-- Count each obstructed pair (k,p) once, even if several intervals contain primes.
def H2 : Prop :=
  ∀ N ≥ 2,
    let layers := (Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2
    6 * N / (N.log2 + 1) ^ 2 - 4 ≤ (layers.filter fun a =>
      ∃ d ∈ Finset.Ico 1 a.1, ∃ q ∈ (2 ^ d * a.2).primesLE,
        2 ^ d * (a.2 - 1) < q ∧ q < 2 ^ d * a.2).card

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1.H1 := by
  intro h₁ h₂ N hN
  let L := (Finset.Icc 1 N).sigma fun k => (N / 2 ^ k).primesLE.erase 2
  let val := fun a : (Σ _ : ℕ, ℕ) => 2 ^ a.1 * a.2
  let B := L.filter fun a => ∃ d ∈ Finset.Ico 1 a.1, ∃ q ∈ (2 ^ d * a.2).primesLE,
    2 ^ d * (a.2 - 1) < q ∧ q < 2 ^ d * a.2
  let D := L.image val
  let R := D.filter fun x => ∀ y ∈ D, y < x → y.totient < x.totient
  change R.card + 1 ≤ _
  have hsub : R ⊆ (L \ B).image val := by
    intro x hx
    obtain ⟨hxD, hrec⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨k,p⟩, hmem, rfl⟩ := Finset.mem_image.mp hxD
    refine Finset.mem_image.mpr ⟨⟨k,p⟩, Finset.mem_sdiff.mpr ⟨hmem, ?_⟩, rfl⟩
    intro hb
    obtain ⟨_, d, hd, q, hq, hlo, hhi⟩ := Finset.mem_filter.mp hb
    obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hmem
    obtain ⟨l, hl, r, hr, hlt, hφ⟩ := blocked hk hp hd hq hlo hhi
    have hy : val ⟨l,r⟩ ∈ D :=
      Finset.mem_image.mpr ⟨⟨l,r⟩, Finset.mem_sigma.mpr ⟨hl,hr⟩, rfl⟩
    exact (hrec _ hy hlt).not_ge hφ
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpart := Finset.card_sdiff_add_card_eq_card (show B ⊆ L from Finset.filter_subset ..)
  have htotal : L.card + 1 ≤ N.primeCounting + (6 * N / (N.log2 + 1) ^ 2 - 4) := by
    simpa only [L, Finset.card_sigma] using h₁ N hN
  have hlower : 6 * N / (N.log2 + 1) ^ 2 - 4 ≤ B.card := h₂ N hN
  omega

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1
