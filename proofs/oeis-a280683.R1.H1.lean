import OMAReductions.R_oeis_a280683_R1

-- Step oeis-a280683.R1.H1: hypothesis H1 of reduction oeis-a280683.R1
-- Credit: @mkahugu (bitmask plus chunked kernel `decide` pattern reused from @mkahugu's earlier proofs)
-- H1 := ∀ n : ℕ, 82 < n → n ≤ 3000 → 0 < count n
-- Method: `S` is a bitmask; every set bit m ≤ 3000 is certified a squarefree semiprime by trial division (factor p < 55,
-- p and m / p prime, p < m / p). For each n in (82, 3000] a kernel search over a < 95 finds a ≤ n with bits a and n - a set; that a
-- lies in the filtered Finset defining `count n`, so its card is positive.

namespace OMA.A280683H1

open OMA.S_oeis_a280683

/-- Trial-division primality test, sound for `k < 3025` (any composite there has a prime factor below 55). -/
def primeB (k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (k < 3025) && (List.range 55).all fun d => decide (d < 2) || decide (k < d * d) || decide (k % d ≠ 0)

theorem primeB_sound {k : ℕ} (h : primeB k = true) : k.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  have h55 : k.minFac < 55 := by
    by_contra h0
    have : 55 * 55 ≤ k.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k)
  have hs : ¬ k < k.minFac * k.minFac := Nat.not_lt.mpr (by rwa [sq] at hm)
  have h2' := hmp.two_le
  have hx := h4 _ h55
  simp only [hd, hs, or_false] at hx
  omega

/-- `m = p * (m / p)` for some `p < 55` with `p < m / p` and both factors prime. -/
def spB (m : ℕ) : Bool :=
  (List.range 55).any fun p => m % p == 0 && primeB p && primeB (m / p) && decide (p < m / p)

theorem spB_sound {m : ℕ} (h : spB m = true) : IsSquarefreeSemiprime m := by
  simp only [spB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨p, -, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨p, m / p, primeB_sound h2, primeB_sound h3, by omega, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm⟩


def c0 : ℕ := 0xc8a088604e26022ca240c0a6400a0c488006a08c86a22c08c84a2602480a620c8ec2a284a84082000e24c0480020a4a820648682c6a0c0ac8262222642a40468e0200842a8884e84620824480428c2ca8422ec8880440a48628028042ee26e040a860042c806e0620cc88400e8e42422468840ce0460c440
def c1 : ℕ := 0x882482e80c040206280ae8206a4088aa0028426e24820888c0668c800aa0c28024ca4e8280c4000804a202422a080426828426286200406226224002600006882e22aac808482cae8a22046a040860640288e2a08a440c0848acc8a40242a0a42a6ea0428c80284006a2080a80ce20080408c84a22486020
def c2 : ℕ := 0x402c8cc062808884a880400a082806a00c80e00e00022000020020206a0e40a880c86c8428662acac402022000ea28268a8a84a0e4a2480e2c082084088400420e82004082caa80e400828808086226004a80e80428ca4e268a0a8280400cca002e480006284480aa642842c00200482e202caa402ea428a
def c3 : ℕ := 0x4a8ca6606480a860aa0a4284686022

/-- Bitmask of the squarefree semiprimes up to 3000 (only soundness of set bits is used, via `okS`). -/
def S : ℕ := c0 ||| (c1 <<< 960) ||| (c2 <<< 1920) ||| (c3 <<< 2880)

def okS (lo len : ℕ) : Bool := (List.range' lo len).all fun m => !(S.testBit m) || spB m

def okN (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun n => (List.range 95).any fun a => decide (a ≤ n) && S.testBit a && S.testBit (n - a)

theorem of_all {f : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all f = true) :
    ∀ m, lo ≤ m → m < lo + len → f m = true := by
  intro m h1 h2
  rw [List.all_eq_true] at h
  exact h m (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem s0 : okS 0 1001 = true := by decide +kernel
theorem s1 : okS 1001 1000 = true := by decide +kernel
theorem s2 : okS 2001 1000 = true := by decide +kernel
theorem n0 : okN 83 417 = true := by decide +kernel
theorem n1 : okN 500 417 = true := by decide +kernel
theorem n2 : okN 917 417 = true := by decide +kernel
theorem n3 : okN 1334 417 = true := by decide +kernel
theorem n4 : okN 1751 417 = true := by decide +kernel
theorem n5 : okN 2168 417 = true := by decide +kernel
theorem n6 : okN 2585 416 = true := by decide +kernel

theorem S_sound (m : ℕ) (hm : m ≤ 3000) (hb : S.testBit m = true) : IsSquarefreeSemiprime m := by
  have key : (!(S.testBit m) || spB m) = true := by
    have hc : (0 ≤ m ∧ m < 1001) ∨
        (1001 ≤ m ∧ m < 2001) ∨
        (2001 ≤ m ∧ m < 3001) := by omega
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact of_all s0 m h h'
    · exact of_all s1 m h h'
    · exact of_all s2 m h h'
  rw [hb] at key
  exact spB_sound (by simpa using key)

theorem witness (n : ℕ) (h1 : 82 < n) (h2 : n ≤ 3000) :
    ((List.range 95).any fun a => decide (a ≤ n) && S.testBit a && S.testBit (n - a)) = true := by
  have hc : (83 ≤ n ∧ n < 500) ∨
      (500 ≤ n ∧ n < 917) ∨
      (917 ≤ n ∧ n < 1334) ∨
      (1334 ≤ n ∧ n < 1751) ∨
      (1751 ≤ n ∧ n < 2168) ∨
      (2168 ≤ n ∧ n < 2585) ∨
      (2585 ≤ n ∧ n < 3001) := by omega
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact of_all n0 n h h'
  · exact of_all n1 n h h'
  · exact of_all n2 n h h'
  · exact of_all n3 n h h'
  · exact of_all n4 n h h'
  · exact of_all n5 n h h'
  · exact of_all n6 n h h'

end OMA.A280683H1

theorem OMA.solution : OMA.R_oeis_a280683_R1.H1 := by
  intro n h1 h2
  have hw := OMA.A280683H1.witness n h1 h2
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨a, -, ⟨ha, hb1⟩, hb2⟩ := hw
  unfold OMA.S_oeis_a280683.count
  classical
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    OMA.A280683H1.S_sound a (by omega) hb1, OMA.A280683H1.S_sound (n - a) (by omega) hb2⟩⟩
