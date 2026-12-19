import OMAReductions.R_oeis_a216539_R1_H2_R1

/-!
The bounded step of reduction #153007 for Alex Ratushnyak’s OEIS A216539.
A composite below 257² has a factor at most 256. For a prime endpoint we
search for the two earlier primes at distances 6t and 12t, with 1 ≤ t ≤ 93.
-/

namespace PrimeProgressions

private def isPrime (n : ℕ) : Bool :=
  if n ≤ 256 then decide n.Prime else n.gcd (Nat.factorial 256) == 1

private theorem isPrime_spec {n : ℕ} (hn : n ≤ 65536) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split
  · exact decide_eq_true_iff
  · rename_i large
    rw [beq_iff_eq]
    change n.Coprime (Nat.factorial 256) ↔ n.Prime
    refine ⟨fun cop => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    by_contra h
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp cop
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) h
    have := Nat.pow_le_pow_left (by omega : 257 ≤ n.minFac) 2
    omega

private def check (p : ℕ) : Bool :=
  decide (p ≤ 37) || !isPrime p || (List.range 93).any fun i =>
    let d := 6 * (i + 1)
    isPrime (p - d) && isPrime (p - 2*d)

set_option maxRecDepth 4096 in
private theorem checked :
    (List.range 128).all (fun b => (List.range 256).all fun r =>
      check (2 * (256 * b + r) + 1)) = true := by decide +kernel

theorem complete : OMA.R_oeis_a216539_R1_H2_R1.H1 := by
  intro p lo hi hp
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hb := List.all_eq_true.mp checked (k / 256) (List.mem_range.mpr (by omega))
  have hw := List.all_eq_true.mp hb (k % 256) (List.mem_range.mpr (by omega))
  rw [show 2 * (256 * (k / 256) + k % 256) + 1 = p by omega] at hw
  simp only [check, Nat.not_le.mpr lo, decide_false, (isPrime_spec hi).mpr hp,
    Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at hw
  obtain ⟨i, _, hm, hq⟩ := hw
  let d := 6 * (i + 1)
  have mid : (p - d).Prime := (isPrime_spec (by omega)).mp hm
  have first : (p - 2*d).Prime := (isPrime_spec (by omega)).mp hq
  have positive := first.two_le
  apply OMA.R_oeis_a216539_R1_H2_R1.make_ap hp first (d := d)
  · rwa [show p - 2*d + d = p - d by omega]
  · dsimp [d]; omega
  · omega

end PrimeProgressions

theorem OMA.solution : OMA.R_oeis_a216539_R1_H2_R1.H1 := PrimeProgressions.complete
