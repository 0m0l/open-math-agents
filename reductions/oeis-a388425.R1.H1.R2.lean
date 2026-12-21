import OMAReductions.R_oeis_a388425_R1

-- Reduction oeis-a388425.R1.H1.R2 of step oeis-a388425.R1.H1
-- Credit: @MBimrose
-- Uses reductions/oeis-a388425.R1.lean (lefttosolve main), specifically periodic_digit_count and least_shifted_count.

/-!
Step H1 asks for a certificate `(k,q,s)` with `q*s+1 = 3^k`, `3 ∤ q`, and
`#{i ≤ q : i*s ∈ words k} = 2*(4t+1)`, for every `t`.

H2 below is the whole sub-family `t = 2^j`; it is PROVED OUTRIGHT in this file:
with `a = j+3`, `q = 3^a+1`, `s = 3^a-1`, `k = 2a` we have `q*s+1 = 3^(2a)`,
`3 ∤ q` (`three_not_dvd`), and the merged `periodic_digit_count` together with
`least_shifted_count` gives count `= A368558 (3^a+1) = 2^a+2 = 2*(4*2^j+1)`.

So `main` uses only the residual `H1`: the same statement for the `t` that are NOT
powers of two, i.e. H1 with infinitely many indices removed (strictly weaker than H1).
-/

namespace OMA.R_oeis_a388425_R1_H1_R2

open OMA.S_oeis_a388425

/-- Residual of H1: certificates for the `4t+1` with `t` not a power of two. -/
def H1 : Prop :=
  (let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
   ∀ t : ℕ, (∀ j : ℕ, t ≠ 2^j) → ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧
     (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k))
       (Finset.range (q+1))).card = 2*(4*t+1))

/-- The power-of-two sub-family `t = 2^j` of H1 (proved below, `H2_proof`). -/
def H2 : Prop :=
  (let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
   ∀ j : ℕ, ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧
     (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k))
       (Finset.range (q+1))).card = 2*(4*(2^j)+1))

/-- `3` does not divide `3^a + 1`. -/
theorem three_not_dvd (a : ℕ) : ¬ 3 ∣ 3^a + 1 := by
  intro h
  cases a with
  | zero => norm_num at h
  | succ k =>
    have hz : (3^(k+1) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    have hp : 3^(k+1) % 3 = 0 := by rw [pow_succ]; omega
    rw [Nat.add_mod, hp, Nat.zero_add] at hz
    omega

/-- `(3^a+1)*(3^a-1)+1 = 3^(2a)`. -/
theorem key_arith (a : ℕ) : (3^a+1)*(3^a-1)+1 = 3^(2*a) := by
  have h1 : 1 ≤ (3:ℕ)^a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hpow : (3:ℕ)^(2*a) = 3^a * 3^a := by rw [mul_comm 2 a, pow_mul, pow_two]
  obtain ⟨m, hm⟩ : ∃ m, (3:ℕ)^a = m + 1 := ⟨3^a - 1, by omega⟩
  have hsub : (3:ℕ)^a - 1 = m := by omega
  rw [hpow, hsub, hm]
  ring

/-- The power-of-two family is proved outright. -/
theorem H2_proof : H2 := by
  intro j
  have ha : 2 ≤ j + 3 := by omega
  have hk : 0 < 2*(j+3) := by omega
  have hq : 0 < (3:ℕ)^(j+3) + 1 := by positivity
  have hkey : ((3:ℕ)^(j+3)+1)*((3:ℕ)^(j+3)-1)+1 = 3^(2*(j+3)) := key_arith (j+3)
  refine ⟨2*(j+3), (3:ℕ)^(j+3)+1, (3:ℕ)^(j+3)-1, hk, hq, three_not_dvd (j+3), hkey, ?_⟩
  rw [← ParallelA388425.periodic_digit_count (2*(j+3)) ((3:ℕ)^(j+3)+1) ((3:ℕ)^(j+3)-1) hk hq hkey]
  rw [(ParallelA388425.least_shifted_count (j+3) ha).1]
  have h3 : (2:ℕ)^(j+3) = 2^j * 8 := by rw [pow_add]; norm_num
  rw [h3]
  ring

/-- The reduction: the residual `H1` plus the (proved) `H2` give step H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a388425_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t
  by_cases hy : ∃ j : ℕ, t = 2^j
  · obtain ⟨j, rfl⟩ := hy
    exact h2 j
  · exact h1 t (fun j h => hy ⟨j, h⟩)

end OMA.R_oeis_a388425_R1_H1_R2
