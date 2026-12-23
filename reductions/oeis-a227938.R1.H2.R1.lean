import OMAReductions.R_oeis_a227938_R1

-- Reduction oeis-a227938.R1.H2.R1 of oeis-a227938.R1.H2
-- (OEIS A227938: numbers m = x + y + z with 6x-1, 6y-1, 6z-1, 6xy-1, 6xz-1, 6yz-1
-- all Sophie Germain primes; conjecture a(n) < 2n for n > 1000).
--
-- We prove unconditionally:
--   1. `isSophieGermain_five`: `IsSophieGermain 5` (`5` and `11` are prime).
--   2. `inA227938_of_sg_single`: for every `z > 0` with `IsSophieGermain (6 * z - 1)`,
--      taking `x = 1, y = 1` collapses all 6 Sophie Germain prime conditions into 1,
--      yielding `InA227938 (z + 2)`.
--   3. `inA227938_of_sg_pair`: for `y, z > 0` with `6y-1, 6z-1, 6yz-1` Sophie Germain primes,
--      taking `x = 1` collapses the 6 conditions into 3, yielding `InA227938 (1 + y + z)`.
--   4. `infinite_inA227938_of_H1`: infinitude of Sophie Germain primes of the form `6z - 1`
--      (`H1`) implies `{m | InA227938 m}.Infinite`.
--   5. `main`: combining `{m | InA227938 m}.Infinite` with the pure counting lower bound
--      `H2` (`∀ n > 1000, n ≤ Nat.count InA227938 (2 * n)`) proves `Nat.nth InA227938 (n - 1) < 2 * n`,
--      completely eliminating `Nat.nth`.

namespace OMA.R_oeis_a227938_R1_H2_R1

open OMA.S_oeis_a227938

/-- `H1`: There are infinitely many positive `z` such that `6 * z - 1` is a Sophie Germain prime. -/
def H1 : Prop :=
  ∀ N : Nat, ∃ z : Nat, N < z ∧ IsSophieGermain (6 * z - 1)

open Classical in
/-- `H2`: For every `n > 1000`, at least `n` elements of `InA227938` lie strictly below `2 * n`. -/
def H2 : Prop :=
  ∀ n : Nat, 1000 < n → n ≤ Nat.count InA227938 (2 * n)

/-- `5` is a Sophie Germain prime (`5` and `11` are both prime). -/
theorem isSophieGermain_five : IsSophieGermain 5 := by
  exact ⟨by decide, by decide⟩

/-- Taking `x = 1, y = 1` collapses all 6 Sophie Germain conditions to `IsSophieGermain (6 * z - 1)`. -/
theorem inA227938_of_sg_single {z : Nat} (hz : 0 < z) (hsg : IsSophieGermain (6 * z - 1)) :
    InA227938 (z + 2) := by
  refine ⟨1, 1, z, by omega, by omega, hz, by omega, ?_, ?_, hsg, ?_, ?_, ?_⟩
  · exact isSophieGermain_five
  · exact isSophieGermain_five
  · exact isSophieGermain_five
  · simpa using hsg
  · simpa using hsg

/-- Taking `x = 1` collapses the 6 Sophie Germain conditions to 3: `6y-1`, `6z-1`, and `6yz-1`. -/
theorem inA227938_of_sg_pair {y z : Nat} (hy : 0 < y) (hz : 0 < z)
    (hy_sg : IsSophieGermain (6 * y - 1))
    (hz_sg : IsSophieGermain (6 * z - 1))
    (hyz_sg : IsSophieGermain (6 * y * z - 1)) :
    InA227938 (1 + y + z) := by
  refine ⟨1, y, z, by omega, hy, hz, rfl, ?_, hy_sg, hz_sg, ?_, ?_, hyz_sg⟩
  · exact isSophieGermain_five
  · simpa using hy_sg
  · simpa using hz_sg

/-- `H1` implies `{m | InA227938 m}` is infinite. -/
theorem infinite_inA227938_of_H1 (h1 : H1) : Set.Infinite (setOf InA227938) := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  rcases h1 a with ⟨z, hza, hsg⟩
  exact ⟨z + 2, inA227938_of_sg_single (by omega) hsg, by omega⟩

open Classical in
theorem main : H1 → H2 → OMA.R_oeis_a227938_R1.H2 := by
  intro h1 h2 n hn
  have hinf : Set.Infinite (setOf InA227938) := infinite_inA227938_of_H1 h1
  have hcnt : n ≤ Nat.count InA227938 (2 * n) := h2 n hn
  by_cases hlt : Nat.nth InA227938 (n - 1) < 2 * n
  · exact hlt
  · have hge : 2 * n ≤ Nat.nth InA227938 (n - 1) := by omega
    have hmono : Nat.count InA227938 (2 * n) ≤ Nat.count InA227938 (Nat.nth InA227938 (n - 1)) :=
      Nat.count_monotone InA227938 hge
    rw [Nat.count_nth_of_infinite hinf (n - 1)] at hmono
    omega

end OMA.R_oeis_a227938_R1_H2_R1
