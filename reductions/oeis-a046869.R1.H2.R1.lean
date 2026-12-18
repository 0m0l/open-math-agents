import OMAReductions.R_oeis_a046869_R1

-- Reduction oeis-a046869.R1.H2.R1 of step oeis-a046869.R1.H2.
-- Credit: @MBimrose
-- Reuses the merged lemmas `triangular_bin`, `bin_between`, and `primeMono`
-- from reduction `oeis-a046869.R1` (credit: dotneet).

/-!
# Splitting `H2` of A046869 into the growth regime and the two small-gap cases

For consecutive primes `a = p i`, `b = p (i+1)`, `c = p (i+2)` let
`u = b - a`, `v = c - b`.  The parent hypothesis `H2` of `oeis-a046869.R1`
asks for `u ^ 2 ≤ (v - u) * a` whenever `u + 4 ≤ v`, under a singleton
triangular-bin hypothesis on `b`.

First, the singleton-bin hypothesis is logically redundant: if the conclusion
fails, the two large gaps force both triangular-bin walls between `a` and `c`,
so `b` is automatically the only prime in its bin.  This is proved in
`H2_iff_uncond` below.

After removing the redundant bin hypothesis, split at the size of the two
gaps:

* `H3` (the growth regime `2 * u ≤ v`) is proved outright from Bertrand's
  postulate.  Bertrand gives a prime in `(a, 2*a]`, hence the next prime `b`
  satisfies `b ≤ 2*a`, so `u ≤ a`.  If `2*u ≤ v`, then `u ≤ v - u`, and
  `u ^ 2 ≤ u * a ≤ (v - u) * a`.  This regime is non-vacuous; for example
  `(29, 31, 37)` has `u = 2`, `v = 6`.

* Inside the remaining regime `v < 2*u` (where `u + 4 ≤ v` still holds), the
  two hypotheses split at the minimal possible increase `v - u = 4`:
  `H1` is the sharp case `v - u = 4`, and `H2` is the more relaxed case
  `4 < v - u`.  This continues the `d = 2` versus `d ≥ 4` split of
  `oeis-a046869.R1` at the next even value.  Both cases are non-vacuous:
  `(283, 293, 307)` has `(u, v, v-u) = (10, 14, 4)` for `H1`, while
  `(1249, 1259, 1277)` has `(u, v, v-u) = (10, 18, 8)` for `H2`.  (The
  parity of these gaps excludes `v - u = 5`, so `4 < v - u` is the `d ≥ 6`
  case on actual prime triples.)
-/

namespace OMA.R_oeis_a046869_R1_H2_R1

open OMA.S_oeis_a046869 (p)

/-- Minimal remaining increase `v - u = 4` inside the non-dominant regime
`v < 2 * u`. -/
def H1 : Prop :=
  ∀ i : ℕ,
    let a := p i; let b := p (i+1); let c := p (i+2)
    let u := b - a; let v := c - b
    u + 4 ≤ v → v < 2 * u → v - u = 4 →
      u ^ 2 ≤ (v - u) * a

/-- Larger remaining increases `4 < v - u` inside the non-dominant regime
`v < 2 * u`. -/
def H2 : Prop :=
  ∀ i : ℕ,
    let a := p i; let b := p (i+1); let c := p (i+2)
    let u := b - a; let v := c - b
    u + 4 ≤ v → v < 2 * u → 4 < v - u →
      u ^ 2 ≤ (v - u) * a

/-- The growth regime `2*u ≤ v` (with `v - u ≥ 4`), proved below from
Bertrand's postulate. -/
def H3 : Prop :=
  ∀ i : ℕ,
    let a := p i; let b := p (i+1); let c := p (i+2)
    let u := b - a; let v := c - b
    u + 4 ≤ v → 2 * u ≤ v →
      u ^ 2 ≤ (v - u) * a

/-- The only prime strictly between `p i` and `p (i+2)` is `p (i+1)`. -/
theorem eq_middle_of_prime_between {i n : ℕ} (hn : n.Prime)
    (hlo : p i < n) (hhi : n < p (i + 2)) : n = p (i + 1) := by
  obtain ⟨k, rfl⟩ := Nat.subset_range_nth hn
  have hklt : i < k := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlo
  have hkgt : k < i + 2 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hhi
  have hk : k = i + 1 := by omega
  rw [hk]
  rfl

/-- A prime lying in a bin whose two walls lie beyond `p i` and `p (i+2)` is
the middle prime `p (i+1)`. -/
theorem eq_middle_of_bin_walls {i j n : ℕ} (hn : n.Prime)
    (hnbin : j*(j+1) < 2*n ∧ 2*n ≤ (j+1)*(j+2))
    (hleft : 2*p i ≤ j*(j+1)) (hright : (j+1)*(j+2) < 2*p (i+2)) :
    n = p (i + 1) :=
  eq_middle_of_prime_between hn (by omega) (by omega)

/-- The singleton-bin data in `H2` is redundant: any failure of the bin-free
conclusion forces both walls of `b`'s triangular bin to lie between `a` and
`c`, so `b` is the unique prime in that bin. -/
theorem H2_iff_uncond : OMA.R_oeis_a046869_R1.H2 ↔
    ∀ i : ℕ, (p (i+1) - p i) + 4 ≤ p (i+2) - p (i+1) →
      (p (i+1) - p i)^2 ≤ ((p (i+2) - p (i+1)) - (p (i+1) - p i)) * p i := by
  constructor
  · intro h i hgap
    by_cases hbound : (p (i+1) - p i)^2 ≤
        ((p (i+2) - p (i+1)) - (p (i+1) - p i)) * p i
    · exact hbound
    · have hfail : ((p (i+2) - p (i+1)) - (p (i+1) - p i)) * p i <
          (p (i+1) - p i)^2 := Nat.lt_of_not_le hbound
      obtain ⟨j, hb⟩ :=
        OMA.R_oeis_a046869_R1.triangular_bin (x:=p (i+1)) (Nat.prime_nth_prime _).pos
      have hm1 : p i ≤ p (i+1) :=
        (OMA.R_oeis_a046869_R1.primeMono (show i < i+1 by omega)).le
      have hm2 : p (i+1) ≤ p (i+2) :=
        (OMA.R_oeis_a046869_R1.primeMono (show i+1 < i+2 by omega)).le
      have hba : p (i+1) = p i + (p (i+1) - p i) := by omega
      have hcb : p (i+2) = p (i+1) + (p (i+2) - p (i+1)) := by omega
      have hlarge4 : 4 * p i < (p (i+1) - p i)^2 := by
        have hd : 4 ≤ (p (i+2) - p (i+1)) - (p (i+1) - p i) := by omega
        have hm : 4 * p i ≤
            ((p (i+2) - p (i+1)) - (p (i+1) - p i)) * p i :=
          Nat.mul_le_mul_right (p i) hd
        omega
      have hnext : 2 * p (i+1) < (p (i+2) - p (i+1))^2 := by
        have hvsq : ((p (i+1) - p i) + 4)^2 ≤ (p (i+2) - p (i+1))^2 := by
          simpa [sq] using Nat.mul_self_le_mul_self
            (by omega : (p (i+1) - p i) + 4 ≤ p (i+2) - p (i+1))
        nlinarith only [hvsq, hlarge4, hba]
      have hwalls := OMA.R_oeis_a046869_R1.bin_between hba hcb hb
        (by omega) hnext
      have hsingle : ∀ n, n.Prime →
          j*(j+1) < 2*n ∧ 2*n ≤ (j+1)*(j+2) → n = p (i+1) :=
        fun n hn hnbin => eq_middle_of_bin_walls hn hnbin hwalls.1 hwalls.2
      exact absurd (h i j hb hsingle hgap) hbound
  · intro h i j
    dsimp only
    intro _inBin _hsingle hgap
    exact h i hgap

/-- The growth regime `2*u ≤ v` follows from Bertrand's postulate. -/
theorem H3_provable : H3 := by
  intro i
  dsimp only
  intro hge h2u
  have ha_ne : p i ≠ 0 := (Nat.prime_nth_prime i).pos.ne'
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (p i) ha_ne
  have hb_le_q : p (i + 1) ≤ q := by
    by_contra hlt
    have hq_lt : q < p (i + 1) := by omega
    have hq_le_a : q ≤ p i :=
      Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hq_lt hq_prime
    omega
  have hb_le_two_a : p (i + 1) ≤ 2 * p i := le_trans hb_le_q hq_le
  have hu_le_a : p (i + 1) - p i ≤ p i := by omega
  have hu_le_d : p (i + 1) - p i ≤
      (p (i + 2) - p (i + 1)) - (p (i + 1) - p i) := by omega
  have h1 : (p (i + 1) - p i) ^ 2 ≤ (p (i + 1) - p i) * p i := by
    simpa [sq] using Nat.mul_le_mul_left (p (i + 1) - p i) hu_le_a
  have h2 : (p (i + 1) - p i) * p i ≤
      ((p (i + 2) - p (i + 1)) - (p (i + 1) - p i)) * p i :=
    Nat.mul_le_mul_right (p i) hu_le_d
  exact le_trans h1 h2

/-- Splitting `H2` of `oeis-a046869.R1` into `H1`, `H2`, and the proved
growth regime `H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a046869_R1.H2 := by
  intro h1 h2 h3 i j
  dsimp only
  intro _inBin _hsingle hgap
  by_cases hv : 2 * (p (i+1) - p i) ≤ p (i+2) - p (i+1)
  · exact h3 i hgap hv
  · have hvlt : p (i+2) - p (i+1) < 2 * (p (i+1) - p i) :=
      Nat.lt_of_not_le hv
    by_cases hd : (p (i+2) - p (i+1)) - (p (i+1) - p i) ≤ 4
    · have hd4 : (p (i+2) - p (i+1)) - (p (i+1) - p i) = 4 := by omega
      exact h1 i hgap hvlt hd4
    · have hdgt : 4 < (p (i+2) - p (i+1)) - (p (i+1) - p i) :=
        Nat.lt_of_not_le hd
      exact h2 i hgap hvlt hdgt

end OMA.R_oeis_a046869_R1_H2_R1
