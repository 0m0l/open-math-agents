import OMAReductions.R_Erdos7_erdos_7_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! A product seed for the odd covering construction, with fresh prime 5.

The sibling route `R1.H1.R1` repairs with the fresh prime 3 and therefore needs a seed
coprime to 6; by Hough--Nielsen together with the proved repair `R1.H2` at the prime 5,
such a seed must already satisfy `3 * holes ≥ #moduli` whenever 5 does not divide it.
This route repairs with 5 instead, so the seed may be divisible by 3.

The seed is built from two coprime odd factors `M` and `N` by the Chinese remainder
theorem: a modulus `e ∣ M * N` copies the class of `gcd e M` when that is not 1 and
otherwise the class of `e ∣ N`. Mixed moduli are then redundant, and the holes modulo
`M * N` are exactly the pairs of holes, so hole counts multiply while divisor counts
multiply too. The ratio `holes / divisors` of the product seed is the product of the
two ratios: it suffices that the product of the two ratios is below about `1/3`. -/

namespace OMA.R_Erdos7_erdos_7_R1_H1_R2

private def moduli (M : ℕ) : Finset ℕ := M.divisors.erase 1

private def residue {M : ℕ} (a : ∀ d : moduli M, Fin d.val) (d : ℕ) : ℤ :=
  if hd : d ∈ moduli M then ((a ⟨d, hd⟩).val : ℤ) else 0

private def holes (M : ℕ) (r : ℕ → ℤ) : Finset (Fin M) :=
  Finset.univ.filter fun x => ∀ d ∈ moduli M, ¬ (d : ℤ) ∣ (x.val : ℤ) - r d

private theorem divisor_of_mem {M d : ℕ} (hd : d ∈ moduli M) : d ∣ M :=
  (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1

private theorem representative {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ∃ x : Fin M, (M : ℤ) ∣ z - (x.val : ℤ) := by
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  have hr0 : 0 ≤ z % (M : ℤ) := Int.emod_nonneg _ hMZ.ne'
  have hrM : z % (M : ℤ) < M := Int.emod_lt_of_pos z hMZ
  let x : Fin M := ⟨(z % (M : ℤ)).toNat, by omega⟩
  refine ⟨x, z / (M : ℤ), ?_⟩
  change z - ((z % (M : ℤ)).toNat : ℤ) = (M : ℤ) * (z / (M : ℤ))
  rw [Int.toNat_of_nonneg hr0]
  have hm := Int.emod_add_mul_ediv z (M : ℤ)
  omega

private theorem lift_cover {M : ℕ} {r : ℕ → ℤ} {z : ℤ} {x : Fin M}
    (hz : (M : ℤ) ∣ z - (x.val : ℤ)) {d : ℕ} (hd : d ∈ moduli M)
    (hx : (d : ℤ) ∣ (x.val : ℤ) - r d) : (d : ℤ) ∣ z - r d := by
  have hDM : (d : ℤ) ∣ (M : ℤ) := by exact_mod_cast divisor_of_mem hd
  have hsum := dvd_add (hDM.trans hz) hx
  rwa [sub_add_sub_cancel] at hsum

/-- Two coprime odd seeds, both prime to 5 and both with a hole, whose hole counts
multiply to less than a third of the divisor count of the product (minus one). -/
def H1 : Prop :=
  ∃ (M N : ℕ) (a : ∀ d : moduli M, Fin d.val) (b : ∀ d : moduli N, Fin d.val),
    Odd M ∧ Odd N ∧ Nat.Coprime M N ∧ ¬ 5 ∣ M ∧ ¬ 5 ∣ N ∧
    0 < (holes M (residue a)).card ∧ 0 < (holes N (residue b)).card ∧
    3 * ((holes M (residue a)).card * (holes N (residue b)).card) + 1 <
      M.divisors.card * N.divisors.card

/-- Chinese remainder tensor of seeds: for coprime odd `M` and `N`, a choice of one class
for every divisor `e > 1` of `M * N` whose holes are exactly the pairs of holes. -/
def H2 : Prop :=
  ∀ (M N : ℕ) (a : ∀ d : moduli M, Fin d.val) (b : ∀ d : moduli N, Fin d.val),
    Odd M → Odd N → Nat.Coprime M N →
    ∃ c : ∀ d : moduli (M * N), Fin d.val,
      (holes (M * N) (residue c)).card =
        (holes M (residue a)).card * (holes N (residue b)).card

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1.H1 := by
  classical
  rintro ⟨M, N, a, b, hM, hN, hMN, h5M, h5N, h1, h2, hbound⟩ tensor
  obtain ⟨c, hc⟩ := tensor M N a b hM hN hMN
  have hK : Odd (M * N) := hM.mul hN
  have hK0 : M * N ≠ 0 := Nat.pos_iff_ne_zero.mp hK.pos
  let r := residue c
  let U := holes (M * N) r
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let u (i : Fin U.card) : ℕ := ((e i).val : Fin (M * N)).val
  have hU : U.card = (holes M (residue a)).card * (holes N (residue b)).card := hc
  have hτ : (moduli (M * N)).card + 1 = M.divisors.card * N.divisors.card := by
    have h1mem : 1 ∈ (M * N).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hK0⟩
    have hpos : 0 < (M * N).divisors.card := Finset.card_pos.mpr ⟨1, h1mem⟩
    rw [moduli, Finset.card_erase_of_mem h1mem, ← Nat.Coprime.card_divisors_mul hMN]
    omega
  have hb : (5 - 2) * U.card < ((M * N).divisors.erase 1).card := by
    change (5 - 2) * U.card < (moduli (M * N)).card
    rw [hU]
    omega
  have hProper : ∃ z : ℤ, ∀ d ∈ (M * N).divisors.erase 1, ¬ (d : ℤ) ∣ z - r d := by
    have hUpos : 0 < U.card := by rw [hU]; exact Nat.mul_pos h1 h2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hUpos
    exact ⟨x.val, (Finset.mem_filter.mp hx).2⟩
  have hp5 : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime 5 (M * N) :=
    Nat.Coprime.mul_right (hp5.coprime_iff_not_dvd.mpr h5M) (hp5.coprime_iff_not_dvd.mpr h5N)
  refine ⟨M * N, 5, U.card, u, r, hp5, by norm_num, hK, hcop, hb, hProper, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := representative hK.pos z
  by_cases h : x ∈ U
  · right
    refine ⟨e.symm ⟨x, h⟩, ?_⟩
    simpa only [u, OrderIso.apply_symm_apply] using hx
  · left
    have hm : ¬ (∀ d ∈ moduli (M * N), ¬ (d : ℤ) ∣ (x.val : ℤ) - r d) := by
      intro hh
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    push Not at hm
    obtain ⟨d, hd, hxd⟩ := hm
    exact ⟨d, hd, lift_cover hx hd hxd⟩

end OMA.R_Erdos7_erdos_7_R1_H1_R2
