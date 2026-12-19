import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Removing proper powers from simultaneous prime-power values

For a degree bound D, use the block (X/2, X] with X = 2^((2D+3)j).
The two estimates concern simultaneous prime powers and individual polynomial
equations, respectively. The latter only involves prime exponents up to the
degree of the polynomial, so it imposes no condition on linear factors.

Indeed, for degree d ≤ D and large j, the values have size at most 2^j X^d.
For an exponent above d this leaves at most 2^((2D+1)j) possible bases and
O_D(j) exponents. Each resulting value has at most d preimages. This loss
fits into the same 2^((2D+2)j) budget as the fixed-exponent estimates.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset Filter
open scoped Classical

private def block (D j : ℕ) : Finset ℕ :=
  Ioc (2 ^ ((2 * D + 3) * j) / 2) (2 ^ ((2 * D + 3) * j))

private def budget (D j : ℕ) : ℕ := 2 ^ ((2 * D + 2) * j)

/-- The simultaneous prime-power count exceeds any fixed multiple of the
budget along arbitrarily large blocks. -/
def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]) (D : ℕ),
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ f.natDegree ≤ D ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card → ∀ c : ℕ, ∃ᶠ j : ℕ in atTop,
      c * 2 ^ ((2 * D + 2) * j) < ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
        ∀ f ∈ fs, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k).card

/-- A single irreducible polynomial takes few perfect powers of each
fixed prime exponent between two and its degree. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]) (D r : ℕ), Irreducible f → 0 < f.leadingCoeff →
    f.natDegree ≤ D → r.Prime → r ≤ f.natDegree →
    ∀ᶠ j : ℕ in atTop, ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
      ∃ b : ℕ, 2 ≤ b ∧ f.eval (n : ℤ) = (b : ℤ) ^ r).card ≤ 2 ^ ((2 * D + 2) * j)

/-- The coefficient sum can be absorbed by a factor of two to the power j. -/
theorem value_bound (f : ℤ[X]) (D : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ n ∈ block D j,
      (f.eval (n : ℤ)).natAbs ≤ 2 ^ (((2 * D + 3) * f.natDegree + 1) * j) := by
  let A := ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs
  filter_upwards [eventually_ge_atTop A] with j hj n hn
  have hn' := (mem_Ioc.mp hn).2
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (f.natDegree + 1),
        (f.coeff i).natAbs * (2 ^ ((2 * D + 3) * j)) ^ f.natDegree := by
      refine sum_le_sum fun i hi => ?_
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn' i).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hi))))
    _ = A * (2 ^ ((2 * D + 3) * j)) ^ f.natDegree := by rw [← sum_mul]
    _ ≤ 2 ^ j * (2 ^ ((2 * D + 3) * j)) ^ f.natDegree :=
      Nat.mul_le_mul_right _ (hj.trans Nat.lt_two_pow_self.le)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem fiber_bound (f : ℤ[X]) (hf : 1 ≤ f.natDegree) (s : Finset ℕ) (y : ℤ) :
    (s.filter fun (n : ℕ) => f.eval (n : ℤ) = y).card ≤ f.natDegree := by
  have hne : f - C y ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, natDegree_C] at hf
    omega
  calc
    _ ≤ (f - C y).roots.toFinset.card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
      · intro n hn
        rw [mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C,
          (mem_filter.mp hn).2, sub_self]
      · exact Int.ofNat_injective.injOn
    _ ≤ (f - C y).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C y).natDegree := card_roots' _
    _ = _ := natDegree_sub_C

private def rate (D : ℕ) := (2 * D + 3) * D + 1

private theorem large_exponents (f : ℤ[X]) (D : ℕ) (hf : 1 ≤ f.natDegree)
    (hd : f.natDegree ≤ D) :
    ∀ᶠ j : ℕ in atTop, ((block D j).filter fun (n : ℕ) =>
      ∃ b k : ℕ, 2 ≤ b ∧ f.natDegree < k ∧ f.eval (n : ℤ) = (b : ℤ) ^ k).card ≤
        rate D * D * budget D j := by
  filter_upwards [value_bound f D] with j hj
  let B := 2 ^ ((2 * D + 1) * j)
  let pairs := (Icc 1 B) ×ˢ (Icc 1 (rate D * j))
  let hits (t : ℕ × ℕ) := (block D j).filter fun (n : ℕ) => f.eval (n : ℤ) = (t.1 : ℤ) ^ t.2
  calc
    _ ≤ (pairs.biUnion hits).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn, b, k, hb, hk, he⟩ := mem_filter.mp hn
      have h := hj n hn
      rw [he, Int.natAbs_pow, Int.natAbs_natCast] at h
      have hk' : k ≤ rate D * j := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        exact ((Nat.pow_le_pow_left hb k).trans h).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) 1)))
      have hb' : b ≤ B := by
        apply (Nat.pow_le_pow_iff_left (show k ≠ 0 by omega)).mp
        apply h.trans
        unfold B
        rw [← pow_mul, mul_right_comm (2 * D + 1) j k]
        apply Nat.pow_le_pow_right (by decide)
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_left (2 * D + 1) hk]
      exact mem_biUnion.mpr ⟨(b, k), mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega, hb'⟩, mem_Icc.mpr ⟨by omega, hk'⟩⟩,
        mem_filter.mpr ⟨hn, he⟩⟩
    _ ≤ pairs.card * D := card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (fiber_bound f hf _ _).trans hd
    _ = B * (rate D * j) * D := by simp [pairs]
    _ ≤ B * (rate D * 2 ^ j) * D := by gcongr; exact Nat.lt_two_pow_self.le
    _ = _ := by
      have he : budget D j = B * 2 ^ j := by
        unfold budget B
        rw [← pow_add]
        congr 1
        ring
      rw [he]
      ring

private noncomputable def exceptional (D j : ℕ) (f : ℤ[X]) : Finset ℕ :=
  (block D j).filter fun (n : ℕ) =>
    ∃ p k : ℕ, p.Prime ∧ 1 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k

private theorem exceptional_bound (h : H2) (f : ℤ[X]) (D : ℕ) (hf : 1 ≤ f.natDegree)
    (hd : f.natDegree ≤ D) (hi : Irreducible f) (hl : 0 < f.leadingCoeff) :
    ∀ᶠ j : ℕ in atTop, (exceptional D j f).card ≤
      ((Nat.primesLE D).card + rate D * D) * budget D j := by
  let S := Nat.primesLE f.natDegree
  let low (j r : ℕ) := (block D j).filter fun (n : ℕ) =>
    ∃ b : ℕ, 2 ≤ b ∧ f.eval (n : ℤ) = (b : ℤ) ^ r
  have hlow : ∀ᶠ j : ℕ in atTop, ∀ r ∈ S, (low j r).card ≤ budget D j := by
    apply (eventually_all_finset S).mpr
    intro r hr
    obtain ⟨hrd, hrp⟩ := Nat.mem_primesLE.mp hr
    exact h f D r hi hl hd hrp hrd
  filter_upwards [hlow, large_exponents f D hf hd] with j hj hh
  let high := (block D j).filter fun (n : ℕ) =>
    ∃ b k : ℕ, 2 ≤ b ∧ f.natDegree < k ∧ f.eval (n : ℤ) = (b : ℤ) ^ k
  have hsub : exceptional D j f ⊆ (S.biUnion (low j)) ∪ high := by
    intro n hn
    obtain ⟨hn, p, k, hp, hk, he⟩ := mem_filter.mp hn
    by_cases hkd : k ≤ f.natDegree
    · obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk.ne'
      have hrS : r ∈ S := Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (by omega) hrk).trans hkd, hr⟩
      obtain ⟨a, ha⟩ := hrk
      have ha0 : a ≠ 0 := by intro hz; rw [hz, mul_zero] at ha; omega
      refine mem_union_left _ (mem_biUnion.mpr ⟨r, hrS, mem_filter.mpr
        ⟨hn, p ^ a, Nat.one_lt_pow ha0 hp.one_lt, ?_⟩⟩)
      rw [he, ha, mul_comm r a, pow_mul, Nat.cast_pow]
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, p, k, hp.two_le, by omega, he⟩)
  have hs : S.card ≤ (Nat.primesLE D).card := by
    apply card_le_card
    intro r hr
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hr
    exact Nat.mem_primesLE.mpr ⟨hle.trans hd, hpr⟩
  rw [add_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_biUnion_le_card_mul S (low j) _ hj).trans
      (Nat.mul_le_mul_right _ hs)) hh))

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro many sparse fs hf hadm hc _ N
  let D := fs.sup natDegree
  have hd : ∀ f ∈ fs, f.natDegree ≤ D := fun _ h => le_sup h
  let cost := (Nat.primesLE D).card + rate D * D
  have hbad : ∀ᶠ j : ℕ in atTop, ∀ f ∈ fs,
      (exceptional D j f).card ≤ cost * budget D j := by
    apply (eventually_all_finset fs).mpr
    intro f h
    exact exceptional_bound sparse f D (hf f h).1 (hd f h) (hf f h).2.1 (hf f h).2.2
  have hmany := many fs D (fun f h => ⟨(hf f h).1, hd f h, (hf f h).2⟩)
    hadm hc (fs.card * cost)
  obtain ⟨j, hj, hb, hjN⟩ := (hmany.and_eventually
    (hbad.and (eventually_ge_atTop (2 * N)))).exists
  have hbound := card_biUnion_le_card_mul fs (exceptional D j) _ hb
  rw [← mul_assoc] at hbound
  obtain ⟨n, hn, hout⟩ := exists_mem_notMem_of_card_lt_card (hbound.trans_lt hj)
  obtain ⟨hblock, hn⟩ := mem_filter.mp hn
  refine ⟨n, ?_, ?_⟩
  · have hleft := (mem_Ioc.mp hblock).1
    have hx : j ≤ 2 ^ ((2 * D + 3) * j) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_left _ (by omega)))
    omega
  · intro f h
    obtain ⟨p, k, hp, hk, he⟩ := hn f h
    have hk1 : k = 1 := by
      by_contra hne
      exact hout (mem_biUnion.mpr ⟨f, h,
        mem_filter.mpr ⟨hblock, p, k, hp, by omega, he⟩⟩)
    exact ⟨p, hp, by simpa only [hk1, pow_one] using he⟩

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1
