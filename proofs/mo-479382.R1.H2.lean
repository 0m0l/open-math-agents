import OMAReductions.R_mo_479382_R1

-- Step mo-479382.R1.H2: hypothesis H2 of reduction mo-479382.R1
-- Credit: @DTitovAI

open Finset OMA.S_mo_479382

namespace SieveShift

/-- For a fixed translate, lift each point in the box to a residue modulo the
product of the primes. The coordinates are recovered after adding the shift. -/
private theorem shifted_box (S : Finset ℕ) (W : ℕ → ℤ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hW : ∀ p ∈ S, 0 ≤ W p ∧ W p < p) (j : ℕ) :
    (∏ p ∈ S, W p) ≤
      (((range (∏ p ∈ S, p)).filter fun a : ℕ =>
        ∀ p ∈ S, 1 ≤ ((a : ℤ) + j) % p ∧ ((a : ℤ) + j) % p ≤ W p).card : ℤ) := by
  have hn : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hc : Set.Pairwise (↑S : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  let box := S.pi (fun p => Icc (1 : ℤ) (W p))
  let r (x : ∀ p ∈ S, ℤ) (p : ℕ) : ℕ :=
    if hp : p ∈ S then ((x p hp - j) % p).toNat else 0
  let lift (x : ∀ p ∈ S, ℤ) :=
    (Nat.chineseRemainderOfFinset (r x) (fun p => p) S hn hc).val
  have get (x : ∀ p ∈ S, ℤ) (hx : x ∈ box) (p : ℕ) (hp : p ∈ S) :
      ((lift x : ℤ) + j) % p = x p hp := by
    have h := mem_Icc.mp (mem_pi.mp hx p hp)
    have ht : (lift x : ℤ) ≡ (r x p : ℤ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr
        ((Nat.chineseRemainderOfFinset (r x) (fun p => p) S hn hc).property p hp)
    have hr : (r x p : ℤ) ≡ x p hp - j [ZMOD (p : ℤ)] := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hn p hp
      simp only [r, dif_pos hp, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0),
        Int.ModEq, Int.emod_emod]
    have he := (ht.trans hr).add_right (j : ℤ)
    rw [sub_add_cancel] at he
    exact he.eq.trans (Int.emod_eq_of_lt (le_trans zero_le_one h.1) (h.2.trans_lt (hW p hp).2))
  have hcard : (box.card : ℤ) = ∏ p ∈ S, W p := by
    rw [show box = S.pi (fun p => Icc (1 : ℤ) (W p)) from rfl, card_pi, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_of_nonneg (hW p hp).1]
  rw [← hcard, Nat.cast_le]
  apply card_le_card_of_injOn lift
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · exact Nat.chineseRemainderOfFinset_lt_prod (r x) (fun p => p) hn hc
    · intro p hp
      rw [get x hx p hp]
      exact mem_Icc.mp (mem_pi.mp hx p hp)
  · intro x hx y hy hxy
    funext p hp
    rw [← get x hx p hp, ← get y hy p hp, hxy]

/-- Sum the fixed-shift lower bound after interchanging the two counts. -/
private theorem total_count (S : Finset ℕ) (W : ℕ → ℤ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hW : ∀ p ∈ S, 0 ≤ W p ∧ W p < p) (L : ℕ) :
    (L : ℤ) * (∏ p ∈ S, W p) ≤ ∑ a ∈ range (∏ p ∈ S, p),
      (((range L).filter fun j : ℕ =>
        ∀ p ∈ S, 1 ≤ ((a : ℤ) + j) % p ∧ ((a : ℤ) + j) % p ≤ W p).card : ℤ) := by
  simp_rw [← sum_boole]
  have hL : (L : ℤ) * (∏ p ∈ S, W p) = ∑ _j ∈ range L, ∏ p ∈ S, W p := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_comm, hL]
  refine sum_le_sum fun j _ => ?_
  rw [sum_boole]
  exact shifted_box S W hS hW j

end SieveShift

theorem OMA.solution : OMA.R_mo_479382_R1.H2 := by
  intro ε hε
  refine ⟨0, fun k _ => ?_⟩
  let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
  have hp : ∀ p ∈ bigPrimes k, Nat.Prime p :=
    fun _ h => (mem_filter.mp h).2.1
  have hW : ∀ p ∈ bigPrimes k, 0 ≤ W p ∧ W p < p := by
    intro p h
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hp p h).one_le
    have hd : 0 ≤ min (ε / 2) (1 / 8) := by positivity
    have he : 0 ≤ 1 - min (ε / 2) (1 / 8) := by
      linarith [min_le_right (ε / 2) ((1 : ℝ) / 8)]
    constructor
    · exact Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow h1 he))
        (by norm_num))
    · apply Int.floor_lt.mpr
      have hu := Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self (1 : ℝ) hd)
      rw [Real.rpow_one] at hu
      push_cast
      linarith
  exact SieveShift.total_count (bigPrimes k) W hp hW ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat
