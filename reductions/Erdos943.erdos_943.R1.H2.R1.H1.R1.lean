import OMAReductions.R_Erdos943_erdos_943_R1_H2_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/Erdos943.erdos_943.R1.H2.R1.H1
-- The two remaining cases exclude pairs of squares, which the divisor bound handles separately.

/-!
The coprime powerful representations in which both summands are squares
have cardinality at most the divisor count, apart from the trivial small
totals. Primitive representations give distinct square roots of minus one
modulo the total. If such a root exists, the total is prime to four in the
sense that four does not divide it. Multiplication by a fixed root converts
the count to roots of one. A root of one is determined by the gcd of one
less than the root with the total.

The residual estimates concern exactly one square summand and no square
summand, respectively.
-/

namespace OMA.R_Erdos943_erdos_943_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private def powerfulCondition (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x

private noncomputable def representations (m : ℕ) : Finset ℕ :=
  (range (m+1)).filter fun u => u.Coprime (m-u) ∧ powerfulCondition u ∧ powerfulCondition (m-u)

private def squareTest (n : ℕ) : Prop := n.sqrt^2 = n

private noncomputable def bothSquares (m : ℕ) : Finset ℕ :=
  (representations m).filter fun u => squareTest u ∧ squareTest (m-u)

private noncomputable def oneSquare (m : ℕ) : Finset ℕ :=
  (representations m).filter fun u =>
    (squareTest u ∧ ¬ squareTest (m-u)) ∨ (¬ squareTest u ∧ squareTest (m-u))

private noncomputable def noSquare (m : ℕ) : Finset ℕ :=
  (representations m).filter fun u => ¬ squareTest u ∧ ¬ squareTest (m-u)

private def oneRoots (m : ℕ) : Finset ℕ :=
  (Ico 1 m).filter fun r => m ∣ (r-1)*(r+1)

private theorem root_label_data {m r : ℕ} (hm : 0 < m) (hm4 : ¬ 4 ∣ m) (hr : r ∈ oneRoots m) :
    let d := m.gcd (r-1)
    let q := m/d
    d ∈ m.divisors ∧ d*q = m ∧ d.Coprime q ∧ d ∣ r-1 ∧ q ∣ r+1 := by
  have hr' := mem_filter.mp hr
  have hr1 := (mem_Ico.mp hr'.1).1
  let d := m.gcd (r-1)
  let q := m/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hdr : d ∣ r-1 := Nat.gcd_dvd_right _ _
  have hprod : d*q = m := Nat.mul_div_cancel' hdm
  have hrdiv : d*((r-1)/d) = r-1 := Nat.mul_div_cancel' hdr
  have hcop : q.Coprime ((r-1)/d) := Nat.coprime_div_gcd_div_gcd hd
  have hq : q ∣ r+1 := by
    apply hcop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [hprod, ← Nat.mul_assoc, hrdiv]
    exact hr'.2
  have hcop' : d.Coprime q := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hgd := (Nat.gcd_dvd_left d q).trans hdr
    have hgq := (Nat.gcd_dvd_right d q).trans hq
    have htwo : d.gcd q ∣ 2 := by
      simpa only [show (r+1)-(r-1) = 2 by omega] using Nat.dvd_sub hgq hgd
    rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
    · exact h
    · exfalso
      have h2d : 2 ∣ d := h ▸ Nat.gcd_dvd_left d q
      have h2q : 2 ∣ q := h ▸ Nat.gcd_dvd_right d q
      apply hm4
      have hh := Nat.mul_dvd_mul h2d h2q
      rwa [hprod] at hh
  exact ⟨Nat.mem_divisors.mpr ⟨hdm,hm.ne'⟩,hprod,hcop',hdr,hq⟩

private theorem one_roots_le_divisors {m : ℕ} (hm : 0 < m) (hm4 : ¬ 4 ∣ m) :
    (oneRoots m).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn (fun r => m.gcd (r-1))
  · intro r hr
    exact (root_label_data hm hm4 hr).1
  · intro r hr s hs heq
    change m.gcd (r-1) = m.gcd (s-1) at heq
    have hrI := mem_Ico.mp (mem_filter.mp hr).1
    have hsI := mem_Ico.mp (mem_filter.mp hs).1
    obtain ⟨_, hprod, hcop, hdr, hqr⟩ := root_label_data hm hm4 hr
    obtain ⟨_, _, _, hds, hqs⟩ := root_label_data hm hm4 hs
    rw [← heq] at hds hqs
    have hdmod := ((Nat.modEq_iff_dvd' hrI.1).mpr hdr).symm.trans
      ((Nat.modEq_iff_dvd' hsI.1).mpr hds)
    have hqmod := Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr hqr).trans (Nat.modEq_zero_iff_dvd.mpr hqs).symm)
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hdmod,hqmod⟩
    rw [hprod] at hmod
    exact hmod.eq_of_lt_of_lt hrI.2 hsI.2

private def rootMinus (m u : ℕ) : ZMod m :=
  (u.sqrt : ZMod m) * ((m-u).sqrt : ZMod m)⁻¹

private theorem root_minus_data {m u : ℕ} (hm : 1 < m) (hu : u ∈ bothSquares m) :
    0 < u ∧ u < m ∧ u.sqrt^2 = u ∧ (m-u).sqrt^2 = m-u ∧
      rootMinus m u * ((m-u).sqrt : ZMod m) = u.sqrt ∧ rootMinus m u ^ 2 = -1 := by
  obtain ⟨hrep, hx, hy⟩ := mem_filter.mp hu
  obtain ⟨hrange, hcop, _⟩ := mem_filter.mp hrep
  have hule : u ≤ m := by have := mem_range.mp hrange; omega
  have hupos : 0 < u := by
    by_contra! hz
    have hzero : u = 0 := by omega
    have h := hcop
    simp [hzero] at h
    omega
  have hvpos : 0 < m-u := by
    by_contra! hz
    have hzero : m-u = 0 := by omega
    have h := hcop
    simp [hzero] at h
    omega
  let x := u.sqrt
  let y := (m-u).sqrt
  change x^2 = u at hx
  change y^2 = m-u at hy
  have hycop : y.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpy hpm
    have hpv : p ∣ m-u := by
      rw [← hy]
      exact hpy.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hpu : p ∣ u := by
      simpa only [show m-(m-u) = u by omega] using Nat.dvd_sub hpm hpv
    have hg := Nat.dvd_gcd hpu hpv
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hunit := ZMod.coe_mul_inv_eq_one y hycop
  have hmul : rootMinus m u * (y : ZMod m) = (x : ZMod m) := by
    change (x : ZMod m)*(y : ZMod m)⁻¹*(y : ZMod m) = (x : ZMod m)
    rw [mul_assoc, mul_comm ((y : ZMod m)⁻¹), hunit, mul_one]
  have hsum : x^2+y^2 = m := by rw [hx,hy]; omega
  have hZ := congrArg (fun t : ℕ => (t : ZMod m)) hsum
  push_cast at hZ
  rw [ZMod.natCast_self] at hZ
  refine ⟨hupos, by omega, hx, hy, hmul, ?_⟩
  change ((x : ZMod m)*(y : ZMod m)⁻¹)^2 = -1
  have hxneg : (x : ZMod m)^2 = -((y : ZMod m)^2) := by linear_combination hZ
  calc
    _ = (x : ZMod m)^2*((y : ZMod m)⁻¹)^2 := mul_pow _ _ _
    _ = -(((y : ZMod m)*(y : ZMod m)⁻¹)^2) := by rw [hxneg]; ring
    _ = _ := by rw [hunit,one_pow]

private theorem cross_lt {x y m : ℕ} (hx : x^2 < m) (hy : y^2 < m) : x*y < m := by
  rcases le_total x y with h | h
  · have hle : x*y ≤ y^2 := by simpa only [pow_two] using Nat.mul_le_mul_right y h
    exact hle.trans_lt hy
  · have hle : x*y ≤ x^2 := by simpa only [pow_two] using Nat.mul_le_mul_left x h
    exact hle.trans_lt hx

private theorem root_minus_inj {m u v : ℕ} (hm : 1 < m)
    (hu : u ∈ bothSquares m) (hv : v ∈ bothSquares m) (he : rootMinus m u = rootMinus m v) :
    u = v := by
  obtain ⟨hu0, hum, hxu, hyu, hru, _⟩ := root_minus_data hm hu
  obtain ⟨hv0, hvm, hxv, hyv, hrv, _⟩ := root_minus_data hm hv
  let x := u.sqrt
  let y := (m-u).sqrt
  let x' := v.sqrt
  let y' := (m-v).sqrt
  have hcross : ((x*y' : ℕ) : ZMod m) = ((x'*y : ℕ) : ZMod m) := by
    push_cast
    calc
      _ = (rootMinus m u * (y : ZMod m)) * (y' : ZMod m) := by rw [hru]
      _ = (rootMinus m v * (y' : ZMod m)) * (y : ZMod m) := by rw [he]; ring
      _ = _ := by rw [hrv]
  have hcross' : x*y' = x'*y := by
    apply ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcross).eq_of_lt_of_lt
    · apply cross_lt
      · rwa [show x^2 = u from hxu]
      · rw [show y'^2 = m-v from hyv]
        omega
    · apply cross_lt
      · rwa [show x'^2 = v from hxv]
      · rw [show y^2 = m-u from hyu]
        omega
  have hmul : u*(m-v) = v*(m-u) := calc
    _ = (x*y')^2 := by rw [mul_pow, show x^2 = u from hxu, show y'^2 = m-v from hyv]
    _ = (x'*y)^2 := by rw [hcross']
    _ = _ := by rw [mul_pow, show x'^2 = v from hxv, show y^2 = m-u from hyu]
  have h₁ : u*(m-v)+u*v = u*m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hvm.le]
  have h₂ : v*(m-u)+u*v = v*m := by
    rw [Nat.mul_comm u v, ← Nat.mul_add, Nat.sub_add_cancel hum.le]
  exact mul_right_cancel₀ (by omega : m ≠ 0) (by omega : u*m = v*m)

private theorem both_squares_le_divisors {m : ℕ} (hm : 1 < m) :
    (bothSquares m).card ≤ m.divisors.card := by
  letI : NeZero m := ⟨by omega⟩
  rcases (bothSquares m).eq_empty_or_nonempty with h | ⟨v,hv⟩
  · simp [h]
  have hvroot := (root_minus_data hm hv).2.2.2.2.2
  have hm4 : ¬ 4 ∣ m := by
    intro hd
    have hs : IsSquare (-1 : ZMod m) := ⟨rootMinus m v, by simpa only [pow_two] using hvroot.symm⟩
    obtain ⟨x,hx⟩ := ZMod.isSquare_neg_one_of_dvd hd hs
    exact (by decide : ∀ x : ZMod 4, (-1 : ZMod 4) ≠ x*x) x hx
  let rootOne (u : ℕ) : ZMod m := -(rootMinus m u * rootMinus m v)
  let label (u : ℕ) := (rootOne u).val
  have hval (u : ℕ) : (label u : ZMod m) = rootOne u := ZMod.natCast_zmod_val _
  have hcard : (bothSquares m).card ≤ (oneRoots m).card := by
    apply card_le_card_of_injOn label
    · intro u hu
      have huroot := (root_minus_data hm hu).2.2.2.2.2
      have hs : rootOne u ^ 2 = 1 := by
        calc
          _ = rootMinus m u ^ 2 * rootMinus m v ^ 2 := by dsimp only [rootOne]; ring
          _ = _ := by rw [huroot,hvroot]; ring
      have hlo : 1 ≤ label u := by
        by_contra! h
        have hz : label u = 0 := by omega
        have he := hval u
        rw [hz,Nat.cast_zero] at he
        rw [← he,zero_pow (by decide : 2 ≠ 0)] at hs
        have hd := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using hs.symm)
        have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,ZMod.val_lt _⟩,?_⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_add, Nat.cast_one, hval]
      linear_combination hs
    · intro u hu w hw h
      change label u = label w at h
      have he : rootOne u = rootOne w := (hval u).symm.trans
        ((congrArg (fun t : ℕ => (t : ZMod m)) h).trans (hval w))
      apply root_minus_inj hm hu hw
      have hrecover (i : ℕ) : rootOne i * rootMinus m v = rootMinus m i := by
        calc
          _ = -(rootMinus m i * rootMinus m v ^ 2) := by dsimp only [rootOne]; ring
          _ = _ := by rw [hvroot]; ring
      rw [← hrecover u, ← hrecover w, he]
  exact hcard.trans (one_roots_le_divisors (by omega) hm4)

/-- The primitive powerful sum count when exactly one summand is a square. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≤ n, (oneSquare m).card ^ k ≤ n

/-- The primitive powerful sum count when both summands are nonsquares. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≤ n, (noSquare m).card ^ k ≤ n

theorem main : H1 → H2 → OMA.R_Erdos943_erdos_943_R1_H2_R1.H1 := by
  intro hOne hNone k hk
  obtain ⟨D,hD⟩ := OMA.R_Erdos943_erdos_943_R1_H2_R1.divisor_powers (2*k) (by omega)
  obtain ⟨A,hA⟩ := hOne (2*k) (by omega)
  obtain ⟨B,hB⟩ := hNone (2*k) (by omega)
  let W := max 2 D
  refine ⟨max ((W+1)^(2*k)) (max (3^(2*k)) (max A B)), ?_⟩
  intro n hn m hmn
  change (representations m).card^k ≤ n
  have hboth : (bothSquares m).card^(2*k) ≤ n := by
    by_cases hmW : W ≤ m
    · have hsmall : (bothSquares m).card ≤ m.divisors.card :=
        both_squares_le_divisors (by dsimp only [W] at hmW; omega)
      exact (Nat.pow_le_pow_left hsmall _).trans ((hD m (by dsimp only [W] at hmW; omega)).trans hmn)
    · have hs : bothSquares m ⊆ range (m+1) :=
        (filter_subset _ _).trans (filter_subset _ _)
      have hsmall : (bothSquares m).card ≤ m+1 := by simpa using card_le_card hs
      have hle : (bothSquares m).card ≤ W+1 := by omega
      exact (Nat.pow_le_pow_left hle _).trans (by omega)
  have hOne' := hA n (by omega) m hmn
  have hNone' := hB n (by omega) m hmn
  have hsub : representations m ⊆ (bothSquares m ∪ oneSquare m) ∪ noSquare m := by
    intro u hu
    by_cases hx : squareTest u <;> by_cases hy : squareTest (m-u)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu,hx,hy⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,Or.inl ⟨hx,hy⟩⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,Or.inr ⟨hx,hy⟩⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu,hx,hy⟩))
  let C := max (bothSquares m).card (max (oneSquare m).card (noSquare m).card)
  have hcard : (representations m).card ≤ 3*C := calc
    _ ≤ ((bothSquares m ∪ oneSquare m) ∪ noSquare m).card := card_le_card hsub
    _ ≤ (bothSquares m).card + (oneSquare m).card + (noSquare m).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 3*C := by dsimp only [C]; omega
  have hmax (a b : ℕ) (ha : a^(2*k) ≤ n) (hb : b^(2*k) ≤ n) : (max a b)^(2*k) ≤ n := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left h] using ha
  have hC : C^(2*k) ≤ n := hmax _ _ hboth (hmax _ _ hOne' hNone')
  have hpow : (representations m).card^(2*k) ≤ n*n := calc
    _ ≤ (3*C)^(2*k) := Nat.pow_le_pow_left hcard _
    _ = 3^(2*k)*C^(2*k) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul (by omega) hC
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rwa [← pow_mul, Nat.mul_comm k 2, pow_two n]

end OMA.R_Erdos943_erdos_943_R1_H2_R1_H1_R1
