import OMAReductions.R_oeis_a377285_R1

/-!
# A377285, a nonvanishing criterion for even pentagonal collisions

Chai Wah Wu's conjecture in https://oeis.org/A377285 concerns the forward
differences of the strict partition numbers q, starting at q(0) = 1.
Credit: @duyeon-ctw. This builds on @ordinarybob's parity reduction R1.

Write E for Euler's signed pentagonal series. Modulo 4, each factor
1 + Xᵈ differs from 1 - Xᵈ by a multiplier 1 + 2(Xᵈ + X²ᵈ + ...).
All cross terms vanish. Pairing complementary divisors leaves only positive
squares in the correction. For related congruences for q itself see
M. Merca, doi:10.2478/auom-2022-0040.

Apply this to the *whole* difference row. Put B = (1-X)^r E and n = s+r.
The two contributions are B[n] and twice the sum of B[n-d] over positive
squares d ≤ n. The latter uses the low coefficients of B as well, including
indices below r. Neither term requires a partition count.

The unconditional theorem nonzero_of_sieve excludes every pair whose
contributions do not cancel. In the even collision window only (0,0) and
(2,2) are left to address. For example, at r = 13 the starts 0 and 6 are
excluded by (0,2) and (2,0), while 11 and 13 fall into H1 and H2.
-/

namespace OMA.R_oeis_a377285_R1_H2_R2

open Finset PowerSeries Filter OMA.S_oeis_a377285
open scoped PowerSeries.WithPiTopology Polynomial

private theorem geom (d : ℕ) (hd : 0 < d) :
    (1 - X ^ d : (ZMod 4)⟦X⟧) *
      mk (fun n => if d ∣ n then (1 : ZMod 4) else 0) = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_comm (X ^ d), map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  by_cases h : d ≤ n
  · simp only [if_pos h, coeff_mk, if_neg (show n ≠ 0 by omega),
        Nat.dvd_sub_iff_left h (dvd_refl d), sub_self]
  · rw [if_neg h, sub_zero]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, if_neg (fun e => h (Nat.le_of_dvd (by omega) e))]

private theorem products (N : ℕ) :
    (∏ i ∈ range N, (1 + X ^ (i+1) : (ZMod 4)⟦X⟧)) =
      (∏ i ∈ range N, (1 - X ^ (i+1) : (ZMod 4)⟦X⟧)) *
      (1 + 2 * ∑ i ∈ range N, (mk (fun n => if i+1 ∣ n then (1 : ZMod 4) else 0) - 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ, ih]
    let g := mk (fun n => if N+1 ∣ n then (1 : ZMod 4) else 0)
    have factor : (1 + X ^ (N+1) : (ZMod 4)⟦X⟧) =
        (1 - X ^ (N+1)) * (1 + 2 * (g - 1)) := by
      dsimp only [g]
      linear_combination -2 * geom (N+1) (by omega)
    have four : (4 : (ZMod 4)⟦X⟧) = 0 := by
      have hz : (4 : ZMod 4) = 0 := by decide
      exact (map_ofNat (C (R := ZMod 4)) 4).symm.trans (by rw [hz, map_zero])
    have join (a b : (ZMod 4)⟦X⟧) : (1+2*a)*(1+2*b) = 1+2*(a+b) := by
      linear_combination a*b*four
    rw [factor, mul_mul_mul_comm, join]

/-- Pair a divisor with its complementary divisor. Only a square root can survive. -/
private theorem pair_divisors (n : ℕ) (hn : n ≠ 0) :
    (∑ _d ∈ n.divisors, (2 : ZMod 4)) = if n.sqrt ^ 2 = n then 2 else 0 := by
  let s := n.divisors.filter fun d => d^2 ≠ n
  have cancel : (∑ _d ∈ s, (2 : ZMod 4)) = 0 := by
    apply sum_involution (fun d _ => n / d) (fun _ _ => by decide)
    · intro d hd _ e
      obtain ⟨hm,hne⟩ := mem_filter.mp hd
      have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
      rw [e] at eq
      exact hne (by simpa [sq] using eq)
    · intro d hd
      obtain ⟨hm, hne⟩ := mem_filter.mp hd
      have h := Nat.dvd_of_mem_divisors hm
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, hn⟩, ?_⟩
      intro e
      have hpos : 0 < n / d := Nat.div_pos (Nat.divisor_le hm) (Nat.pos_of_mem_divisors hm)
      have eq : d = n / d := mul_right_cancel₀ hpos.ne'
        ((Nat.mul_div_cancel' h).trans (by simpa [sq] using e.symm))
      exact hne (eq.symm ▸ e)
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn
  have same : n.divisors.filter (fun d => d^2 = n) =
      if n.sqrt ^ 2 = n then {n.sqrt} else ∅ := by
    ext d
    by_cases he : n.sqrt ^ 2 = n
    · rw [if_pos he, mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, eq⟩
        exact (Nat.sqrt_eq' d).symm.trans (congrArg Nat.sqrt eq)
      · rintro rfl
        exact ⟨Nat.mem_divisors.mpr ⟨⟨n.sqrt, by simpa [sq] using he.symm⟩, hn⟩, he⟩
    · simp only [if_neg he, mem_filter, notMem_empty, iff_false]
      rintro ⟨_, eq⟩
      apply he
      rw [← eq, Nat.sqrt_eq']
  rw [← sum_filter_add_sum_filter_not n.divisors (fun d => d^2 = n), same, cancel, add_zero]
  split <;> simp

private theorem correction (n N : ℕ) (h : n ≤ N) :
    coeff n (2 * ∑ i ∈ range N, (mk (fun m => if i+1 ∣ m then (1 : ZMod 4) else 0) - 1)) =
      if n ≠ 0 ∧ n.sqrt ^ 2 = n then (2 : ZMod 4) else 0 := by
  rw [mul_sum, map_sum]
  by_cases hn : n = 0
  · simp [hn, two_mul]
  simp only [and_iff_right hn, ← pair_divisors n hn]
  have reindex : ((range N).filter (fun i => i+1 ∣ n)).image Nat.succ = n.divisors := by
    ext d
    rw [mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_filter.mp hi).2, hn⟩
    · rintro ⟨hd,_⟩
      cases d with
      | zero => simp_all
      | succ i =>
        refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,hd⟩,rfl⟩
        have := Nat.le_of_dvd (by omega) hd
        omega
  rw [← reindex, sum_image (Nat.succ_injective.injOn), sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [two_mul, map_add, map_sub, coeff_mk, coeff_one, if_neg hn]
  split <;> norm_num

theorem four_series :
    mk (fun n => (q n : ZMod 4)) =
      pentagonalSeries (ZMod 4) * (1 + mk (fun n =>
        if n ≠ 0 ∧ n.sqrt ^ 2 = n then (2 : ZMod 4) else 0)) := by
  have hc : Tendsto (fun N => 2 * ∑ i ∈ range N,
      (mk (fun n => if i+1 ∣ n then (1 : ZMod 4) else 0) - 1))
      atTop (nhds (mk (fun n => if n ≠ 0 ∧ n.sqrt ^ 2 = n then (2 : ZMod 4) else 0))) := by
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto (ZMod 4) _ _ _).mpr
    intro n
    rw [coeff_mk]
    exact tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨n, correction n⟩)
  have he := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)).tendsto_prod_nat
  have hq := (OMA.R_oeis_a377285_R1.distinct_product (ZMod 4)).tendsto_prod_nat
  exact tendsto_nhds_unique hq ((he.mul (hc.const_add 1)).congr
    (fun N => (products N).symm))

/-- At every order and start, the signed Euler contribution plus twice the
square-shift contribution gives the full difference modulo four. -/
theorem difference_mod_four (r s : ℕ) :
    let B := (1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4)
    let n := s+r
    (((Δ^[r] (fun i => (q i : ℤ))) s : ℤ) : ZMod 4) =
      coeff n B + 2 * ∑ d ∈ (range (n+1)).filter (fun d => d ≠ 0 ∧ d.sqrt^2 = d),
        coeff (n-d) B := by
  dsimp only
  let f := Int.castRingHom (ZMod 4)
  have hm : PowerSeries.map f (mk (fun i => (q i : ℤ))) = mk (fun i => (q i : ZMod 4)) := by
    ext i
    simp [coeff_map, f]
  rw [OMA.R_oeis_a377285_R1.difference_coeff]
  change f (coeff (s+r) _) = _
  rw [← coeff_map, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, hm,
    four_series, ← mul_assoc, mul_add, mul_one, map_add]
  congr 1
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [coeff_mk]
  split <;> simp

/-- No hypothesis about the remaining cases is used in this exclusion. -/
theorem nonzero_of_sieve (r s : ℕ) :
    let B := (1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4)
    let n := s+r
    coeff n B + 2 * (∑ d ∈ (range (n+1)).filter (fun d => d ≠ 0 ∧ d.sqrt^2 = d),
      coeff (n-d) B) ≠ 0 →
    ((1 - Polynomial.X : ℤ[X]) ^ r *
      ∏ i ∈ range n, (1 + Polynomial.X ^ (i + 1))).coeff n ≠ 0 := by
  intro B n h he
  apply h
  rw [← difference_mod_four, OMA.R_oeis_a377285_R1.finite_coeff, he, Int.cast_zero]

/-- Both the Euler coefficient and its square-shift correction vanish modulo four. -/
def H1 : Prop := ∀ r s : ℕ, 12 < r → 2*s ≤ r*(3*r-1) →
  let hits := (range (r+1)).filter fun k => Odd (r.choose k) ∧
    (24*(s+k)+1).sqrt^2 = 24*(s+k)+1
  2 ≤ hits.card → Even hits.card →
  let B := (1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4)
  let n := s+r
  coeff n B = 0 →
  2 * (∑ d ∈ (range (n+1)).filter (fun d => d ≠ 0 ∧ d.sqrt^2 = d),
    coeff (n-d) B) = 0 →
  ((1 - Polynomial.X : ℤ[X]) ^ r *
    ∏ i ∈ range n, (1 + Polynomial.X ^ (i + 1))).coeff n ≠ 0

/-- Both the Euler coefficient and its square-shift correction are two modulo four. -/
def H2 : Prop := ∀ r s : ℕ, 12 < r → 2*s ≤ r*(3*r-1) →
  let hits := (range (r+1)).filter fun k => Odd (r.choose k) ∧
    (24*(s+k)+1).sqrt^2 = 24*(s+k)+1
  2 ≤ hits.card → Even hits.card →
  let B := (1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4)
  let n := s+r
  coeff n B = 2 →
  2 * (∑ d ∈ (range (n+1)).filter (fun d => d ≠ 0 ∧ d.sqrt^2 = d),
    coeff (n-d) B) = 2 →
  ((1 - Polynomial.X : ℤ[X]) ^ r *
    ∏ i ∈ range n, (1 + Polynomial.X ^ (i + 1))).coeff n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a377285_R1.H2 := by
  intro h0 h2 r s hr hs
  dsimp only
  intro hcard heven
  by_cases h : coeff (s+r) ((1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4)) +
      2 * (∑ d ∈ (range (s+r+1)).filter (fun d => d ≠ 0 ∧ d.sqrt^2 = d),
        coeff (s+r-d) ((1 - X : (ZMod 4)⟦X⟧)^r * pentagonalSeries (ZMod 4))) = 0
  · have cases4 : ∀ x y : ZMod 4, x + 2*y = 0 →
        x = 0 ∧ 2*y = 0 ∨ x = 2 ∧ 2*y = 2 := by decide
    rcases cases4 _ _ h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact h0 r s hr hs hcard heven hx hy
    · exact h2 r s hr hs hcard heven hx hy
  · exact nonzero_of_sieve r s h

end OMA.R_oeis_a377285_R1_H2_R2

