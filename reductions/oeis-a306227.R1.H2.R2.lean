import OMAReductions.R_oeis_a306227_R1

/-!
# A306227 above 200 via counts of quartic congruences

A divisor d below the hyperbola has the same character as its partner.
At equality, only divisors congruent to 3 mod 4 are kept. Doubling this
asymmetric sum subtracts precisely one for each square, including squares
which also admit off-axis representations.

Credit: @ihor-sokoliuk
-/

namespace OMA.R_oeis_a306227_R1_H2_R2

open Finset ZMod

/-- Aggregate excess of small divisors in class 1 over those in class 3.
For each modulus we count quartic roots in a truncated interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n →
    let shifts := ((range 2) ×ˢ (range ((n.sqrt).sqrt + 1))).filter
      fun a => a.1 ≤ a.2 ∧ a.1 + a.2 ^ 4 ≤ n
    0 < ∑ d ∈ range ((4*n+1).sqrt + 1), χ₄ d *
      (((shifts.filter fun a =>
        let b := 4 * (a.1 + a.2 ^ 4)
        b ≡ 4*n+1 [MOD d] ∧
          (b + d^2 < 4*n+1 ∨ (b + d^2 = 4*n+1 ∧ d%4 = 3))).card : ℕ) : ℤ)

/-- Local arithmetic criterion for a representation away from the axes. -/
def H2 : Prop :=
  ∀ N : ℕ, N%4 = 1 →
    (if N.sqrt ^ 2 = N then (1 : ℤ) else 0) < ∑ d ∈ N.divisors, χ₄ d →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ N = a^2 + b^2

lemma pair_term {d e N : ℕ} (h : d * e = N) (hn : N%4 = 1) :
    (if d^2 < N ∨ (d^2 = N ∧ d%4 = 3) then χ₄ d else 0) +
    (if e^2 < N ∨ (e^2 = N ∧ e%4 = 3) then χ₄ e else 0) =
    χ₄ d - (if d^2 = N then 1 else 0) := by
  have h1 : d%4 = 1 ∧ e%4 = 1 ∨ d%4 = 3 ∧ e%4 = 3 := by
    rw [← h, Nat.mul_mod] at hn
    have hd := Nat.mod_lt d (by decide : 0 < 4)
    have he := Nat.mod_lt e (by decide : 0 < 4)
    interval_cases d%4 <;> interval_cases e%4 <;> norm_num at *
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by simp [← h, hz] at hn
  have he : 0 < e := Nat.pos_of_ne_zero fun hz => by simp [← h, hz] at hn
  have heq : χ₄ d = χ₄ e := by
    rcases h1 with ⟨u,v⟩ | ⟨u,v⟩
    · rw [χ₄_nat_one_mod_four u, χ₄_nat_one_mod_four v]
    · rw [χ₄_nat_three_mod_four u, χ₄_nat_three_mod_four v]
  rcases lt_trichotomy d e with hlt | rfl | hgt
  · have hl : d^2 < N := by nlinarith
    have hg : N < e^2 := by nlinarith
    simp [hl, hl.ne, hg.not_gt, hg.ne']
  · have hh : d^2 = N := by simpa [pow_two] using h
    rcases h1 with ⟨u,_⟩ | ⟨u,_⟩
    · simp [hh, u, χ₄_nat_one_mod_four u]
    · norm_num [hh, u, χ₄_nat_three_mod_four u]
  · have hl : e^2 < N := by nlinarith
    have hg : N < d^2 := by nlinarith
    simp [hl, hg.not_gt, hg.ne', heq]

lemma hyperbola {N : ℕ} (hn : N%4 = 1) :
    2 * (∑ d ∈ N.divisors,
      if d^2 < N ∨ (d^2 = N ∧ d%4 = 3) then χ₄ d else 0) =
    (∑ d ∈ N.divisors, χ₄ d) - (if N.sqrt^2 = N then 1 else 0) := by
  let term := fun d : ℕ =>
    if d^2 < N ∨ (d^2 = N ∧ d%4 = 3) then χ₄ d else 0
  have diag : (∑ d ∈ N.divisors, if d^2 = N then (1 : ℤ) else 0) =
      if N.sqrt^2 = N then 1 else 0 := by
    rw [sum_eq_single N.sqrt]
    · intro d hd hne
      exact if_neg fun h => hne (by rw [← h, Nat.sqrt_eq'])
    · intro h
      apply if_neg
      intro he
      apply h
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      exact ⟨N.sqrt, by rw [← pow_two, he]⟩
  rw [two_mul, ← diag, ← sum_sub_distrib]
  calc
    _ = (∑ d ∈ N.divisors, term d) + ∑ d ∈ N.divisors, term (N/d) := by
      rw [Nat.sum_div_divisors]
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d hd =>
        pair_term (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1) hn


lemma shift_sum {n k : ℕ} (hk : k ≤ n) :
    let N := 4 * (n-k) + 1
    2 * (∑ d ∈ range ((4*n+1).sqrt + 1),
      if 4*k ≡ 4*n+1 [MOD d] ∧
          (4*k + d^2 < 4*n+1 ∨ (4*k + d^2 = 4*n+1 ∧ d%4 = 3))
      then χ₄ d else 0) =
    (∑ d ∈ N.divisors, χ₄ d) - (if N.sqrt^2 = N then 1 else 0) := by
  intro N
  have hn : N%4 = 1 := by unfold N; omega
  rw [← hyperbola hn, ← sum_filter, ← sum_filter]
  congr 2
  ext d
  simp only [mem_filter, mem_range, Nat.mem_divisors,
    Nat.modEq_iff_dvd' (show 4*k ≤ 4*n+1 by omega)]
  have he : 4*n+1-4*k = N := by unfold N; omega
  rw [he]
  have hs : d^2 ≤ N → d ≤ (4*n+1).sqrt := by
    intro h
    exact Nat.le_sqrt'.mpr (by omega)
  omega

lemma triangular_of_ordered {r a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : 4*r+1 = a^2+b^2) :
    ∃ y z : ℕ, y < z ∧ r = y*(y+1)/2 + z*(z+1)/2 := by
  let y := (b-a)/2
  have hb : b = 2*y+a+1 := by
    have h1 := Nat.two_dvd_mul_add_one a
    have h2 := Nat.two_dvd_mul_add_one b
    rw [Nat.mul_add, Nat.mul_one, ← pow_two] at h1 h2
    unfold y
    omega
  refine ⟨y, y+a, by omega, ?_⟩
  have h1 := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one y)
  have h2 := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (y+a))
  rw [hb] at h
  nlinarith

lemma positive_summand {α : Type} {s : Finset α} {f : α → ℤ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

theorem main : H1 → H2 → OMA.R_oeis_a306227_R1.H2 := by
  intro hpos hsquares n hn _
  specialize hpos n hn
  let S := ((range 2) ×ˢ (range ((n.sqrt).sqrt + 1))).filter
    fun a => a.1 ≤ a.2 ∧ a.1 + a.2 ^ 4 ≤ n
  let C := fun (d : ℕ) (a : ℕ × ℕ) =>
    let b := 4 * (a.1 + a.2 ^ 4)
    b ≡ 4*n+1 [MOD d] ∧
      (b + d^2 < 4*n+1 ∨ (b + d^2 = 4*n+1 ∧ d%4 = 3))
  classical
  have hsum : 0 < ∑ a ∈ S, ∑ d ∈ range ((4*n+1).sqrt + 1),
      if C d a then χ₄ d else 0 := by
    rw [sum_comm]
    change 0 < ∑ d ∈ range ((4*n+1).sqrt + 1), χ₄ d * ((S.filter (C d)).card : ℤ) at hpos
    convert hpos using 1
    apply sum_congr rfl
    intro d hd
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨⟨w,x⟩, hmem, hlocal⟩ := positive_summand hsum
  obtain ⟨hmem, hwx, hle⟩ := mem_filter.mp hmem
  have hw : w ≤ 1 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hmem).1)
  let r := n - (w + x ^ 4)
  have hEq := shift_sum hle
  have hh : (if (4*r+1).sqrt^2 = 4*r+1 then (1 : ℤ) else 0) <
      ∑ d ∈ (4*r+1).divisors, χ₄ d := by
    apply sub_pos.mp
    rw [← hEq]
    exact mul_pos (by decide) hlocal
  obtain ⟨a,b,ha,hb,h⟩ := hsquares (4*r+1) (by omega) hh
  have ht : ∃ y z : ℕ, y < z ∧ r = y*(y+1)/2 + z*(z+1)/2 := by
    rcases le_total a b with hle' | hle'
    · exact triangular_of_ordered ha hle' h
    · exact triangular_of_ordered hb hle' (by rw [add_comm (b^2), ← h])
  obtain ⟨y,z,hyz,hr⟩ := ht
  refine ⟨w,x,y,z,hw,hwx,hyz,?_⟩
  change w + x^4 ≤ n at hle
  unfold r at hr
  omega

end OMA.R_oeis_a306227_R1_H2_R2
