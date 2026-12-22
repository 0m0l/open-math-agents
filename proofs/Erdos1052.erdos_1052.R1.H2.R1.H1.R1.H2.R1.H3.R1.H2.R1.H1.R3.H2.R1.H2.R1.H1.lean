import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R3.H2.R1.H2.R1.H1
-- Credit: @Deldor14
/-!
We implement the terminal-prime argument outlined by @kaleidoKurt in the
parent reduction. The unitary balance gives a squarefree odd seed. Each
discarded prime has successor twice an even power of five, so their whole
product divides 4^h - 1.
-/

open scoped Classical
open Finset

private theorem terminalFive {p h : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : p ∣ 25 ^ h + 1)
    (ht : ¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1) :
    p ∣ 4 ^ h - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have neg : (25 : ZMod p) ^ h = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have m4 : p % 4 ≠ 3 := by
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p) (y := (5 : ZMod p)^h)
    rw [← pow_mul, mul_comm h, pow_mul, show (5 : ZMod p)^2 = 25 by norm_num, neg]
  have oddp := hp.eq_two_or_odd.resolve_left ho
  have hpos := hp.two_le
  have ne3 : p ≠ 3 := by omega
  have eqhalf : (p+1)/2 * 2 = p+1 := by omega
  have half : (p+1)/2 = 5 ^ ((p+1)/2).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro r hr hrp
    by_contra rn
    exact ht ⟨r, hr, by rintro rfl; omega, rn,
      eqhalf ▸ dvd_mul_of_dvd_left hrp 2⟩
  let k := ((p+1)/2).primeFactorsList.length
  have eq : 2 * 5^k = p+1 := by rw [mul_comm, ← half, eqhalf]
  have evenK : Even k := by
    rcases Nat.even_or_odd k with he | ⟨u, hu⟩
    · exact he
    have bad : 3 ∣ p := by
      apply (ZMod.natCast_eq_zero_iff p 3).mp
      have c := congrArg (fun z : ℕ => (z : ZMod 3)) eq
      push_cast at c
      rw [hu, pow_succ, pow_mul, show (5 : ZMod 3)^2 = 1 by decide, one_pow, one_mul,
        show (2 : ZMod 3)*5 = 1 by decide] at c
      exact add_right_cancel (c.symm.trans (zero_add _).symm)
    exact (ne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp bad).symm).elim
  have ueq : (2 : ZMod p) * 5 ^ k = 1 := by
    have c := congrArg (fun z : ℕ => (z : ZMod p)) eq
    push_cast at c
    simpa using c
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow h 4 (by decide) : 1 ≤ 4 ^ h)]
  push_cast
  apply sub_eq_zero.mpr
  have poweq : ((5 : ZMod p)^k)^(2*h) = 1 := by
    rw [← pow_mul, mul_comm k, pow_mul, pow_mul, show (5 : ZMod p)^2 = 25 by norm_num,
      neg, evenK.neg_one_pow]
  calc
    (4 : ZMod p)^h = (2 : ZMod p)^(2*h) := by rw [pow_mul]; norm_num
    _ = ((2 : ZMod p)*5^k)^(2*h) := by rw [mul_pow, poweq, mul_one]
    _ = 1 := by rw [ueq, one_pow]

private theorem oddSeedFive {n h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 2*h) :
    Squarefree ((25^h+1)/2) ∧ (25^h+1)/2 % 2 = 1 ∧ 2*((25^h+1)/2) = 25^h+1 := by
  have m4 : 25^h % 4 = 1 := by
    clear he
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ, Nat.mul_mod, ih]
  have id2 : 2*((25^h+1)/2) = 25^h+1 := by omega
  have odd : (25^h+1)/2 % 2 = 1 := by omega
  have mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, dvd_trans (dvd_pow_self 5 (by decide : 2 ≠ 0)) ((hu 5).mpr rfl).2.2, hn.2.ne'⟩
  have dv : (25^h+1)/2 ∣ n := by
    have d : 1 + 5^n.factorization 5 ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact dvd_prod_of_mem (fun p => 1 + p^n.factorization p) mem
    rw [he, pow_mul, show (5:ℕ)^2 = 25 by decide, add_comm, ← id2] at d
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, odd, id2⟩
  intro p hp dp
  have d0 := dvd_trans (dvd_mul_right p p) dp
  have h2 : p ≠ 2 := by rintro rfl; omega
  have h5 := (hu p).mp ⟨hp, h2, by rw [pow_two]; exact dp.trans dv⟩
  subst p
  have m25 : 25 ∣ 25^h+1 := id2 ▸ dvd_mul_of_dvd_right dp 2
  cases h with
  | zero => norm_num at m25
  | succ h =>
    have mm := (Nat.dvd_add_right (dvd_pow_self 25 (Nat.succ_ne_zero h))).mp m25
    norm_num at mm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro n h hn hu he hh
  obtain ⟨sq, odd, twice⟩ := oddSeedFive hn hu he
  let S := ((25^h+1)/2).primeFactors
  let good := fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p+1
  let G := ∏ p ∈ S with good p, p
  let T := ∏ p ∈ S with ¬ good p, p
  have prod : G*T = (25^h+1)/2 :=
    (prod_filter_mul_prod_filter_not S good (fun p => p)).trans
      (Nat.prod_primeFactors_of_squarefree sq)
  have big : 1 < 4^h := one_lt_pow₀ (by decide : 1 < (4:ℕ)) (by omega)
  have bound : T ∣ 4^h-1 := by
    refine dvd_trans (prod_dvd_prod_of_subset _ (4^h-1).primeFactors (fun p => p) ?_)
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    obtain ⟨mem, bad⟩ := mem_filter.mp hp
    obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp mem
    have ne : p ≠ 2 := by rintro rfl; omega
    exact Nat.mem_primeFactors.mpr ⟨pr, terminalFive pr ne (twice ▸ dvd_mul_of_dvd_right d 2) bad,
      by omega⟩
  have le : T ≤ 4^h := le_trans (Nat.le_of_dvd (by omega) bound) (Nat.sub_le _ _)
  change 6^h < 2*G
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4^h by omega)
  calc
    6^h * 4^h = 24^h := by rw [← mul_pow, show (6:ℕ)*4 = 24 by decide]
    _ ≤ 25^h := Nat.pow_le_pow_left (by decide) _
    _ < 25^h+1 := Nat.lt_succ_self _
    _ = 2*G*T := by rw [mul_assoc, prod, twice]
    _ ≤ 2*G*4^h := Nat.mul_le_mul_left _ le
