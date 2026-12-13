import OMAReductions.R_oeis_a330777_R1
import Mathlib

namespace OMA.LucasDivisorCountH1

open OMA.S_oeis_a330777
open scoped goldenRatio

private theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hn' =>
    change 0 < lucas (n + 1) + lucas n
    omega

private theorem lucas_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) : lucas a < lucas b := by
  have mono : StrictMono (fun n => lucas (n + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact Nat.lt_add_of_pos_right (lucas_pos n)
  have hab' : a - 1 < b - 1 := by omega
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b)]
    using mono hab'

private theorem lucas_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (lucas_lt ha h).le

private theorem lucas_lt_of_add_two_le {a b : ℕ} (hab : a + 2 ≤ b) :
    lucas a < lucas b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (show lucas 0 < lucas 2 by decide).trans_le (lucas_le (by decide) hab)
  · exact lucas_lt ha (by omega)

/-- Binet's formula, as used in the reduction's Lucas product identity. -/
private theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simpa only [lucas, Nat.cast_one, pow_one] using Real.goldenRatio_add_goldenConj.symm
  | more n hn hn' =>
    change ((lucas (n + 1) + lucas n : ℕ) : ℝ) = _
    rw [Nat.cast_add, hn', hn, pow_add φ n 2, pow_add ψ n 2, Real.goldenRatio_sq,
      Real.goldenConj_sq, pow_succ φ n, pow_succ ψ n]
    ring

private theorem lucas_mul_of_even {a : ℕ} (ha : Even a) (r : ℕ) :
    lucas a * lucas (a + r) = lucas (a + a + r) + lucas r := by
  have cross : φ ^ a * ψ ^ a = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ha.neg_one_pow]
  have h : (lucas a : ℝ) * (lucas (a + r) : ℝ) =
      (lucas (a + a + r) : ℝ) + (lucas r : ℝ) := by
    simp only [lucas_binet, pow_add]
    linear_combination (φ ^ r + ψ ^ r) * cross
  exact_mod_cast h

private theorem lucas_dvd_odd_multiple {a : ℕ} (ha : Even a) (k : ℕ) :
    lucas a ∣ lucas ((2 * k + 1) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let r := (2 * k + 1) * a
    rw [show (2 * (k + 1) + 1) * a = a + a + r by dsimp [r]; ring]
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [← lucas_mul_of_even ha r]
    exact dvd_mul_right _ _

private theorem lucas_twice_dvd {a m : ℕ} (hm : Odd m) (hd : a ∣ m) :
    lucas (2 * a) ∣ lucas (2 * m) := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hm).2
  rw [hj, show 2 * (a * (2 * j + 1)) = (2 * j + 1) * (2 * a) by ring]
  exact lucas_dvd_odd_multiple (even_two_mul a) j

/-- The product lies between two consecutive Lucas numbers. -/
private theorem lucas_twice_mul_between {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lucas (2 * (a + b)) < lucas (2 * a) * lucas (2 * b) ∧
      lucas (2 * a) * lucas (2 * b) < lucas (2 * (a + b) + 1) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm b a, mul_comm (lucas (2 * b)) (lucas (2 * a))] using
      this hb ha (by omega : b ≤ a)
  let r := 2 * b - 2 * a
  have hr : 2 * a + r = 2 * b := by dsimp [r]; omega
  have hprod := lucas_mul_of_even (even_two_mul a) r
  rw [hr, add_assoc, hr, ← Nat.mul_add] at hprod
  have hsmall : lucas r < lucas (2 * (a + b) - 1) :=
    lucas_lt_of_add_two_le (by dsimp [r]; omega)
  have recurrence (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl
  have hnext := recurrence (2 * (a + b) - 1)
  rw [show 2 * (a + b) - 1 + 2 = 2 * (a + b) + 1 by omega,
    show 2 * (a + b) - 1 + 1 = 2 * (a + b) by omega] at hnext
  rw [hprod, hnext]
  exact ⟨Nat.lt_add_of_pos_right (lucas_pos r), Nat.add_lt_add_left hsmall _⟩

private theorem lucas_twice_mul_ne {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lucas (2 * a) * lucas (2 * b) ≠ lucas (2 * c) := by
  obtain ⟨hlo, hhi⟩ := lucas_twice_mul_between ha hb
  intro he
  rw [he] at hlo hhi
  by_cases h : c ≤ a + b
  · exact (not_le_of_gt hlo) (lucas_le (by omega) (by omega))
  · exact (not_le_of_gt hhi) (lucas_le (by omega) (by omega))

private theorem three_mul_le_of_proper_dvd {d m : ℕ} (hm : Odd m) (hd : d ∣ m)
    (hlt : d < m) : 3 * d ≤ m := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 1 := by
    rintro rfl
    simp at hlt
  have hk3 : 3 ≤ k := by
    obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hm).2
    omega
  simpa only [mul_comm 3 d] using Nat.mul_le_mul_left d hk3

end OMA.LucasDivisorCountH1

open OMA.LucasDivisorCountH1 OMA.S_oeis_a330777 in
theorem OMA.solution : OMA.R_oeis_a330777_R1.H1 := by
  intro m hm hm₂ hmp
  have hmpos : 0 < m := by omega
  let N := lucas (2 * m)
  let D := m.divisors
  let f (d : ℕ) := lucas (2 * d)
  let g (d : ℕ) := N / f d
  let s := D.image f
  let t := D.image g
  have hN : N ≠ 0 := (lucas_pos _).ne'
  have hpos {d : ℕ} (hd : d ∈ D) : 0 < d := Nat.pos_of_mem_divisors hd
  have hdvd {d : ℕ} (hd : d ∈ D) : f d ∣ N := lucas_twice_dvd hm (Nat.mem_divisors.mp hd).1
  have hquot {d : ℕ} (hd : d ∈ D) : g d * f d = N := Nat.div_mul_cancel (hdvd hd)
  have hf : StrictMonoOn f (↑D) := by
    intro a ha b hb hab
    have := hpos ha
    exact lucas_lt (by omega) (by omega)
  have hg : Set.InjOn g (↑D) := by
    intro a ha b hb he
    exact hf.injOn ha hb ((Nat.div_eq_iff_eq_of_dvd_dvd hN (hdvd ha) (hdvd hb)).mp he)
  -- An intersection would express L(2m) as a product of two even-indexed Lucas numbers.
  have hdisjoint : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hy
    apply lucas_twice_mul_ne (hpos ha) (hpos hb) hmpos
    change f a * f b = N
    rw [← he]
    exact hquot hb
  have hsub : s ∪ t ⊆ N.divisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨hdvd hd, hN⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdvd hd), hN⟩
  have hcard : (2 * m).divisors.card = (s ∪ t).card := by
    have hs : s.card = D.card := Finset.card_image_of_injOn hf.injOn
    have ht : t.card = D.card := Finset.card_image_of_injOn hg
    rw [hm.coprime_two_left.card_divisors_mul, Finset.card_union_of_disjoint hdisjoint, hs, ht]
    change 2 * D.card = D.card + D.card
    exact two_mul _
  obtain ⟨a, ha, ha₂, ham⟩ := Nat.exists_dvd_of_not_prime2 hm₂ hmp
  have hapos : 0 < a := by omega
  have haD : a ∈ D := Nat.mem_divisors.mpr ⟨ha, hmpos.ne'⟩
  have haodd : Odd a := by
    obtain ⟨k, hk⟩ := ha
    rw [hk] at hm
    exact (Nat.odd_mul.mp hm).1
  have hthree : 3 ∣ f a := lucas_twice_dvd (a := 1) haodd (one_dvd a)
  let x := f a / 3
  have hxmul : x * 3 = f a := Nat.div_mul_cancel hthree
  have hxnot_s : x ∉ s := by
    intro hx
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hx
    apply lucas_twice_mul_ne (hpos hd) (by decide : 0 < 1) hapos
    change f d * 3 = f a
    rw [he]
    exact hxmul
  have hxnot_t : x ∉ t := by
    intro hx
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hx
    by_cases hdm : d = m
    · subst d
      have hgm : g m = 1 := Nat.div_self (lucas_pos (2 * m))
      rw [he.symm.trans hgm, one_mul] at hxmul
      exact (lucas_lt (a := 2) (b := 2 * a) (by decide) (by omega)).ne hxmul
    · have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hdlt : d < m := (Nat.le_of_dvd hmpos hd_dvd).lt_of_ne hdm
      -- Both indices arise from proper divisors bounded by m / 3.
      have habound := three_mul_le_of_proper_dvd hm ha ham
      have hdbound := three_mul_le_of_proper_dvd hm hd_dvd hdlt
      have hbound : 2 * (a + d) + 1 ≤ 2 * m := by omega
      have hlt : f a * f d < N :=
        (lucas_twice_mul_between hapos (hpos hd)).2.trans_le (lucas_le (by omega) hbound)
      have hle : x * f d ≤ f a * f d := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      have heq : x * f d = N := by simpa only [he] using hquot hd
      exact (hle.trans_lt hlt).ne heq
  have hxmem : x ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hthree).trans (hdvd haD), hN⟩
  have hstrict : s ∪ t ⊂ N.divisors :=
    (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨x, hxmem, fun h => (Finset.mem_union.mp h).elim hxnot_s hxnot_t⟩
  exact (hcard.trans_lt (Finset.card_lt_card hstrict)).ne
