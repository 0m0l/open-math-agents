import OMAStatements.S_mo_221091
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_221091

namespace OMA.P_mo_221091

lemma relation (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (Set.mem_range_self (f := higmanRel) i)
  apply eq_of_mul_inv_eq_one
  simpa only [higmanRel, map_mul, map_inv, map_pow, higmanGen, PresentedGroup.of] using h

lemma iterate_conj {G : Type*} [Group G] {x y : G} (h : x * y * x⁻¹ = y ^ 2)
    (k : ℕ) : x ^ k * y * (x ^ k)⁻¹ = y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ =
          MulAut.conj x (x ^ k * y * (x ^ k)⁻¹) := by
            simp only [MulAut.conj_apply, pow_succ', mul_inv_rev, mul_assoc]
      _ = y ^ (2 ^ (k + 1)) := by
        rw [ih, map_pow, MulAut.conj_apply, h, ← pow_mul, pow_succ']

lemma image_relation {G : Type*} [Group G] (φ : HigmanGroup →* G) (i : Fin 4) :
    φ (higmanGen i) * φ (higmanGen (i + 1)) * (φ (higmanGen i))⁻¹ =
      φ (higmanGen (i + 1)) ^ 2 := by
  simpa only [map_mul, map_inv, map_pow] using congrArg φ (relation i)

lemma eq_one_of_eq_square {G : Type*} [Group G] {x : G} (h : x = x ^ 2) : x = 1 := by
  apply mul_left_cancel (a := x)
  simpa only [pow_two, mul_one] using h.symm

lemma collapse {G : Type*} [Group G] (φ : HigmanGroup →* G)
    (h : ∃ i : Fin 4, φ (higmanGen i) = 1) (g : HigmanGroup) : φ g = 1 := by
  obtain ⟨i, hi⟩ := h
  have next (j : Fin 4) (hj : φ (higmanGen j) = 1) : φ (higmanGen (j + 1)) = 1 := by
    apply eq_one_of_eq_square
    simpa [hj] using image_relation φ j
  have h1 := next i hi
  have h2 := next (i + 1) h1
  have h3 := next ((i + 1) + 1) h2
  have hall : ∀ j : Fin 4, φ (higmanGen j) = 1 := by
    intro j
    fin_cases i <;> fin_cases j <;> first | exact hi | exact h1 | exact h2 | exact h3
  have he : φ = 1 := PresentedGroup.ext (fun j => hall j)
  rw [he]
  rfl

lemma finite_image {G : Type*} [Group G] [Fintype G] (φ : HigmanGroup →* G) :
    ∃ i : Fin 4, φ (higmanGen i) = 1 := by
  classical
  by_contra hn
  let a (i : Fin 4) := φ (higmanGen i)
  let P (p : ℕ) := p.Prime ∧ ∃ i : Fin 4, p ∣ orderOf (a i)
  have hex : ∃ p, P p := by
    have hne : orderOf (a 0) ≠ 1 := fun h => hn ⟨0, orderOf_eq_one_iff.mp h⟩
    exact ⟨_, Nat.minFac_prime hne, 0, Nat.minFac_dvd _⟩
  let p := Nat.find hex
  obtain ⟨hp, j, hj⟩ : P p := Nat.find_spec hex
  have pred : ∀ j : Fin 4, ∃ i : Fin 4, i + 1 = j := by decide
  obtain ⟨i, rfl⟩ := pred j
  let m := orderOf (a i)
  let y := a (i + 1)
  have hmpos : 0 < m := orderOf_pos _
  have hpow : y = y ^ (2 ^ m) := by
    simpa only [m, a, y, pow_orderOf_eq_one, inv_one, one_mul, mul_one] using
      iterate_conj (image_relation φ i) m
  have htwo : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (by positivity)
  have hsplit : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel htwo
  have hy : y ^ (2 ^ m - 1) = 1 := by
    apply mul_right_cancel (b := y)
    calc
      y ^ (2 ^ m - 1) * y = y ^ (2 ^ m) := by rw [← pow_succ, hsplit]
      _ = 1 * y := by rw [one_mul, ← hpow]
  have hd : p ∣ 2 ^ m - 1 := hj.trans (orderOf_dvd_of_pow_eq_one hy)
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ^ m = 1 := by
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hsplit
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hzero, zero_add]
      using he.symm
  have hz0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hmpos)] at hz
    exact zero_ne_one hz
  have hz1 : (2 : ZMod p) ≠ 1 := by
    intro h
    have h' : (1 : ZMod p) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using h
    exact one_ne_zero (add_left_cancel h')
  let d := orderOf (2 : ZMod p)
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one hz
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hz0
  have hdne : d ≠ 1 := fun h => hz1 (orderOf_eq_one_iff.mp h)
  let q := d.minFac
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqp : q < p := by
    have hp2 := hp.two_le
    have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) (hqd.trans hdp)
    omega
  exact Nat.find_min hex hqp ⟨Nat.minFac_prime hdne, i, hqd.trans hdm⟩

end OMA.P_mo_221091

open OMA.P_mo_221091

theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  refine ⟨relation, fun i k => iterate_conj (relation i) k, ?_, ?_, ?_⟩
  · intro K _ φ h g
    exact collapse φ h g
  · intro A _ φ g
    apply collapse φ _ g
    refine ⟨1, eq_one_of_eq_square ?_⟩
    simpa [mul_comm, mul_left_comm, mul_assoc] using image_relation φ 0
  · intro H _ _ φ g
    exact collapse φ (finite_image φ) g
