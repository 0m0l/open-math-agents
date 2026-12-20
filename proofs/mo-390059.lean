import OMAStatements.S_mo_390059
import Mathlib

namespace OMA.P_mo_390059
open OMA.S_mo_390059

theorem list_sum_eq (l : ℕ) (f : ℕ → ℕ) :
    ((List.range l).map f).sum = ∑ i ∈ Finset.range l, f i := by
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

theorem countP_eq (l : ℕ) (p : ℕ → Bool) :
    (List.range l).countP p = ∑ i ∈ Finset.range l, if p i then 1 else 0 := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp

theorem sum_range_zmod (l : ℕ) [NeZero l] (g : ZMod l → ℤ) :
    ∑ i ∈ Finset.range l, g i = ∑ x : ZMod l, g x := by
  refine Finset.sum_nbij' (fun i => (i : ZMod l)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simp [ZMod.val_lt]
  · intro i hi
    have hi2 : i < l := by simpa using hi
    simp [ZMod.val_cast_of_lt hi2]
  · intro x _; simp
  · intros; rfl

theorem countY_int (l x : ℕ) [NeZero l] :
    (countY l x : ℤ) = ∑ y : ZMod l, if y ^ 2 = (x : ZMod l) ^ 3 - x then 1 else 0 := by
  unfold countY
  rw [countP_eq]
  push_cast
  rw [← sum_range_zmod l (fun y => if y ^ 2 = (x : ZMod l) ^ 3 - x then 1 else 0)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  apply propext
  rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  constructor
  · intro h; rw [sq, pow_succ, sq]; linear_combination h
  · intro h; rw [sq, pow_succ, sq] at h; linear_combination h

theorem card_sqrts_int (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (c : ZMod l) :
    (∑ y : ZMod l, if y ^ 2 = c then (1 : ℤ) else 0) = quadraticChar (ZMod l) c + 1 := by
  have hc : ringChar (ZMod l) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hl
  rw [← quadraticChar_card_sqrts hc c, Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  rfl

theorem trace_zero (l : ℕ) (hp : l.Prime) (h3 : l % 4 = 3) : traceE l = 0 := by
  have := Fact.mk hp
  have hl : l ≠ 2 := by omega
  have hc : ringChar (ZMod l) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hl
  set χ := quadraticChar (ZMod l)
  have hneg : χ (-1) = -1 := by
    rw [quadraticChar_neg_one hc, ZMod.card]
    exact ZMod.χ₄_nat_three_mod_four h3
  have hcount : (countAffineE l : ℤ) = ∑ x : ZMod l, (χ (x ^ 3 - x) + 1) := by
    unfold countAffineE
    rw [list_sum_eq]
    push_cast
    rw [← sum_range_zmod l (fun x => χ (x ^ 3 - x) + 1)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [countY_int, card_sqrts_int l hl]
  have hS : ∑ x : ZMod l, χ (x ^ 3 - x) = 0 := by
    have h1 : ∑ x : ZMod l, χ (x ^ 3 - x) = ∑ x : ZMod l, χ ((-x) ^ 3 - (-x)) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod l)) _ _ (fun x => rfl)).symm
    have h2 : ∑ x : ZMod l, χ ((-x) ^ 3 - (-x)) = -∑ x : ZMod l, χ (x ^ 3 - x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
      rw [this, map_mul, hneg]
      ring
    linarith
  unfold traceE
  rw [hcount, Finset.sum_add_distrib, hS]
  simp [ZMod.card]

end OMA.P_mo_390059

/-- Elementary divisibility bounds plus a quadratic-character symmetry `x ↦ -x` showing the trace of `y^2 = x^3 - x` vanishes at primes `3 mod 4`, Dirichlet for infinitude, and kernel evaluation of small traces. -/
theorem OMA.solution : type_of% @OMA.S_mo_390059.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro l a hl ha
    unfold OMA.S_mo_390059.IsLOrdinary
    constructor
    · rintro h rfl; exact h (dvd_zero _)
    · rintro h ⟨k, rfl⟩
      have hk : k ≠ 0 := by rintro rfl; simp at h
      have hk2 : 1 ≤ k * k := by nlinarith [mul_self_pos.mpr hk]
      have hl' : (5 : ℤ) ≤ l := by exact_mod_cast hl
      have h5 : (l : ℤ) * l ≤ l * l * (k * k) := by nlinarith
      nlinarith
  · intro l a hl ha
    unfold OMA.S_mo_390059.IsLOrdinary
    rw [not_not]
    have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
    constructor
    · rintro ⟨k, rfl⟩
      have : k * k ≤ 4 := by nlinarith
      have hk1 : -2 ≤ k := by nlinarith
      have hk2 : k ≤ 2 := by nlinarith
      interval_cases k <;> simp <;> omega
    · rintro (h | h | h | h | h) <;> subst h
      · exact ⟨-2, by ring⟩
      · exact ⟨-1, by ring⟩
      · exact dvd_zero _
      · exact dvd_refl _
      · exact ⟨2, by ring⟩
  · intro l isSplit a hp
    cases isSplit
    · simp only [OMA.S_mo_390059.IsLOrdinary, OMA.S_mo_390059.baseChangeCoeff]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpz : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hp
      have : ((l : ℤ) ∣ a * a - 2 * l) ↔ (l : ℤ) ∣ a := by
        have e : a * a - 2 * (l : ℤ) = a * a + (l : ℤ) * (-2) := by ring
        rw [e, dvd_add_left (dvd_mul_right _ _)]
        exact ⟨fun h => (hpz.dvd_mul.mp h).elim id id, fun h => dvd_mul_of_dvd_left h _⟩
      rw [this]
    · simp [OMA.S_mo_390059.baseChangeCoeff]
  · intro l a ha
    simp only [OMA.S_mo_390059.baseChangeCoeff, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by nlinarith, ?_⟩
    have h0 : 0 ≤ a * a := mul_self_nonneg a
    nlinarith
  · intro l hp h3
    have ht := OMA.P_mo_390059.trace_zero l hp h3
    refine ⟨ht, ?_, ?_⟩
    · simp [OMA.S_mo_390059.baseChangeCoeff, ht]
    · simp [OMA.S_mo_390059.IsLOrdinary, OMA.S_mo_390059.baseChangeCoeff, ht]
  · intro N
    obtain ⟨p, hpN, hp, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := 3) (by decide) N
    have h3 : p % 4 = 3 := by
      have : ((p : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by simpa using hmod
      rw [ZMod.natCast_eq_natCast_iff'] at this
      simpa using this
    have ht := OMA.P_mo_390059.trace_zero p hp h3
    refine ⟨p, le_of_lt hpN, hp, h3, ?_⟩
    simp [OMA.S_mo_390059.IsLOrdinary, OMA.S_mo_390059.baseChangeCoeff, ht]
  · unfold OMA.S_mo_390059.IsLOrdinary
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
