import OMAStatements.S_mo_277317
import Mathlib

namespace OMA.P_mo_277317
open OMA.S_mo_277317

instance zz (R : CommRingF2) : Zero R.Carrier := ⟨R.zero⟩
instance aa (R : CommRingF2) : Add R.Carrier := ⟨R.add⟩
instance nn (R : CommRingF2) : Neg R.Carrier := ⟨id⟩

instance acg (R : CommRingF2) : AddCommGroup R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sum_eq (R : CommRingF2) (F : ℕ → R.Carrier) (n : ℕ) :
    sumUpToR R F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpToR]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem mul_zero' (R : CommRingF2) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

theorem frob (R : CommRingF2) (p : ℕ → R.Carrier) (k : ℕ) :
    polyMul R p p (2 * k + 1) = R.zero ∧ polyMul R p p (2 * k) = R.mul (p k) (p k) := by
  constructor
  · rw [polyMul, sum_eq, show 2 * k + 1 + 1 = (k + 1) + (k + 1) by ring, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (k + 1), R.mul (p (k + 1 + x)) (p (2 * k + 1 - (k + 1 + x))) =
        ∑ x ∈ Finset.range (k + 1), R.mul (p x) (p (2 * k + 1 - x)) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [R.mul_comm]
      congr 2 <;> omega
    rw [this]
    exact R.add_self _
  · rw [polyMul, sum_eq, show 2 * k + 1 = k + (k + 1) by ring, Finset.sum_range_add,
      Finset.sum_range_succ']
    have : ∑ x ∈ Finset.range k, R.mul (p (k + (x + 1))) (p (k + (k + 1) - 1 - (k + (x + 1)))) =
        ∑ x ∈ Finset.range k, R.mul (p x) (p (k + (k + 1) - 1 - x)) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [R.mul_comm]
      congr 2 <;> omega
    have e1 : k + (k + 1) - 1 = 2 * k := by omega
    rw [e1] at this
    rw [this, Nat.add_zero, show 2 * k - k = k by omega]
    show R.add (∑ x ∈ Finset.range k, R.mul (p x) (p (2 * k - x)))
      (R.add (∑ x ∈ Finset.range k, R.mul (p x) (p (2 * k - x))) (R.mul (p k) (p k))) = _
    rw [← R.add_assoc, R.add_self, R.zero_add]

theorem notpow (m d : ℕ) (h1 : 2 ^ m < d) (h2 : d < 2 ^ (m + 1)) : ¬ IsPow2 d := by
  rintro ⟨j, rfl⟩
  have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

theorem moore (R : CommRingF2) (xs : List R.Carrier) :
    ∀ d, ¬ IsPow2 d → moorePoly R xs d = R.zero := by
  induction xs with
  | nil =>
    intro d hd
    have : d ≠ 1 := fun h => hd ⟨0, by simp [h]⟩
    simp [moorePoly, this]
  | cons a xs ih =>
    intro d hd
    simp only [moorePoly, polyAdd, polyScale]
    rw [ih d hd, mul_zero']
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [(frob R _ k).2, ih k (fun ⟨j, hj⟩ => hd ⟨j + 1, by rw [hj]; ring⟩), R.zero_mul,
        R.add_zero]
    · rw [(frob R _ k).1, R.add_zero]

def Good (R : CommRingF2) (r : ℕ) (W : ℕ → R.Carrier) : Prop :=
  ∀ i, (0 < i ∧ i < 2 ^ r) ∨ (2 ^ r < i ∧ i < 2 ^ r + 2 ^ (r - 1)) → W i = R.zero

theorem block (R : CommRingF2) (r : ℕ) (xs : List R.Carrier) (hl : xs.length = r + 1) :
    (∀ i : Nat, 0 < i → i < 2 ^ r → swBlock R xs i = R.zero) ∧
    (2 ≤ r → ∀ i : Nat, 2 ^ r < i → i < 2 ^ r + 2 ^ (r - 1) → swBlock R xs i = R.zero) := by
  have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  refine ⟨fun i h1 h2 => ?_, fun hr i h1 h2 => ?_⟩
  · rw [swBlock, hl]
    exact moore R xs _ (notpow r _ (by omega) (by omega))
  · rw [swBlock, hl]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hq : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    simp only [Nat.add_sub_cancel] at h2
    exact moore R xs _ (notpow s _ (by omega) (by omega))

theorem good_mul (R : CommRingF2) (r : ℕ) (w W : ℕ → R.Carrier) (hw : Good R r w)
    (hW : Good R r W) : Good R r (polyMul R w W) := by
  intro i hi
  have hle : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [polyMul, sum_eq]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hk2 : (0 < k ∧ k < 2 ^ r) ∨ (2 ^ r < k ∧ k < 2 ^ r + 2 ^ (r - 1))
  · rw [hw k hk2, R.zero_mul]; rfl
  · rw [hW (i - k) (by omega), mul_zero']; rfl

end OMA.P_mo_277317

open OMA.S_mo_277317 OMA.P_mo_277317 in
/-- Model the char-2 ring additively as a Mathlib group, prove Frobenius by pairing reflected terms, Dickson support on powers of two by induction, and gap vanishing of Whitney products since two nonzero degrees ≥ 2^r overshoot the gap. -/
theorem OMA.solution : type_of% @OMA.S_mo_277317.main := by
  refine ⟨frob, moore, block, ?_⟩
  intro R r hr blocks hb i hi1 hi2
  have hgood : ∀ bs : List (List R.Carrier), (∀ xs ∈ bs, xs.length = r + 1) →
      Good R r (whitneyProd R (bs.map (swBlock R))) := by
    intro bs
    induction bs with
    | nil =>
      intro _ j hj
      have : 0 < 2 ^ r := by positivity
      have : j ≠ 0 := by omega
      simp [whitneyProd, this]
    | cons xs bs ih =>
      intro h
      simp only [List.map_cons, whitneyProd]
      apply good_mul
      · have hbk := block R r xs (h xs (by simp))
        intro j hj
        rcases hj with hj | hj
        · exact hbk.1 j hj.1 hj.2
        · exact hbk.2 hr j hj.1 hj.2
      · exact ih (fun ys hys => h ys (by simp [hys]))
  have h0 := hgood blocks hb i (Or.inr ⟨hi1, hi2⟩)
  refine ⟨h0, fun HX zX fstar hinj hz wE hwE => hinj _ _ (by rw [hwE, h0, hz])⟩
