import OMAStatements.S_mo_199110
import Mathlib.Data.Set.Finite.Basic

open OMA.S_mo_199110
open Lean.Grind.Semiring (natCast_zero natCast_succ natCast_add right_distrib zero_mul one_mul mul_one mul_assoc add_assoc)
open Lean.Grind.AddCommMonoid (zero_add)

theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E _ add e f hzero hadd hleft hkernel htors hunbounded hsurj
  letI : NatCast K := Lean.Grind.Semiring.natCast
  obtain ⟨a, n, ha, hn, hna⟩ := htors
  obtain ⟨x, hx⟩ := hsurj a
  have hrep (z : K) (m : ℕ) :
      f ((m : K) * z) = rep add e (f z) m := by
    induction m with
    | zero => simpa [natCast_zero, zero_mul, rep] using hzero
    | succ m ih =>
        rw [natCast_succ, right_distrib, one_mul, hadd, ih, rep]
  have hcast (m : ℕ) (hm : 0 < m) : (m : K) ≠ 0 := by
    intro hz
    obtain ⟨b, hb⟩ := hunbounded m hm
    obtain ⟨z, hz'⟩ := hsurj b
    apply hb
    rw [← hz', ← hrep, hz, zero_mul, hzero]
  have hle (i j : ℕ) (hle : i ≤ j) (he : (i : K) = (j : K)) : i = j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [natCast_add] at he
    have h := congrArg (fun t : K => -(i : K) + t) he
    rw [← add_assoc, Lean.Grind.Ring.neg_add_cancel, zero_add] at h
    have : k = 0 := Nat.eq_zero_of_not_pos (fun hp => hcast k hp h.symm)
    omega
  have hx0 : x ≠ 0 := by
    intro he
    exact ha (hx.symm.trans (he ▸ hzero))
  rcases hkernel with hall | ⟨l, hl⟩
  · exact ha (hx.symm.trans (hall x))
  let y : K := (n : K) * x
  have hy0 : y ≠ 0 := fun h =>
    (Lean.Grind.Field.of_mul_eq_zero h).elim (hcast n hn) hx0
  have hy : f y = e := by
    change f ((n : K) * x) = e
    rwa [hrep, hx]
  have hmul (m : ℕ) : f ((m : K) * y) = e := by
    induction m with
    | zero => simpa [natCast_zero, zero_mul] using hzero
    | succ m ih => rw [natCast_succ, right_distrib, one_mul, hadd, ih, hy, hleft]
  let orbit : ℕ → {z : K // z ∈ l} := fun m => ⟨(m : K) * y, hl _ (hmul m)⟩
  have hi : Function.Injective orbit := by
    intro i j hij
    have h : (i : K) * y = (j : K) * y := congrArg Subtype.val hij
    have he := congrArg (fun t : K => t * y⁻¹) h
    simp only [mul_assoc, Lean.Grind.Field.mul_inv_cancel hy0, mul_one] at he
    exact (Nat.le_total i j).elim (fun hij => hle i j hij he)
      (fun hji => (hle j i hji he.symm).symm)
  exact (Infinite.of_injective orbit hi).not_finite l.finite_toSet
