import OMAReductions.R_oeis_a131280_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Octahedral residues give cancellation for dyadic roots.

-- The division by three in the octahedral exponent is exact.
private lemma triple_oct (x : ℕ) : 3 * (x * (2 * x^2 + 1) / 3) = x * (2 * x^2 + 1) := by
  apply Nat.mul_div_cancel'
  apply Nat.modEq_zero_iff_dvd.mp
  have h : x ≡ x % 3 [MOD 3] := by simp [Nat.ModEq]
  refine (h.mul (((h.pow 2).mul_left 2).add_right 1)).trans ?_
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with e | e | e <;> rw [e] <;> decide

-- After clearing the denominator the difference factors as x-y times
-- an odd integer. Write that identity additively to stay in the naturals.
private lemma oct_inj (k x y : ℕ)
    (h : x * (2*x^2+1) / 3 ≡ y * (2*y^2+1) / 3 [MOD 2^k]) :
    x ≡ y [MOD 2^k] := by
  let T := 2 * (x^2 + x*y + y^2) + 1
  have ht : Nat.Coprime 2 T := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold T; omega)
  have hc := h.mul_left 3
  rw [triple_oct, triple_oct] at hc
  have he : x*(2*x^2+1) + y*T = y*(2*y^2+1) + x*T := by unfold T; ring
  have hm := hc.add_right (y*T)
  rw [he] at hm
  exact (Nat.ModEq.add_left_cancel' _ hm).cancel_right_of_coprime (ht.pow_left k).gcd_eq_one

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H1 := by
  intro k z hz hne
  let f : Fin (2^k) → Fin (2^k) := fun i =>
    ⟨(i.val * (2*i.val^2+1) / 3) % (2^k), Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := oct_inj k i.val j.val (congrArg Fin.val h)
    exact Fin.ext (e.eq_of_lt_of_lt i.isLt j.isLt)
  calc
    _ = ∑ j : Fin (2^k), z^j.val :=
      Fintype.sum_bijective f (Finite.injective_iff_bijective.mp inj) _ _
        (fun i => pow_eq_pow_mod _ hz)
    _ = ∑ j ∈ Finset.range (2^k), z^j := Fin.sum_univ_eq_sum_range (fun j => z^j) _
    _ = 0 := by
      have h := geom_sum_mul z (2^k)
      rw [hz, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
