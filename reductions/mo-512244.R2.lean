import OMAStatements.S_mo_512244

/-!
Credit: @bigdegenenergy.

The unshifted map switches the square class on each nonzero step. Two steps
multiply by `a * b`, so every nonzero point has period twice `orderOf (a * b)`.
The remaining existence question only has to impose the two shifted cycles.
-/

namespace OMA.R_mo_512244_R2

open OMA.S_mo_512244 (quadraticMap hasCycleType)
open Function

/-- A maximal-order product of two nonsquares gives the unshifted long cycle. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ a b : ZMod p,
    ¬ IsSquare a → ¬ IsSquare b → orderOf (a * b) = (p - 1) / 2 →
    hasCycleType (quadraticMap a b)

/-- The open remainder: find infinitely many admissible pairs with both shifted cycles. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ a b : ZMod p, a ≠ b ∧
    ¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2 ∧
    hasCycleType (fun x => quadraticMap a b x + 1) ∧
    hasCycleType (fun x => quadraticMap b a x + 1)}.Infinite

theorem unshiftedCycle : H1 := by
  classical
  intro p hp hp₂ a b ha hb hab
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f := quadraticMap a b
  have sq0 : IsSquare (0 : ZMod p) := ⟨0, by simp⟩
  have a0 : a ≠ 0 := fun e => ha (e.symm ▸ sq0)
  have b0 : b ≠ 0 := fun e => hb (e.symm ▸ sq0)
  have f0 : f 0 = 0 := by simp [f, quadraticMap]
  have fnz (x : ZMod p) (hx : x ≠ 0) : f x ≠ 0 := by
    by_cases hs : IsSquare x
    · simpa [f, quadraticMap, hs] using mul_ne_zero a0 hx
    · simpa [f, quadraticMap, hs] using mul_ne_zero b0 hx
  have flip (x : ZMod p) : quadraticChar (ZMod p) (f x) = -quadraticChar (ZMod p) x := by
    have qa := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 ha
    have qb := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hb
    by_cases hs : IsSquare x
    · simp [f, quadraticMap, hs, map_mul, qa]
    · simp [f, quadraticMap, hs, map_mul, qb]
  have sq_flip (x : ZMod p) (hx : x ≠ 0) : IsSquare (f x) ↔ ¬ IsSquare x := by
    rw [← quadraticChar_one_iff_isSquare (fnz x hx), flip,
      ← quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)]
    omega
  have two_step (x : ZMod p) (hx : x ≠ 0) : f^[2] x = (a * b) * x := by
    change f (f x) = _
    by_cases hs : IsSquare x
    · have ht : ¬ IsSquare (f x) := fun ht => (sq_flip x hx).1 ht hs
      change quadraticMap a b (f x) = _
      rw [quadraticMap, if_neg ht]
      change b * quadraticMap a b x = _
      rw [quadraticMap, if_pos hs]
      ac_rfl
    · have ht : IsSquare (f x) := (sq_flip x hx).2 hs
      change quadraticMap a b (f x) = _
      rw [quadraticMap, if_pos ht]
      change a * quadraticMap a b x = _
      rw [quadraticMap, if_neg hs, mul_assoc]
  have iter_nz (x : ZMod p) (hx : x ≠ 0) (n : ℕ) : f^[n] x ≠ 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [iterate_succ_apply']; exact fnz _ ih
  have even_iter (x : ZMod p) (hx : x ≠ 0) (n : ℕ) :
      f^[2 * n] x = (a * b) ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply,
        two_step _ (iter_nz x hx (2 * n)), ih, pow_succ']
      simp only [mul_assoc]
  have even_char (x : ZMod p) (n : ℕ) :
      quadraticChar (ZMod p) (f^[2 * n] x) = quadraticChar (ZMod p) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        iterate_succ_apply', flip, iterate_succ_apply', flip, neg_neg, ih]
  have prime_odd := hp.odd_of_ne_two (by omega)
  have hlen : 2 * orderOf (a * b) = p - 1 := by
    obtain ⟨m, hm⟩ := prime_odd
    omega
  have period_lb (x : ZMod p) (hx : x ≠ 0) : p - 1 ≤ minimalPeriod f x := by
    have hper : IsPeriodicPt f (2 * orderOf (a * b)) x := by
      change f^[2 * orderOf (a * b)] x = x
      rw [even_iter x hx, pow_orderOf_eq_one, one_mul]
    have hpos := hper.minimalPeriod_pos (by omega)
    have hret := iterate_minimalPeriod (f := f) (x := x)
    have heven : minimalPeriod f x = 2 * (minimalPeriod f x / 2) := by
      by_contra h
      have hodd : minimalPeriod f x = 2 * (minimalPeriod f x / 2) + 1 := by omega
      have hc := congrArg (quadraticChar (ZMod p)) hret
      rw [hodd, iterate_succ_apply', flip, even_char] at hc
      exact hx (quadraticChar_eq_zero_iff.mp (by omega))
    have hpow : (a * b) ^ (minimalPeriod f x / 2) = 1 := by
      apply mul_right_cancel₀ hx
      calc
        (a * b) ^ (minimalPeriod f x / 2) * x = f^[2 * (minimalPeriod f x / 2)] x :=
          (even_iter x hx _).symm
        _ = x := by rw [← heven, hret]
        _ = 1 * x := by simp
    have hle := orderOf_le_of_pow_eq_one (by omega) hpow
    omega
  have reach (x : ZMod p) (hx : x ≠ 0) (y : ZMod p) (hy : y ≠ 0) :
      ∃ k : ℕ, f^[k] x = y := by
    let s := (Finset.range (p - 1)).image (fun n => f^[n] x)
    let t := (Finset.univ : Finset (ZMod p)).erase 0
    have hinj : Set.InjOn (fun n => f^[n] x) (Finset.range (p - 1) : Set ℕ) := by
      intro i hi j hj hij
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (hi'.trans_le (period_lb x hx)) (hj'.trans_le (period_lb x hx))).1 hij
    have hs : s.card = p - 1 := by
      simpa [s, Finset.card_range] using Finset.card_image_of_injOn hinj
    have ht : t.card = p - 1 := by
      simp [t, Finset.card_erase_of_mem, ZMod.card]
    have hsub : s ⊆ t := by
      intro z hz
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨iter_nz x hx n, Finset.mem_univ _⟩
    have hst : s = t := Finset.eq_of_subset_of_card_le hsub (by rw [ht, hs])
    have hy' : y ∈ s := hst.symm ▸ (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩ : y ∈ t)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy'
    exact ⟨k, hk⟩
  refine ⟨Finite.surjective_iff_bijective.mp ?_, 0, f0, reach⟩
  intro y
  by_cases hy : y = 0
  · exact ⟨0, f0.trans hy.symm⟩
  · obtain ⟨k, hk⟩ := reach (f y) (fnz y hy) y hy
    exact ⟨f^[k] y, (iterate_succ_apply' f k y).symm.trans
      ((iterate_succ_apply f k y).trans hk)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_512244.main := by
  intro h1 h2
  apply Set.Infinite.mono _ h2
  rintro p ⟨hp, hp₂, a, b, hne, ha, hb, hab, hshift, hswap⟩
  exact ⟨hp, hp₂, a, b, hne, h1 p hp hp₂ a b ha hb hab, hshift, hswap⟩

end OMA.R_mo_512244_R2
