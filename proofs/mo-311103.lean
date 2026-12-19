import OMAStatements.S_mo_311103
import Mathlib
namespace OMA.S_mo_311103

noncomputable def sig (g : Gal(K/ZMod 3)) (x : X) : X := ⟨g x.1, by rw [← map_pow, x.2]; simp⟩

theorem sig_inv (g : Gal(K/ZMod 3)) (x : X) : sig g⁻¹ (sig g x) = x := by
  apply Subtype.ext; simp [sig]

theorem sig_inv' (g : Gal(K/ZMod 3)) (x : X) : sig g (sig g⁻¹ x) = x := by
  apply Subtype.ext; simp [sig]

noncomputable def rhoE (g : Gal(K/ZMod 3)) : H ≃+* H where
  toFun f y := f (sig g⁻¹ y)
  invFun f y := f (sig g y)
  left_inv f := by funext y; simp only [sig_inv]
  right_inv f := by funext y; simp only [sig_inv']
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def rho : Gal(K/ZMod 3) →* (H ≃+* H) where
  toFun := rhoE
  map_one' := by
    ext f y
    show f (sig 1⁻¹ y) = f y
    congr 1
  map_mul' g h := by
    ext f y
    show f (sig (g * h)⁻¹ y) = f (sig h⁻¹ (sig g⁻¹ y))
    congr 1

theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem delta_self (x : X) : delta x x = 1 := by simp [delta]

theorem delta_ne (x y : X) (h : y ≠ x) : delta x y = 0 := by simp [delta, h]

theorem prim_delta (x : X) : Primitive (delta x) := by
  refine ⟨?_, ?_, ?_⟩
  · funext y
    by_cases h : y = x
    · subst h; simp [delta_self]
    · simp [delta_ne x y h]
  · intro h
    have := congrFun h x
    rw [delta_self] at this
    exact one_ne_zero this
  · intro f _ hfe
    rcases z2 (f x) with h0 | h1
    · left
      funext y
      by_cases h : y = x
      · subst h; exact h0
      · have := congrFun hfe y
        simp only [Pi.mul_apply, delta_ne x y h, mul_zero] at this
        exact this.symm
    · right
      funext y
      by_cases h : y = x
      · subst h; rw [h1, delta_self]
      · have := congrFun hfe y
        simp only [Pi.mul_apply, delta_ne x y h, mul_zero] at this
        rw [← this, delta_ne x y h]

end OMA.S_mo_311103

open OMA.S_mo_311103 in
theorem OMA.solution : type_of% @OMA.S_mo_311103.main := by
  refine ⟨rho, ?_, ?_, ?_⟩
  · intro g f x
    show f (sig g⁻¹ (sig g x)) = f x
    rw [sig_inv]
  · intro e
    constructor
    · rintro ⟨hidem, hne, hmin⟩
      have : ∃ x, e x = 1 := by
        by_contra hc
        push Not at hc
        apply hne
        funext y
        exact (z2 (e y)).resolve_right (hc y)
      obtain ⟨x, hx⟩ := this
      have hdx : delta x = e := by
        rcases hmin (delta x) (prim_delta x).1 (by
          funext y
          by_cases h : y = x
          · subst h; simp [delta_self, hx]
          · simp [delta_ne x y h]) with h | h
        · exfalso
          have := congrFun h x
          rw [delta_self] at this
          exact one_ne_zero this
        · exact h
      refine ⟨x, hdx, fun x' hx' => ?_⟩
      by_contra hne'
      have := congrFun hx' x
      rw [← hdx, delta_self, delta_ne x' x (Ne.symm hne')] at this
      exact zero_ne_one this
    · rintro ⟨x, rfl, -⟩
      exact prim_delta x
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
    let x : X := ⟨i, hi⟩
    let y : X := ⟨-i, by rw [neg_sq]; exact hi⟩
    have h2 : (2 : K) ≠ 0 := by
      have : (2 : K) = algebraMap (ZMod 3) K 2 := (map_ofNat _ 2).symm
      rw [this]
      exact (map_ne_zero_iff _ (algebraMap (ZMod 3) K).injective).2 (by decide)
    have hxy : x ≠ y := by
      intro h
      have h' : i = -i := congrArg Subtype.val h
      have : (2 : K) * i = 0 := by linear_combination h'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h2 h0
      · rw [h0] at hi; norm_num at hi
    let g := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K
    have hg : sig g x = y := by
      apply Subtype.ext
      show i ^ Fintype.card (ZMod 3) = -i
      rw [ZMod.card, pow_succ, hi]; ring
    refine ⟨g, x, y, hxy, ?_, ?_⟩
    · intro z
      have hz : z.1 ^ 2 = i ^ 2 := by rw [z.2, hi]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · funext z
      show delta x (sig g⁻¹ z) = delta y z
      by_cases hz : z = y
      · subst hz; rw [← hg, sig_inv, delta_self, hg, delta_self]
      · rw [delta_ne y z hz]
        apply delta_ne
        intro h
        apply hz
        rw [← sig_inv' g z, h, hg]
