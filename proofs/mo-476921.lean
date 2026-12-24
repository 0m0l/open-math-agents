import OMAStatements.S_mo_476921
import Mathlib

-- Problem: mo-476921
-- Upstream: https://mathoverflow.net/questions/476921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476921
open OMA.S_mo_476921
variable {F G : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field G] [LinearOrder G] [IsStrictOrderedRing G]
  (S : SurrealLikeField F)

lemma zero : S.omega 0 = 1 := by
  apply mul_left_cancel₀ (S.omega_pos 0).ne'
  rw [← S.omega_add, zero_add, mul_one]

lemma mono : StrictMono S.omega := by
  intro x y h
  simpa using S.omega_dom x y h 1

lemma unique {c : F} (hc : 0 < c) {x y : F}
    (hx : x = S.omega (-c * x)) (hy : y = S.omega (-c * y)) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have a := mono S (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hc))
    rw [← hx, ← hy] at a
    exact (h.asymm a).elim
  · exact h
  · have a := mono S (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hc))
    rw [← hx, ← hy] at a
    exact (h.asymm a).elim

lemma bound {p q : ℚ} (hq : 0 < q) {x y : F}
    (hx : x = S.omega (-(p : F) * x)) (hy : y = S.omega (-(q : F) * y)) :
    -(q : F) * y ≤ -(p : F) * x := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (p / q)
  have hn' : (p : F) < (n : F) * (q : F) := by
    exact_mod_cast (div_lt_iff₀ hq).mp hn
  have a := S.omega_dom _ _ h n
  rw [← hx, ← hy] at a
  have xp : 0 < x := hx.symm ▸ S.omega_pos _
  have b := mul_lt_mul_of_pos_right hn' xp
  have d := mul_lt_mul_of_pos_left a (Rat.cast_pos (K := F) |>.mpr hq)
  linarith

lemma spec {p q : ℚ} (hp : InFixedPointSpec S p) (hq : InFixedPointSpec S q) :
    p = q := by
  obtain ⟨hp, x, hx⟩ := hp
  obtain ⟨hq, y, hy⟩ := hq
  have a := le_antisymm (bound S hp hy hx) (bound S hq hx hy)
  have xy : x = y := hx.trans ((congrArg S.omega a).trans hy.symm)
  subst y
  have xp : 0 < x := hx.symm ▸ S.omega_pos _
  exact Rat.cast_injective (α := F) (neg_injective (mul_right_cancel₀ xp.ne' a))

variable {S} {T : SurrealLikeField G} (e : SurrealLikeIso S T)

def equiv : F ≃+* G where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_mul' := e.map_mul

lemma fixed (q : ℚ) (x : F) :
    e.toEquiv x = T.omega (-(q : G) * e.toEquiv x) ↔ x = S.omega (-(q : F) * x) := by
  have a : e.toEquiv (-(q : F)) = -(q : G) := by
    change equiv e _ = _
    rw [map_neg, map_ratCast]
  rw [← e.toEquiv.injective.eq_iff (a := x) (b := S.omega (-(q : F) * x)), e.map_omega, e.map_mul, a]

include e in
lemma invariant (q : ℚ) : InFixedPointSpec S q ↔ InFixedPointSpec T q := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, (fixed e q x).mpr hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    exact ⟨x, (fixed e q x).mp hy⟩

end OMA.Aux_mo_476921

open OMA.S_mo_476921 OMA.Aux_mo_476921

theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ S
    refine ⟨zero S, ?_, mono S, (mono S).injective⟩
    intro x
    apply mul_right_cancel₀ (S.omega_pos x).ne'
    rw [← S.omega_add, neg_add_cancel, zero S, inv_mul_cancel₀ (S.omega_pos x).ne']
  · intro F _ _ _ S c hc
    refine ⟨fun _ _ => unique S hc, ?_⟩
    intro x hx
    have xp : 0 < x := hx.symm ▸ S.omega_pos _
    refine ⟨xp, fun n => ?_⟩
    have a := S.omega_dom _ 0 (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) xp) n
    rwa [← hx, zero S] at a
  · intro F _ _ _ S p q
    exact spec S
  · intro F G _ _ _ _ _ _ S T e
    exact invariant e
  · intro F _ _ _ S e
    constructor
    · intro q x h hx
      exact unique S (Rat.cast_pos.mpr h) ((fixed e q x).mpr hx) hx
    · intro n
      induction n with
      | zero => exact map_zero (equiv e)
      | succ n ih => rw [iterOmega, e.map_omega, ih]
  · intro F _ _ _ S h
    have scale (r : ℚ) (hr : 0 < r) (q : ℚ) :
        InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹ := by
      change (0 < q ∧ ∃ x : F, x = S.omega ((r : F) * (-(q : F) * x))) ↔ _
      simp only [← mul_assoc, mul_neg, ← Rat.cast_mul]
      constructor
      · rintro ⟨hq, hx⟩
        have a := spec S (p := r * q) ⟨mul_pos hr hq, hx⟩ h
        exact mul_left_cancel₀ hr.ne' (a.trans (mul_inv_cancel₀ hr.ne').symm)
      · rintro rfl
        rw [mul_inv_cancel₀ hr.ne']
        exact ⟨inv_pos.mpr hr, h.2⟩
    refine ⟨scale, ?_⟩
    intro r s hr hs hne
    refine ⟨fun e => hne (inv_injective ?_)⟩
    exact (scale s hs _).mp ((invariant e _).mp ((scale r hr _).mpr rfl))
