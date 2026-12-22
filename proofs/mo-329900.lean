import OMAStatements.S_mo_329900
import Mathlib

open TrivSqZeroExt
variable {K : Type*} [Field K] {n : ℕ}
private abbrev SqA (K : Type*) (n : ℕ) := TrivSqZeroExt K (Fin n → K)
private def sqLift (S : Submodule K (Fin n → K)) : Ideal (SqA K n) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ S}
  zero_mem' := ⟨rfl, S.zero_mem⟩
  add_mem' := by intro x y hx hy; exact ⟨by simp [hx.1, hy.1], S.add_mem hx.2 hy.2⟩
  smul_mem' := by
    intro r x hx
    change (r*x).fst = 0 ∧ (r*x).snd ∈ S
    simp [hx.1, S.smul_mem r.fst hx.2]
private def sqLower (I : Ideal (SqA K n)) : Submodule K (Fin n → K) where
  carrier := {v | inr v ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := by intro x y hx hy; change inr (x+y) ∈ I; simpa only [inr_add] using I.add_mem hx hy
  smul_mem' := by intro r x hx; change inr (r • x) ∈ I; rw [← inl_mul_inr]; exact I.mul_mem_left _ hx
private lemma sqProper (S : Submodule K (Fin n → K)) : sqLift S ≠ ⊤ := by
  intro h
  have hx : (1 : SqA K n) ∈ sqLift S := h.symm ▸ Submodule.mem_top
  exact one_ne_zero hx.1

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  classical
  intro K _ _ n _
  let e := Equiv.swap (⊥ : Ideal (SqA K n)) ⊤
  apply Nat.card_congr
  refine (e.subtypeEquiv (q := fun J => J ≠ ⊤) (fun I => ?_)).trans ?_
  · change I ≠ ⊥ ↔ e I ≠ ⊤
    rw [show (⊤ : Ideal (SqA K n)) = e ⊥ from (Equiv.swap_apply_left _ _).symm]
    exact (not_congr e.injective.eq_iff).symm
  · refine ⟨fun I => sqLower I.val, fun S => ⟨sqLift S, sqProper S⟩, ?_, ?_⟩
    · intro I
      apply Subtype.ext
      ext x
      change (x.fst = 0 ∧ inr x.snd ∈ I.val) ↔ x ∈ I.val
      have he (h : x.fst = 0) : inr x.snd = x := TrivSqZeroExt.ext h.symm rfl
      constructor
      · rintro ⟨h, hm⟩; rwa [he h] at hm
      · intro hm
        have h : x.fst = 0 := by
          by_contra hh
          exact I.property (I.val.eq_top_of_isUnit_mem hm (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hh)))
        exact ⟨h, (he h).symm ▸ hm⟩
    · intro S
      ext v
      change (0 = (0 : K) ∧ v ∈ S) ↔ v ∈ S
      simp
