import OMAStatements.S_mo_418080
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_418080.main := by
  refine ⟨⟨fun x y h => congrArg (· 0 1) h, fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, add_comm], ⟨1, fun h => by simpa using congrArg (· 0 1) h⟩, fun p hp x hx => ⟨0, by simp, by simp [hx.eq_zero']⟩⟩, fun T C _ _ _ f hf h => ?_⟩
  by_contra hC
  rw [not_subsingleton_iff_nontrivial] at hC
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := C)).ne'
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hpd
  have := (Finite.injective_iff_surjective (f := fun c : C => c ^ p)).2 fun c => by
    obtain ⟨t, rfl⟩ := hf c
    obtain ⟨s, rfl⟩ := h p hp t
    exact ⟨f s, by simp⟩
  exact hp.ne_one (hg ▸ orderOf_eq_one_iff.2 (this (show g ^ p = 1 ^ p by rw [← hg, pow_orderOf_eq_one, one_pow])))
