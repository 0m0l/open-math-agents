import OMAStatements.S_mo_429191
import Mathlib

universe vv uu

open CategoryTheory in
theorem sieve_small_aux (C : Type uu) [Category.{vv} C] [Small.{vv} C] (X : C) :
    Small.{vv} (Sieve X) := by
  have hinj : Function.Injective (fun S : Sieve X => fun Y : C => S.arrows (Y := Y)) := by
    intro S T h
    apply Sieve.ext
    intro Y f
    have := congrFun h Y
    simp only at this
    rw [this]
  exact small_of_injective hinj

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  exact sieve_small_aux C X
