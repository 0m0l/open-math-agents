import OMAStatements.S_mo_372385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  let q := Ideal.Quotient.mk I
  let K := J.map q
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hcomap : K.comap q = I ⊔ J := Ideal.comap_map_quotientMk I J
  change ((I ⊔ J).IsPrime ↔ K.IsPrime) ∧ ((I ⊔ J).IsRadical ↔ K.IsRadical)
  rw [← hcomap]
  constructor
  · constructor
    · intro hp
      have : (K.comap q).IsPrime := hp
      have hI : I ≤ K.comap q := hcomap ▸ le_sup_left
      have hmap := Ideal.isPrime_map_quotientMk_of_isPrime hI
      change ((K.comap q).map q).IsPrime at hmap
      rwa [Ideal.map_comap_of_surjective q hq] at hmap
    · intro hp
      exact hp.comap q
  · constructor
    · intro hr
      apply Ideal.radical_eq_iff.mp
      apply Ideal.comap_injective_of_surjective q hq
      rw [Ideal.comap_radical, hr.radical]
    · intro hr
      exact hr.comap q
