import OMAStatements.S_mo_203860
import Mathlib

open OMA.S_mo_203860

namespace KillingAux

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]

lemma zero_of_add {D : U → V} (h : ∀ u v, D (u + v) = D u + D v) :
    D 0 = 0 := by
  apply add_left_cancel (a := D 0)
  rw [← h, zero_add, add_zero]

lemma sub_of_add {D : U → V} (h : ∀ u v, D (u + v) = D u + D v) (u v : U) :
    D (u - v) = D u - D v := by
  rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

end KillingAux

open KillingAux

theorem OMA.solution : type_of% @OMA.S_mo_203860.main := by
  intro R A B X G _ _ _ _ _ br prolong σStar actA actB hp ha he
  obtain ⟨hd, hadd, hsmul, hbr⟩ := hp
  have pzero (u : A) : prolong 0 u = 0 :=
    zero_of_add (D := fun x => prolong x u) (fun x y => hadd x y u)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro D E hD hE
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp only [commBracket, hD.1, hE.1]
      abel
    · intro c u
      simp only [commBracket, hD.2.1, hE.2.1, smul_sub]
    · intro u v
      simp only [commBracket, hD.2.2, hE.2.2, hD.1, hE.1, sub_mul, mul_sub]
      abel
  · intro D u
    exact sub_self _
  · intro D E F hD hE hF u
    simp only [commBracket, sub_of_add hD.1, sub_of_add hE.1, sub_of_add hF.1]
    abel
  · intro D hD
    refine ⟨zero_of_add hD.1, ?_, ?_, ?_⟩
    · have h := hD.2.2 1 1
      simp only [one_mul, mul_one] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    · intro u v hu hv
      simp [hD.1, hD.2.2, hu, hv]
    · intro c u hu
      rw [hD.2.1, hu, smul_zero]
  · intro f
    exact pzero _
  · intro x y hx hy f
    rw [hadd, hx f, hy f, add_zero]
  · intro c x hx f
    rw [hsmul, hx f, smul_zero]
  · intro x hx f
    have h := hadd x (-x) (σStar f)
    rw [add_neg_cancel, pzero, hx f, zero_add] at h
    exact h.symm
  · intro x y hx hy f
    rw [hbr, commBracket, hy f, hx f, zero_of_add (hd x).1, zero_of_add (hd y).1,
      sub_self]
  · intro D E hD hE g u
    simp only [commBracket, hD g, hE g, sub_of_add (ha g)]
  · intro D hD f hf g
    rw [he, hD g, hf, zero_of_add (ha g)]
