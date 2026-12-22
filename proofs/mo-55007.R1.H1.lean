import OMAReductions.R_mo_55007_R1
import Mathlib

open OMA.S_mo_55007

namespace OMA.MO55007Sep

lemma sum_char_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G →₀ ℂ) (a : G) :
    (∑ ψ : AddChar G ℂ, (∑ g, h g * ψ g) * ψ (-a)) =
      (Fintype.card G : ℂ) * h a := by
  calc
    (∑ ψ : AddChar G ℂ, (∑ g, h g * ψ g) * ψ (-a))
        = ∑ ψ : AddChar G ℂ, ∑ g, (h g * ψ g) * ψ (-a) := by
          simp [Finset.sum_mul]
    _ = ∑ g, ∑ ψ : AddChar G ℂ, (h g * ψ g) * ψ (-a) := Finset.sum_comm
    _ = ∑ g, h g * ∑ ψ : AddChar G ℂ, ψ (g + -a) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
    _ = ∑ g, h g * (if g + -a = 0 then (Fintype.card G : ℂ) else 0) := by
      simp_rw [AddChar.sum_apply_eq_ite]
    _ = (Fintype.card G : ℂ) * h a := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · simp
        ring_nf
      · intro b _ hb
        have hne : b + -a ≠ 0 := by
          intro hzero
          apply hb
          have := congrArg (fun x : G => x + a) hzero
          simpa [add_assoc] using this
        simp [hne]

end OMA.MO55007Sep

theorem OMA.solution : OMA.R_mo_55007_R1.H1 := by
  intro M k hM u v hχall
  let G := Fin k → ZMod M
  haveI : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  have hzero : ∀ ψ : AddChar G ℂ, ∑ g : G, (u - v).coeff g * ψ g = 0 := by
    intro ψ
    let χ : R M k →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ G ψ.toMonoidHom
    have hχ := hχall χ
    have hsub : χ (u - v) = 0 := by rw [map_sub, hχ, sub_self]
    rw [AddMonoidAlgebra.lift_apply'] at hsub
    simp only [Algebra.algebraMap_self, RingHom.id_apply, AddChar.toMonoidHom_apply] at hsub
    rw [Finsupp.sum_fintype (u - v).coeff
      (fun a b => b * ψ (Multiplicative.toAdd (Multiplicative.ofAdd a))) (by intro i; simp)] at hsub
    simpa [AddMonoidAlgebra.coeff_sub] using hsub
  have hcoeff : ∀ a : G, (u - v).coeff a = 0 := by
    intro a
    have hcard : (Fintype.card G : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hsum : (∑ ψ : AddChar G ℂ,
        (∑ g : G, (u - v).coeff g * ψ g) * ψ (-a)) = 0 := by
      apply Finset.sum_eq_zero
      intro ψ _
      rw [hzero ψ, zero_mul]
    have hinv := OMA.MO55007Sep.sum_char_mul (u - v).coeff a
    rw [hsum] at hinv
    have hmul : (Fintype.card G : ℂ) * (u - v).coeff a = 0 := hinv.symm
    exact (mul_eq_zero.mp hmul).resolve_left hcard
  apply sub_eq_zero.mp
  ext a
  exact hcoeff a
