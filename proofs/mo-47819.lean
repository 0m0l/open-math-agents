import OMAStatements.S_mo_47819
import Mathlib

/-!
# Proof of MathOverflow 47819: finite Fourier inversion on abelian Galois groups

Expanding `Lfn χ = ∑ τ, χ τ * ζ τ`, swapping the two finite sums, and using
`star (χ σ) = χ (-σ)` (since every character of a finite group takes unit-modulus values),
the inner character sum evaluates by finite Pontryagin duality (`AddChar.sum_apply_eq_ite`) to
`Fintype.card (L ≃ₐ[K] L)` when `τ = σ` and `0` otherwise. Finally
`IsGalois.card_aut_eq_finrank` identifies `Fintype.card (L ≃ₐ[K] L)` with `[L : K]`, which is
nonzero since `L / K` is a finite field extension.
-/

open scoped IsMulCommutative

namespace OMA.P_mo_47819

private lemma conj_eq_neg {α : Type*} [AddCommGroup α] [Finite α]
    (χ : AddChar α ℂ) (a : α) : star (χ a) = χ (-a) := by
  have hnorm : ‖χ a‖ = 1 := χ.norm_apply a
  have hmul : χ a * star (χ a) = 1 := by
    change χ a * starRingEnd ℂ (χ a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hinv : χ a * χ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (by intro h0; simp [h0] at hmul) (hmul.trans hinv.symm)

private lemma fourier_inv {α : Type*} [AddCommGroup α] [Fintype α]
    [Fintype (AddChar α ℂ)]
    (f : α → ℂ) (g : AddChar α ℂ → ℂ)
    (hg : ∀ χ, g χ = ∑ b : α, χ b * f b) (a : α) :
    ∑ χ : AddChar α ℂ, star (χ a) * g χ = (Fintype.card α : ℂ) * f a := by
  classical
  calc ∑ χ : AddChar α ℂ, star (χ a) * g χ
      = ∑ χ : AddChar α ℂ, ∑ b : α, star (χ a) * (χ b * f b) := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [hg χ, Finset.mul_sum]
    _ = ∑ b : α, (∑ χ : AddChar α ℂ, χ (-a + b)) * f b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [conj_eq_neg χ a, ← mul_assoc, ← AddChar.map_add_eq_mul]
    _ = ∑ b : α, (if b = a then (Fintype.card α : ℂ) else 0) * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        have horth : ∑ χ : AddChar α ℂ, χ (-a + b) =
            if -a + b = 0 then (Fintype.card α : ℂ) else 0 := by
          convert AddChar.sum_apply_eq_ite (-a + b)
        rw [horth]
        have hiff : -a + b = 0 ↔ b = a := by
          constructor
          · intro h; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h)
          · rintro rfl; exact neg_add_cancel b
        simp only [hiff]
    _ = (Fintype.card α : ℂ) * f a := by
        simp

end OMA.P_mo_47819

theorem OMA.solution : type_of% @OMA.S_mo_47819.main := by
  intro K L _ _ _ _ _ _ _ _ _ ζ Lfn hL σ
  have hcard : Fintype.card (Additive (L ≃ₐ[K] L)) = Module.finrank K L := by
    rw [Fintype.card_congr Additive.ofMul.symm]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K L
  have hne : (Module.finrank K L : ℂ) ≠ 0 := by
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    exact_mod_cast hpos.ne'
  have hsum :
      ∑ χ : AddChar (Additive (L ≃ₐ[K] L)) ℂ, star (χ (Additive.ofMul σ)) * Lfn χ =
        (Module.finrank K L : ℂ) * ζ σ := by
    let e := (Additive.ofMul : (L ≃ₐ[K] L) ≃ Additive (L ≃ₐ[K] L))
    have hinv := OMA.P_mo_47819.fourier_inv (α := Additive (L ≃ₐ[K] L))
      (fun b ↦ ζ (e.symm b)) Lfn
      (fun χ ↦ by
        rw [hL χ]
        simpa [e] using (Equiv.sum_comp e (fun b ↦ χ b * ζ (e.symm b))))
      (e σ)
    have hsum_eq :
        ∑ χ : AddChar (Additive (L ≃ₐ[K] L)) ℂ, star (χ (Additive.ofMul σ)) * Lfn χ =
          (Fintype.card (Additive (L ≃ₐ[K] L)) : ℂ) * ζ σ := by
      simpa [e] using hinv
    rw [hsum_eq, hcard]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
