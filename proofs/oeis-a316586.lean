import OMAStatements.S_oeis_a316586
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace OMA.P_oeis_a316586

open OMA.S_oeis_a316586
open scoped Classical

lemma key {p : ℕ} [Fact p.Prime]
    (N : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (1 + N) ^ p = 1 ↔ N 1 1 = -N 0 0 ∧ N 0 0 ^ 2 + N 0 1 * N 1 0 = 0 := by
  rw [add_pow_char_of_commute (p := p) (Commute.one_left N), one_pow, add_eq_left]
  constructor
  · intro h
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent ⟨p, h⟩).eq_zero
    have hd : N.det = 0 := eq_zero_of_pow_eq_zero (by rw [← Matrix.det_pow, h, Matrix.det_zero])
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    exact ⟨by linear_combination ht, by linear_combination -hd + N 0 0 * ht⟩
  · rintro ⟨hd, hq⟩
    refine pow_eq_zero_of_le (Fact.out : p.Prime).two_le ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, hd] <;> grind

lemma prove_a316586 (p : ℕ) (hp : p.Prime) :
    Nat.card {x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let toN : {x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} →
      Matrix (Fin 2) (Fin 2) (ZMod p) := fun x => (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1
  have htoN : ∀ x, toN x 1 1 = -toN x 0 0 ∧ toN x 0 0 ^ 2 + toN x 0 1 * toN x 1 0 = 0 := by
    intro ⟨x, hx⟩
    rw [← key]
    simpa [toN] using (show (x : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p = 1 by exact_mod_cast congr_arg Subtype.val hx)
  let mkX : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod p),
      N 1 1 = -N 0 0 ∧ N 0 0 ^ 2 + N 0 1 * N 1 0 = 0 →
      {x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} := fun N hN =>
    ⟨⟨1 + N, by simp [Matrix.det_fin_two, hN.1]; linear_combination -hN.2⟩,
      Subtype.ext ((key N).2 hN)⟩
  have heq : {x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // x ^ p = 1} ≃
      ZMod p × ZMod p :=
    { toFun := fun x =>
        let N := toN x
        if N 0 1 = 0 then (0, N 1 0) else (N 0 1, N 0 0)
      invFun := fun ⟨u, v⟩ =>
        if hu : u = 0 then
          mkX !![0, 0; v, 0] (by simp)
        else
          mkX !![v, u; -(v ^ 2) / u, -v] (by simp [mul_div_cancel₀ _ hu])
      left_inv := by
        intro x
        obtain ⟨hd, hq⟩ := htoN x
        dsimp only
        by_cases hb : toN x 0 1 = 0
        · rw [if_pos hb, dif_pos rfl]
          have ha : toN x 0 0 = 0 := by
            rw [hb, zero_mul, add_zero] at hq
            exact eq_zero_of_pow_eq_zero hq
          apply Subtype.ext; apply Subtype.ext
          change 1 + !![0, 0; toN x 1 0, 0] = (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p))
          have hmat : !![0, 0; toN x 1 0, 0] = toN x := by
            ext i j
            fin_cases i <;> fin_cases j
            · simp [ha]
            · simp [hb]
            · rfl
            · simp [hd, ha]
          rw [hmat]; dsimp [toN]; exact add_sub_cancel 1 _
        · rw [if_neg hb, dif_neg hb]
          have hc : toN x 1 0 = -(toN x 0 0 ^ 2) / toN x 0 1 := by
            apply eq_div_of_mul_eq hb
            linear_combination hq
          apply Subtype.ext; apply Subtype.ext
          change 1 + !![toN x 0 0, toN x 0 1; -(toN x 0 0 ^ 2) / toN x 0 1, -toN x 0 0] =
            (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p))
          have hmat : !![toN x 0 0, toN x 0 1; -(toN x 0 0 ^ 2) / toN x 0 1, -toN x 0 0] = toN x := by
            ext i j
            fin_cases i <;> fin_cases j
            · rfl
            · rfl
            · exact hc.symm
            · exact hd.symm
          rw [hmat]; dsimp [toN]; exact add_sub_cancel 1 _
      right_inv := by
        rintro ⟨u, v⟩
        have hN : ∀ M hM, toN (mkX M hM) = M := fun M _ => by dsimp [toN, mkX]; simp
        dsimp only
        by_cases hu : u = 0
        · subst hu
          rw [dif_pos rfl]
          simp [hN]
        · rw [dif_neg hu]
          simp [hN, hu] }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card p, sq]

end OMA.P_oeis_a316586

theorem OMA.solution : type_of% @OMA.S_oeis_a316586.main :=
  OMA.P_oeis_a316586.prove_a316586
