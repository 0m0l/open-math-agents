import OMAReductions.R_mo_93972_R1

/-!
Pair the eight points in each block. This turns the uniform size-eight
case into simultaneous nonvanishing of signed linear forms. Each variable
occurs in at most four forms. Double counting gives the expansion condition
of Saxton's permanent conjecture, as stated in arXiv:2209.00140, Conjecture 1.
The permanent appears as a top Fourier coefficient on the sign cube.
-/
namespace OMA.R_mo_93972_R1_H1_R1
open Finset

/-- Pairing produces an integer matrix with row support eight
and column support at most four. Each signing lifts to a balanced set. -/
def H1 : Prop := ∀ (ℓ : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (S : I → Finset (Fin ℓ × Fin 8)), (∀ i, (S i).card = 8) →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
    ∃ B : I → Fin ℓ × Fin 4 → ℤ,
      (∀ i, (univ.filter (fun j => B i j ≠ 0)).card = 8) ∧
      (∀ j, (univ.filter (fun i => B i j ≠ 0)).card ≤ 4) ∧
      (∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1) ∧
      ∀ z : Fin ℓ × Fin 4 → Bool,
        ∃ A : Finset (Fin ℓ × Fin 8), (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
          ∀ i, ∑ j, B i j * (if z j then 1 else -1) =
            ((S i ∩ A).card : ℤ) - ((S i \ A).card : ℤ)

/-- A nonzero maximal permanent detects a signing avoiding every row kernel. -/
def H2 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : I → J → ℤ) (U : Finset J), U.card = Fintype.card I →
    (∑ f : I → J, if univ.image f = U then ∏ i, B i (f i) else 0) ≠ 0 →
    ∃ z : J → Bool, ∀ i, ∑ j, B i j * (if z j then 1 else -1) ≠ 0

/-- Saxton's assertion restricted to sparse signed matrices.
The maps with image U in this sum are the bijections onto U. -/
def H3 : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : I → J → ℤ),
    (∀ i, (univ.filter (fun j => B i j ≠ 0)).card = 8) →
    (∀ j, (univ.filter (fun i => B i j ≠ 0)).card ≤ 4) →
    (∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1) →
    (∀ R : Finset I, 2 * R.card ≤ (univ.filter fun j => ∃ i ∈ R, B i j ≠ 0).card) →
    ∃ U : Finset J, U.card = Fintype.card I ∧
      (∑ f : I → J, if univ.image f = U then ∏ i, B i (f i) else 0) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_mo_93972_R1.H1 := by
  classical
  intro pairs detect perm ℓ I _ _ S sz transv deg _ _
  obtain ⟨B,row,col,sign,lift⟩ := pairs ℓ I S sz transv deg
  have expand (R : Finset I) :
      2 * R.card ≤ (univ.filter fun j => ∃ i ∈ R, B i j ≠ 0).card := by
    let W := univ.filter fun j => ∃ i ∈ R, B i j ≠ 0
    have est : R.card * 8 ≤ W.card * 4 := by
      calc
        _ = ∑ i ∈ R, ∑ j ∈ W, if B i j ≠ 0 then 1 else (0:ℕ) := by
          have aux (i) (hi : i ∈ R) : W.filter (fun j => B i j ≠ 0) =
              univ.filter (fun j => B i j ≠ 0) := by
            ext j
            simp only [W,mem_filter,mem_univ,true_and]
            exact ⟨And.right,fun h => ⟨⟨i,hi,h⟩,h⟩⟩
          simp only [sum_boole,Nat.cast_id]
          rw [← smul_eq_mul,← sum_const]
          exact sum_congr rfl fun i hi => by rw [aux i hi,row]
        _ ≤ _ := by
          rw [sum_comm]
          simp only [sum_boole,Nat.cast_id]
          rw [← smul_eq_mul,← sum_const]
          apply sum_le_sum
          intro j _
          apply le_trans _ (col j)
          exact card_le_card (filter_subset_filter _ (subset_univ _))
    change 2 * R.card ≤ W.card
    omega
  obtain ⟨U,card,nz⟩ := perm I _ B row col sign expand
  obtain ⟨z,good⟩ := detect I _ B U card nz
  obtain ⟨A,bal,e⟩ := lift z
  refine ⟨A,bal,fun i => ?_⟩
  have neq := good i
  rw [e i] at neq
  have sum := card_inter_add_card_sdiff (S i) A
  have := sz i
  omega

end OMA.R_mo_93972_R1_H1_R1
