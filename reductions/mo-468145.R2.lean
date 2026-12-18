import OMAStatements.S_mo_468145
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Ring.Shrink
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A rank-three reduction for Alexander Chervov's block Manin count. The first
hypothesis describes the dimension histogram of the coefficient equations
above all ordered initial pairs. Summation gives an explicit degree-21 point
count. Sizes zero and one are proved directly. The linear-fiber construction
is adapted from AndrewG179's merged reduction R1. -/
namespace OMA.R_mo_468145_R2
open OMA.S_mo_468145 Classical
open scoped BigOperators
universe u
noncomputable section

/-- The sizes of the seven nullity strata for block size three. The variables
range over every finite field, including its finite extensions. -/
def H1 : Prop := ∀ (K : Type) [Field K] [Fintype K],
  let V := Matrix (Fin 3) (Fin 3) K
  let d (X : V × V) := Module.finrank K (Submodule.span K {Y : V × V | X.1*Y.1=Y.1*X.1 ∧ X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1})
  let q : ℚ := Fintype.card K
  (∀ X, d X ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ)) ∧
  ∀ k ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ), (((Finset.univ.filter fun X => d X = k).card : ℕ) : ℚ) =
    match k with
    | 3 => q^18 - q^16 - 2*q^15 - 2*q^14 + 2*q^13 + 4*q^12 + 3*q^11 - 2*q^10 - 4*q^9 - q^8 + q^7 + q^6
    | 4 => q^16 + 2*q^15 + q^14 - 4*q^13 - 7*q^12 - q^11 + 6*q^10 + 6*q^9 - 3*q^7 - q^6
    | 5 => q^14 + 2*q^13 + 2*q^12 - 3*q^11 - 8*q^10 - 4*q^9 + 5*q^8 + 8*q^7 + 2*q^6 - 3*q^5 - 2*q^4
    | 6 => q^12 + q^11 + 2*q^10 - 5*q^8 - 4*q^7 + 3*q^5 + 2*q^4
    | 8 => 2*q^10 + 2*q^9 - 4*q^7 - 4*q^6 + 2*q^4 + 2*q^3
    | 10 => q^8 + 2*q^7 + 2*q^6 - 2*q^4 - 2*q^3 - q^2
    | 18 => q^2
    | _ => 0

/-- Polynomiality for size two and for the remaining block sizes four and above. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 3 → ∃ P : Polynomial ℚ,
  ∀ (K : Type) [Field K] [Fintype K],
    (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} : ℚ) =
      P.eval (Fintype.card K : ℚ)

theorem fibers (n : ℕ) (K : Type u) [Field K] [Fintype K] :
    let V := Matrix (Fin n) (Fin n) K
    Nat.card {M : Fin 4 → V // ManinRelations M} =
      ∑ X : V × V, Fintype.card K ^ (Module.finrank K (Submodule.span K {Y : V × V | X.1*Y.1=Y.1*X.1 ∧ X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1})) := by
  classical
  let V := Matrix (Fin n) (Fin n) K
  let S (X : V × V) := {Y : V × V | X.1*Y.1=Y.1*X.1 ∧
    X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1}
  let W (X : V × V) : Submodule K (V × V) := {
    carrier := S X
    zero_mem' := by simp [S]
    add_mem' := by
      rintro Y Z ⟨h₁,h₂,h₃⟩ ⟨k₁,k₂,k₃⟩
      change X.1*(Y.1+Z.1)=(Y.1+Z.1)*X.1 ∧ X.2*(Y.2+Z.2)=(Y.2+Z.2)*X.2 ∧ _
      refine ⟨by rw [mul_add,add_mul,h₁,k₁],by rw [mul_add,add_mul,h₂,k₂],?_⟩
      change X.1*(Y.2+Z.2)-(Y.2+Z.2)*X.1=(Y.1+Z.1)*X.2-X.2*(Y.1+Z.1)
      simp only [mul_add,add_mul]
      rw [show X.1*Y.2 + X.1*Z.2 - (Y.2*X.1 + Z.2*X.1) =
          (X.1*Y.2-Y.2*X.1)+(X.1*Z.2-Z.2*X.1) by abel,h₃,k₃]
      abel
    smul_mem' := by
      rintro s Y ⟨h₁,h₂,h₃⟩
      change X.1*(s • Y.1)=(s • Y.1)*X.1 ∧ X.2*(s • Y.2)=(s • Y.2)*X.2 ∧ _
      refine ⟨by rw [mul_smul_comm,smul_mul_assoc,h₁],by rw [mul_smul_comm,smul_mul_assoc,h₂],?_⟩
      change X.1*(s • Y.2)-(s • Y.2)*X.1=(s • Y.1)*X.2-X.2*(s • Y.1)
      rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,← smul_sub,h₃] }
  have hspan (X : V × V) : Submodule.span K (S X) = W X := by
    change Submodule.span K (W X : Set (V × V)) = W X
    exact Submodule.span_eq (W X)
  let equiv : {M : Fin 4 → V // ManinRelations M} ≃ (Σ X : V × V, W X) := {
    toFun := fun M => ⟨(M.1 0,M.1 1),⟨(M.1 2,M.1 3),M.2⟩⟩
    invFun := fun Y => ⟨![Y.1.1,Y.1.2,Y.2.1.1,Y.2.1.2],Y.2.2⟩
    left_inv := by intro M; apply Subtype.ext; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨A,B⟩,⟨⟨C,D⟩,h⟩⟩; rfl }
  let f (X : V × V) := Fintype.card K ^ Module.finrank K (Submodule.span K (S X))
  have total : Nat.card {M : Fin 4 → V // ManinRelations M} = ∑ X, f X := by
    rw [Nat.card_congr equiv, Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro X _
    change Nat.card (W X) = Fintype.card K ^ Module.finrank K (Submodule.span K (S X))
    rw [hspan, Module.natCard_eq_pow_finrank (K := K) (V := W X), Nat.card_eq_fintype_card]
  exact total

theorem grouped {α : Type u} [Fintype α] (d : α → ℕ)
    (S : Finset ℕ) (h : ∀ x, d x ∈ S) (q : ℚ) :
    (∑ x : α, q ^ d x) = ∑ k ∈ S, (((Finset.univ.filter fun x => d x = k).card : ℕ) : ℚ) * q ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (g := d) (t := S)
    (fun x _ => h x) (fun k => q^k)]
  simp

/-- Summing the dimension strata produces the explicit rank-three polynomial. -/
theorem rank_three (h : H1) (K : Type) [Field K] [Fintype K] :
    let q : ℚ := Fintype.card K
    (Nat.card {M : Fin 4 → Matrix (Fin 3) (Fin 3) K // ManinRelations M} : ℚ) =
      q^21 + 2*q^20 + 2*q^19 + 5*q^18 + q^17 - 4*q^16 - 9*q^15 - 6*q^14 + 3*q^13 + 5*q^12 + 3*q^11 - q^10 - q^9 := by
  classical
  let V := Matrix (Fin 3) (Fin 3) K
  let d (X : V × V) := Module.finrank K (Submodule.span K {Y : V × V | X.1*Y.1=Y.1*X.1 ∧ X.2*Y.2=Y.2*X.2 ∧ X.1*Y.2-Y.2*X.1=Y.1*X.2-X.2*Y.1})
  let q : ℚ := Fintype.card K
  let S : Finset ℕ := {3, 4, 5, 6, 8, 10, 18}
  obtain ⟨support, count⟩ := h K
  have hf := congrArg (fun x : ℕ => (x : ℚ)) (fibers 3 K)
  change _ = ((∑ X : V × V, Fintype.card K ^ d X : ℕ) : ℚ) at hf
  simp only [Nat.cast_sum, Nat.cast_pow] at hf
  rw [hf, grouped d S support q]
  rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z : ℚ => z * q^k) (count k hk))]
  dsimp [S]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  ring

theorem small (n : ℕ) (hn : n ≤ 1) :
    ∃ P : Polynomial ℚ, ∀ (K : Type u) [Field K] [Fintype K],
      (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} : ℚ) =
        P.eval (Fintype.card K : ℚ) := by
  classical
  refine ⟨Polynomial.X ^ (4*n*n), ?_⟩
  intro K _ _
  have comm (A B : Matrix (Fin n) (Fin n) K) : A*B=B*A := by
    interval_cases n
    · ext i; exact Fin.elim0 i
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]
  have allM (M : Fin 4 → Matrix (Fin n) (Fin n) K) : ManinRelations M :=
    ⟨comm _ _,comm _ _,by rw [comm (M 0) (M 3),comm (M 2) (M 1)];simp⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv allM), Nat.card_eq_fintype_card]
  change ((Fintype.card (Fin 4 → Fin n → Fin n → K) : ℕ) : ℚ) = _
  rw [Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_pi_const]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow, ← pow_mul]
  congr 1
  ring

theorem at_larger_universe (n : ℕ) (P : Polynomial ℚ)
    (h : ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} : ℚ) =
        P.eval (Fintype.card K : ℚ))
    (F : Type u) [Field F] [Fintype F] :
    (Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) F // ManinRelations M} : ℚ) =
      P.eval (Fintype.card F : ℚ) := by
  classical
  let K := Shrink.{0} F
  let : Field K := (equivShrink.{0} F).symm.field
  let E : K ≃+* F := Shrink.ringEquiv.{0,_} F
  let : Fintype K := Fintype.ofEquiv F E.symm.toEquiv
  let R := E.mapMatrix (m := Fin n)
  have transport : Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) F // ManinRelations M} =
      Nat.card {M : Fin 4 → Matrix (Fin n) (Fin n) K // ManinRelations M} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.piCongrRight fun _ : Fin 4 => R.symm.toEquiv) ?_
    intro M
    change ManinRelations M ↔ ManinRelations (fun i => R.symm (M i))
    unfold ManinRelations
    simp only [← map_mul, ← map_sub, EmbeddingLike.apply_eq_iff_eq]
  rw [transport, ← Fintype.card_congr E.toEquiv]
  exact h K

theorem main : H1 → H2 → type_of% @OMA.S_mo_468145.main := by
  intro hist rest n
  by_cases hsmall : n ≤ 1
  · exact small n hsmall
  by_cases three : n = 3
  · subst n
    refine ⟨Polynomial.X^21 + 2*Polynomial.X^20 + 2*Polynomial.X^19 + 5*Polynomial.X^18 + Polynomial.X^17 - 4*Polynomial.X^16 - 9*Polynomial.X^15 - 6*Polynomial.X^14 + 3*Polynomial.X^13 + 5*Polynomial.X^12 + 3*Polynomial.X^11 - Polynomial.X^10 - Polynomial.X^9, at_larger_universe 3 _ ?_⟩
    intro K _ _
    simpa using rank_three hist K
  · obtain ⟨P, hP⟩ := rest n (by omega) three
    exact ⟨P, at_larger_universe n P hP⟩

end
end OMA.R_mo_468145_R2
