import OMAStatements.S_mo_179842
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_179842_Proof

open OMA.S_mo_179842

private lemma matMul_assoc {K : Type*} [Field K] (A B C : Fin 2 → Fin 2 → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  ring

private lemma matMul_id_left {K : Type*} [Field K] (A : Fin 2 → Fin 2 → K) :
    matMul matId A = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matMul, matId]

private lemma matMul_id_right {K : Type*} [Field K] (A : Fin 2 → Fin 2 → K) :
    matMul A matId = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matMul, matId]

private lemma part2_nilp {K : Type*} [Field K] (α : K) :
    matMul (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j)
           (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j) =
      fun _ _ => 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matMul, upMatrix, matDiag] <;> ring

private lemma part1 {K : Type*} [Field K] (a c α β : K)
    (hsum : α + β = a) (hprod : α * β = c) :
    IsDiagOver (upMatrix a c) ↔ α ≠ β := by
  subst hsum; subst hprod
  constructor
  · rintro ⟨P, Q, d₁, d₂, hPQ, hQP, hconj⟩ hαβ
    subst hαβ
    let N : Fin 2 → Fin 2 → K := fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j
    have hN2 : matMul N N = fun _ _ => 0 := part2_nilp α
    have hQNP : matMul Q (matMul N P) = fun i j => matDiag d₁ d₂ i j - matDiag α α i j := by
      have hsub : ∀ i j, matMul Q (matMul N P) i j =
          matMul Q (matMul (upMatrix (α + α) (α * α)) P) i j -
          matMul Q (matMul (matDiag α α) P) i j := by
        intro i j
        simp only [matMul, N]
        ring
      have hdiagP : matMul (matDiag α α) P = fun i j => α * P i j := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matDiag]
      have hQdiagP : matMul Q (matMul (matDiag α α) P) = matDiag α α := by
        rw [hdiagP]
        funext i j
        have hQPij := congrFun (congrFun hQP i) j
        simp only [matMul] at hQPij ⊢
        calc
          Q i 0 * (α * P 0 j) + Q i 1 * (α * P 1 j) = α * (Q i 0 * P 0 j + Q i 1 * P 1 j) := by ring
          _ = α * matId i j := by rw [hQPij]
          _ = matDiag α α i j := by fin_cases i <;> fin_cases j <;> simp [matId, matDiag]
      funext i j
      rw [hsub, hconj, hQdiagP]
    have hD2 : matMul (fun i j => matDiag d₁ d₂ i j - matDiag α α i j)
        (fun i j => matDiag d₁ d₂ i j - matDiag α α i j) = fun _ _ => 0 := by
      rw [← hQNP]
      calc
        matMul (matMul Q (matMul N P)) (matMul Q (matMul N P))
            = matMul Q (matMul N (matMul (matMul P Q) (matMul N P))) := by
          simp only [matMul_assoc]
        _ = matMul Q (matMul (matMul N N) P) := by
          rw [hPQ, matMul_id_left, matMul_assoc]
        _ = fun _ _ => 0 := by
          rw [hN2]
          funext i j; simp [matMul]
    have hd1 : d₁ = α := by
      have h00 := congrFun (congrFun hD2 0) 0
      simp only [matMul, matDiag, ↓reduceIte, sub_self, mul_zero, add_zero,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at h00
      exact sub_eq_zero.mp (mul_self_eq_zero.mp h00)
    have hd2 : d₂ = α := by
      have h11 := congrFun (congrFun hD2 1) 1
      simp only [matMul, matDiag, ↓reduceIte, sub_self, mul_zero, zero_add,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at h11
      exact sub_eq_zero.mp (mul_self_eq_zero.mp h11)
    rw [hd1, hd2] at hconj
    have hM : upMatrix (α + α) (α * α) = matDiag α α := by
      have h1 : matMul P (matMul Q (matMul (upMatrix (α + α) (α * α)) P)) =
          matMul P (matDiag α α) := congrArg (matMul P) hconj
      rw [← matMul_assoc P Q, hPQ, matMul_id_left] at h1
      have h2 := congrArg (fun X => matMul X Q) h1
      rw [matMul_assoc, hPQ, matMul_id_right] at h2
      have hPdiagQ : matMul (matMul P (matDiag α α)) Q = matDiag α α := by
        funext i j
        have hPQij := congrFun (congrFun hPQ i) j
        simp only [matMul, matDiag] at hPQij ⊢
        calc
          (P i 0 * α + P i 1 * 0) * Q 0 j + (P i 0 * 0 + P i 1 * α) * Q 1 j
              = α * (P i 0 * Q 0 j + P i 1 * Q 1 j) := by ring
          _ = α * matId i j := by rw [hPQij]
          _ = matDiag α α i j := by fin_cases i <;> fin_cases j <;> simp [matId, matDiag]
      exact h2.trans hPdiagQ
    have h01 := congrFun (congrFun hM 0) 1
    simp [upMatrix, matDiag] at h01
  · intro hne
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
    let P : Fin 2 → Fin 2 → K :=
      fun i j =>
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => 1
        | ⟨1, _⟩, ⟨0, _⟩ => -β
        | ⟨1, _⟩, ⟨1, _⟩ => -α
    let Q : Fin 2 → Fin 2 → K :=
      fun i j =>
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => α * (α - β)⁻¹
        | ⟨0, _⟩, ⟨1, _⟩ => (α - β)⁻¹
        | ⟨1, _⟩, ⟨0, _⟩ => -β * (α - β)⁻¹
        | ⟨1, _⟩, ⟨1, _⟩ => -(α - β)⁻¹
    refine ⟨P, Q, α, β, ?_, ?_, ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matId, P, Q] <;> field_simp <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matId, P, Q] <;> field_simp <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matDiag, upMatrix, P, Q] <;>
        field_simp <;> ring

private lemma part3 (p m : ℕ) (a : ℤ) (hp : IsPrimeNat p) (hm : 1 ≤ m) :
    a * a ≠ 4 * ((p ^ (2 * m - 1) : ℕ) : ℤ) := by
  have hp' : Nat.Prime p := Nat.prime_def.mpr hp
  intro h
  have hnat : a.natAbs ^ 2 = 4 * p ^ (2 * m - 1) := by
    have h1 : ((a.natAbs ^ 2 : ℕ) : ℤ) = ((4 * p ^ (2 * m - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_mul, Nat.cast_ofNat]
      simpa [sq] using h
    exact Int.ofNat.inj h1
  have ha0 : a.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hnat
    have hpos : 0 < 4 * p ^ (2 * m - 1) := Nat.mul_pos (by omega) (Nat.pow_pos hp'.pos)
    omega
  have hfac := congrArg (fun n => n.factorization p) hnat
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by omega) (Nat.ne_of_gt (Nat.pow_pos hp'.pos)),
    Finsupp.add_apply, Nat.Prime.factorization_pow hp', Finsupp.single_eq_same] at hfac
  have h4 : (4 : ℕ).factorization p % 2 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  omega

end OMA.S_mo_179842_Proof

theorem OMA.solution : type_of% @OMA.S_mo_179842.main := by
  open OMA.S_mo_179842 OMA.S_mo_179842_Proof in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ a c α β hsum hprod
    exact part1 a c α β hsum hprod
  · intro K _ α
    refine ⟨?_, part2_nilp α⟩
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [upMatrix, matDiag] at h01
  · exact part3
  · intro K _ p m
    have hmul : p ^ m * p ^ m = p ^ (2 * m) := by rw [← pow_add, two_mul]
    rw [part1 (p ^ m + p ^ m) (p ^ (2 * m)) (p ^ m) (p ^ m) rfl hmul]
    exact not_not.mpr rfl
