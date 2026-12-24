import OMAStatements.S_mo_311079
import Mathlib

open Matrix

namespace UHFProof

variable {K : Type} [Field K] {m n : ℕ}

private lemma unitsSum :
    (∑ i : Fin m, Matrix.single i i (1 : K)) = 1 := by
  exact Matrix.sum_single_one

private lemma divides (o : Fin m)
    (ρ : Matrix (Fin m) (Fin m) K →ₐ[K] Module.End K (Fin n → K)) : m ∣ n := by
  let E := fun i j : Fin m => ρ (Matrix.single i j 1)
  have prod (i j k : Fin m) : E i j * E j k = E i k := by
    simp [E, ← map_mul]
  have orth (i j k l : Fin m) (h : j ≠ k) : E i j * E k l = 0 := by
    simp [E, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ h]
  have total : ∑ i, E i i = 1 := by
    simp only [E, ← map_sum, unitsSum, map_one]
  let W := LinearMap.range (E o o)
  let e : (Fin n → K) ≃ₗ[K] (Fin m → W) :=
    { toFun := fun x i => ⟨E o i x, E o i x, by
        rw [← Module.End.mul_apply, prod]⟩
      invFun := fun y => ∑ i, E i o (y i)
      left_inv := by
        intro x
        change ∑ i, E i o (E o i x) = x
        simp_rw [← Module.End.mul_apply, prod]
        rw [← LinearMap.sum_apply, total]
        rfl
      right_inv := by
        intro y
        funext i
        apply Subtype.ext
        change E o i (∑ j, E j o (y j)) = (y i).val
        rw [map_sum, Finset.sum_eq_single i]
        · rw [← Module.End.mul_apply, prod]
          obtain ⟨z, hz⟩ := (y i).property
          rw [← hz, ← Module.End.mul_apply, prod]
        · intro j _ hj
          rw [← Module.End.mul_apply, orth _ _ _ _ hj.symm]
          rfl
        · simp
      map_add' := by
        intro x y
        funext i
        exact Subtype.ext (map_add (E o i) x y)
      map_smul' := by
        intro c x
        funext i
        exact Subtype.ext (map_smul (E o i) c x) }
  refine ⟨Module.finrank K W, ?_⟩
  simpa [Module.finrank_pi, Module.finrank_pi_fintype] using e.finrank_eq

private lemma traceFormula (o : Fin m)
    (φ : Matrix (Fin m) (Fin m) K →ₗ[K] K)
    (h : ∀ A B, φ (A * B) = φ (B * A)) (A : Matrix (Fin m) (Fin m) K) :
    φ A = Matrix.trace A * φ (Matrix.single o o 1) := by
  have step (i : Fin m) :
      φ (Matrix.single i i 1 * A) = A i i * φ (Matrix.single o o 1) := by
    have eq : Matrix.single o i 1 * A * Matrix.single i o 1 =
        A i i • Matrix.single o o (1 : K) := by
      ext a b
      by_cases hb : b = o
      · subst b
        by_cases ha : a = o
        · subst a
          simp [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same]
        · simp [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ ha,
            Ne.symm ha]
      · simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, Ne.symm hb]
    rw [← smul_eq_mul (A i i), ← map_smul, ← eq, h _ (Matrix.single i o 1), ← mul_assoc]
    simp
  calc
    φ A = φ ((∑ i, Matrix.single i i 1) * A) := by rw [unitsSum, one_mul]
    _ = _ := by simp only [Finset.sum_mul, map_sum, step, Matrix.trace, Matrix.diag_apply]

private def amp (K : Type) [Field K] (m k : ℕ) :
    Matrix (Fin m) (Fin m) K →ₐ[K] Matrix (Fin m × Fin k) (Fin m × Fin k) K where
  toFun A := Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
  map_one' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Matrix.one_apply]
    split_ifs <;> simp_all
  map_mul' := by
    intro A B
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : a = b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, h]
  commutes' := by
    intro c
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp_all

end UHFProof

open UHFProof

theorem OMA.solution : type_of% @OMA.S_mo_311079.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g h
      funext i
      simpa using congrArg (fun A : Matrix (Fin m) (Fin m) K => A i i) h
    · intro A
      constructor
      · intro h
        refine ⟨fun i => A i i, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst j
          simp
        · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, hij]
            using congrArg (fun B : Matrix (Fin m) (Fin m) K => B i j)
              (h (fun t => if t = j then 1 else 0))
      · rintro ⟨g, rfl⟩ f
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        simp [mul_comm]
    · intro hm
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨1, by omega⟩
      have hij : i ≠ j := by simp [i,j]
      refine ⟨Matrix.single i i 1, Matrix.single i j 1, ?_⟩
      intro h
      simpa [Matrix.single_apply, hij] using
        congrArg (fun B : Matrix (Fin m) (Fin m) K => B i j) h
    · intro hm A
      let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      constructor
      · intro h
        obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := A)
          (fun i j _ => (h _).symm)
        exact ⟨c, by rw [← hc]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
      · rintro ⟨c, rfl⟩ B
        simp
  · intro K _ _ m k hk
    let o : Fin k := ⟨0, hk⟩
    let ι : (Fin m → K) →ₐ[K] (Fin m × Fin k → K) :=
      { toFun := fun f p => f p.1
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    refine ⟨ι, amp K m k, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro f g h
      funext i
      exact congrFun h (i,o)
    · intro A B h
      ext i j
      simpa [amp] using congrArg
        (fun C : Matrix (Fin m × Fin k) (Fin m × Fin k) K => C (i,o) (j,o)) h
    · intro f
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [amp, ι, Matrix.diagonal_apply]
      split_ifs <;> simp_all <;> rfl
    · intro A
      ext p q
      simp [amp, eq_comm]
      split <;> simp
  · intro K _ _ m hm
    have hm' : (m : K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    dsimp only
    refine ⟨fun A B => by rw [trace_mul_comm], ?_, ?_, ?_, ?_⟩
    · simp [hm']
    · intro f
      simp
    · intro k hk A
      have hk' : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, ← Finset.mul_sum]
      field_simp
    · intro φ h h1 A
      let o : Fin m := ⟨0, hm⟩
      have e := traceFormula o φ h 1
      rw [h1, Matrix.trace_one, Fintype.card_fin] at e
      rw [traceFormula o φ h A, mul_comm, ← inv_mul_cancel_left₀ hm' (φ _), ← e, mul_one]
  · intro K _ m n hm hn
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    refine ⟨fun ψ => RingHom.injective ψ.toRingHom, ?_⟩
    constructor
    · rintro ⟨ψ⟩
      exact divides ⟨0, hm⟩ (Matrix.toLinAlgEquiv'.toAlgHom.comp ψ)
    · rintro ⟨k, rfl⟩
      exact ⟨(Matrix.reindexAlgEquiv K K finProdFinEquiv).toAlgHom.comp (amp K m k)⟩
