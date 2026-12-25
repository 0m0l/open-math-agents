import OMAStatements.S_mo_272310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272310.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ n
    let act (M : Matrix (Fin n) (Fin n) R) : Module.End R (Fin n → A) :=
      { toFun := fun v i ↦ ∑ j : Fin n, M i j • v j
        map_add' := fun v w ↦ by
          funext i; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          funext i
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ smul_comm (M i j) r (v j) }
    let φ : Matrix (Fin n) (Fin n) R →+* Module.End R (Fin n → A) :=
      { toFun := act
        map_one' := by
          apply LinearMap.ext; intro v; funext i
          change ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j • v j = v i
          simp [Matrix.one_apply]
        map_mul' := fun M N ↦ by
          apply LinearMap.ext; intro v; funext i
          change ∑ k : Fin n, (M * N) i k • v k = ∑ j : Fin n, M i j • ∑ k : Fin n, N j k • v k
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        map_zero' := by
          apply LinearMap.ext; intro v; funext i
          change ∑ j : Fin n, (0 : R) • v j = 0; simp
        map_add' := fun M N ↦ by
          apply LinearMap.ext; intro v; funext i
          change ∑ j : Fin n, (M i j + N i j) • v j = (∑ j, M i j • v j) + ∑ j, N i j • v j
          simp only [add_smul, Finset.sum_add_distrib] }
    refine ⟨φ, fun M v i ↦ rfl, fun hfaith M N hMN ↦ ?_⟩
    ext i j
    apply sub_eq_zero.mp
    apply hfaith
    intro a
    let ej : Fin n → A := Pi.single j a
    have h := congrFun (congrArg (fun f : Module.End R (Fin n → A) ↦ f ej) hMN) i
    change ∑ k : Fin n, M i k • ej k = ∑ k : Fin n, N i k • ej k at h
    have hsM : ∑ k : Fin n, M i k • ej k = M i j • a := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hk; simp [ej, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsN : ∑ k : Fin n, N i k • ej k = N i j • a := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hk; simp [ej, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsM, hsN] at h
    rw [sub_smul, h, sub_self]
  · intro n
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    have hZ : Fintype.card ℤˣ = 2 := by decide
    simp [hZ]
  · dsimp only
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq_gt : 1 < Real.sqrt 5 := by
      have : (1 : ℝ) < 5 := by norm_num
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) this
    have hgt : 1 < (1 + Real.sqrt 5) / 2 := by linarith
    refine ⟨hgt, by nlinarith [h5], (pow_right_strictMono₀ hgt).injective⟩
