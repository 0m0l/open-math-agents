import OMAStatements.S_mo_482067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482067.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G L ι _ _ n ρ σ χ htw H
    have hnorm : H.Normal := Subgroup.normal_iInf_normal fun i ↦ (χ i).normal_ker
    refine ⟨hnorm, fun h hh i ↦ ?_⟩
    have hker : h ∈ (χ i).ker := Subgroup.mem_iInf.mp hh i
    have h1 : (χ i h : L) = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hker)
    rw [htw i h, h1, one_smul]
  · intro L ι _ σ
    refine ⟨{
      carrier := {x : L | ∀ i : ι, σ i x = x}
      mul_mem' := fun {x y} hx hy i ↦ by rw [map_mul, hx i, hy i]
      one_mem' := fun i ↦ map_one (σ i)
      add_mem' := fun {x y} hx hy i ↦ by rw [map_add, hx i, hy i]
      zero_mem' := fun i ↦ map_zero (σ i)
      neg_mem' := fun {x} hx i ↦ by rw [map_neg, hx i]
      inv_mem' := fun {x} hx i ↦ by rw [map_inv₀, hx i] }, rfl⟩
  · intro G L _ _ k χ hfin H
    let Φ : G →* ∀ i : Fin k, (χ i).range :=
      { toFun := fun g i ↦ ⟨χ i g, g, rfl⟩
        map_one' := by funext i; exact Subtype.ext (map_one (χ i))
        map_mul' := fun g h ↦ by funext i; exact Subtype.ext (map_mul (χ i) g h) }
    have hker : Φ.ker = H := by
      ext g
      rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
      constructor
      · intro hg i
        exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (congrFun hg i))
      · intro hg
        funext i
        exact Subtype.ext (MonoidHom.mem_ker.mp (hg i))
    have : H.Normal := Subgroup.normal_iInf_normal fun i ↦ (χ i).normal_ker
    have hq_e : (G ⧸ H) ≃* Φ.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange Φ)
    have hdvd : Nat.card Φ.range ∣ Nat.card (∀ i : Fin k, (χ i).range) :=
      Subgroup.card_subgroup_dvd_card Φ.range
    rw [Nat.card_congr hq_e.toEquiv]
    have hpi : Nat.card (∀ i : Fin k, (χ i).range) = ∏ i : Fin k, Nat.card (χ i).range := by
      have : ∀ i : Fin k, Fintype (χ i).range := fun i ↦ Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ ↦ (Nat.card_eq_fintype_card).symm
    rwa [hpi] at hdvd
  · intro L _ n σ A B c d hA hB
    have hmap_mul : (A * B).map σ = A.map σ * B.map σ := by
      ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [hmap_mul, hA, hB, smul_mul_smul_comm]
