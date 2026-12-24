import OMAStatements.S_arxiv_2506_06932
import Mathlib

open OMA.S_arxiv_2506_06932 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932.main := by
  intro p _ d m
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have mem : ∀ k (X : Matrix d d ℤ_[p]), X ∈ lattice p d k ↔ ∃ Y, (p:ℤ_[p])^k • Y = X := by
    intro k X; simp [lattice, scale]
  have cancel : ∀ (X Y : Matrix d d ℤ_[p]), (p:ℤ_[p]) • X = (p:ℤ_[p]) • Y → X = Y :=
    fun X Y h => by
      ext i j
      have := congrFun (congrFun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hp this
  let φ : lattice p d m →ₗ[ℤ_[p]] lattice p d (m+1) :=
    { toFun := fun A => ⟨(p:ℤ_[p]) • A.val, by
        obtain ⟨Y, hY⟩ := (mem m _).1 A.2
        exact (mem (m+1) _).2 ⟨Y, by rw [← hY, smul_smul, ← pow_succ']⟩⟩
      map_add' := fun A B => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c A => Subtype.ext (smul_comm _ _ _) }
  let ψ := (nextLattice p d (m+1)).mkQ ∘ₗ φ
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨B, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨Y, hY⟩ := (mem (m+1) _).1 B.2
    refine ⟨⟨(p:ℤ_[p])^m • Y, (mem m _).2 ⟨Y, rfl⟩⟩, ?_⟩
    show Submodule.Quotient.mk (φ _) = Submodule.Quotient.mk B
    congr 1
    apply Subtype.ext
    show (p:ℤ_[p]) • ((p:ℤ_[p])^m • Y) = B.val
    rw [← hY, smul_smul, ← pow_succ']
  have hker : LinearMap.ker ψ = nextLattice p d m := by
    ext A
    rw [LinearMap.mem_ker]
    show Submodule.Quotient.mk (φ A) = 0 ↔ A ∈ nextLattice p d m
    rw [Submodule.Quotient.mk_eq_zero]
    show (p:ℤ_[p]) • A.val ∈ lattice p d (m+1+1) ↔ A.val ∈ lattice p d (m+1)
    rw [mem, mem]
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨Y, cancel _ _ ?_⟩
      rw [← hY, smul_smul, ← pow_succ']
    · rintro ⟨Y, hY⟩
      exact ⟨Y, by rw [← hY, smul_smul, ← pow_succ']⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hsurj), fun A B hB => ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  show Submodule.Quotient.mk (φ A) = Submodule.Quotient.mk B
  congr 1
  exact Subtype.ext hB.symm
