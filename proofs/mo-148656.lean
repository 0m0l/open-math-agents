import OMAStatements.S_mo_148656
import Mathlib

namespace OMA.MO148656

open OMA.S_mo_148656

open OMA.S_mo_148656

theorem six_zero (K : Type) [Field K] [CharP K 3] : (6 : K) = 0 := by
  have h := (CharP.cast_eq_zero_iff K 3 6).mpr (by norm_num)
  exact_mod_cast h

theorem two_ne (K : Type) [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  have h3 := (CharP.cast_eq_zero_iff K 3 2).mp h2
  omega

def dvec (K : Type) [Field K] : Index → K :=
  fun i => if i = Sum.inl 0 ∨ i = Sum.inr 0 then -1 else 1

theorem dmem (K : Type) [Field K] :
    Matrix.diagonal (dvec K) ∈ Matrix.symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [dvec, Matrix.J]

theorem cong_neg (K : Type) [Field K] :
    cong (⟨Matrix.diagonal (dvec K), dmem K⟩ : Matrix.symplecticGroup (Fin 3) K) (highest K) =
      -highest K := by
  show Matrix.diagonal (dvec K) * highest K * (Matrix.diagonal (dvec K)).transpose = -highest K
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [dvec, highest]

theorem main' :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 3],
      Function.Injective (brauerAction (K := K)) ∧
      (∃ f : K →ₗ[K] K, f ≠ 0 ∧
        ∀ d x, f (columnCell d x) = emptyCell d (f x)) ∧
      (∀ f : weyl K →ₗ[K] K,
        (∀ (g : Matrix.symplecticGroup (Fin 3) K) (x y : weyl K),
          y.val = cong g x.val → f y = f x) → f = 0) := by
  intro K _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro d d' h
    have e1 := congrFun h (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)
    have e2 := congrFun h (Matrix.single (Sum.inl 0) (Sum.inr 0) 1)
    have a0 := congrFun (congrFun e1 (Sum.inl 0)) (Sum.inl 1)
    have a1 := congrFun (congrFun e1 (Sum.inl 1)) (Sum.inl 0)
    have a2 := congrFun (congrFun e2 (Sum.inl 1)) (Sum.inr 1)
    simp [brauerAction, form, Matrix.J, Matrix.single_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three] at a0 a1 a2
    funext i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
  · refine ⟨LinearMap.id, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun f : K →ₗ[K] K => f 1) h
      simp at h1
    · intro d x
      have h6 : (6 : K) = 0 := six_zero K
      simp [columnCell, emptyCell, h6]
  · intro f hf
    have hmem : highest K ∈ weyl K := Submodule.subset_span ⟨1, by simp [cong]⟩
    have hneg : -highest K ∈ weyl K := (weyl K).neg_mem hmem
    have h1 : f ⟨-highest K, hneg⟩ = f ⟨highest K, hmem⟩ :=
      hf ⟨Matrix.diagonal (dvec K), dmem K⟩ ⟨highest K, hmem⟩ ⟨-highest K, hneg⟩
        (cong_neg K).symm
    have h2 : (⟨-highest K, hneg⟩ : weyl K) = -⟨highest K, hmem⟩ := rfl
    rw [h2, map_neg] at h1
    have hc : f ⟨highest K, hmem⟩ = 0 := by
      have h3 : (2 : K) * f ⟨highest K, hmem⟩ = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h (two_ne K)
      · exact h
    have key : weyl K ≤ (LinearMap.ker f).map (weyl K).subtype := by
      refine (Submodule.span_le (s := Set.range fun g : Matrix.symplecticGroup (Fin 3) K =>
        cong g (highest K))).mpr ?_
      rintro _ ⟨g, rfl⟩
      have hg : cong g (highest K) ∈ weyl K := Submodule.subset_span ⟨g, rfl⟩
      refine Submodule.mem_map.mpr ⟨⟨cong g (highest K), hg⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      rw [hf g ⟨highest K, hmem⟩ ⟨cong g (highest K), hg⟩ rfl]
      exact hc
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (key x.2)
    have hxy : y = x := Subtype.ext hyx
    rw [← hxy]
    exact LinearMap.mem_ker.mp hy

end OMA.MO148656

theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  exact OMA.MO148656.main'
