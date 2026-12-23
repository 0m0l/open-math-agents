import OMAStatements.S_mo_337233
import Mathlib

-- Problem: mo-337233
-- Upstream: https://mathoverflow.net/questions/337233
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


local instance OMA.Aux_mo_337233.instMatLieRing' (n : ℕ) :
    LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  LieRing.ofAssociativeRing

namespace OMA.Aux_mo_337233

open Matrix

abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def E : M4 := Matrix.fromBlocks !![0, 0; 1, 0] !![1, 0; 0, -1] !![1, 0; 0, 1] !![0, -1; 0, 0]
def F : M4 := Matrix.fromBlocks !![0, 1; 0, 0] !![1, 0; 0, 3] !![3, 0; 0, -1] !![0, 0; -1, 0]
def H : M4 := Matrix.fromBlocks !![1, 0; 0, -1] !![0, 2; 2, 0] !![0, 2; 2, 0] !![-1, 0; 0, 1]

lemma EF : E * F - F * E = H := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [E, F, H, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

lemma HE : H * E - E * H = (2 : ℂ) • E := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [E, H, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

lemma HF : H * F - F * H = (-2 : ℂ) • F := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [F, H, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

def S : Submodule ℂ M4 := Submodule.span ℂ {E, F, H}

lemma mem_S_of_lie {x y : M4} (hx : x ∈ S) (hy : y ∈ S) : x * y - y * x ∈ S := by
  have base : ∀ a ∈ ({E, F, H} : Set M4), ∀ b ∈ ({E, F, H} : Set M4), a * b - b * a ∈ S := by
    have hE : E ∈ S := Submodule.subset_span (by simp)
    have hF : F ∈ S := Submodule.subset_span (by simp)
    have hH : H ∈ S := Submodule.subset_span (by simp)
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp
    · rw [EF]; exact hH
    · rw [← neg_sub, HE]; exact S.neg_mem (S.smul_mem _ hE)
    · rw [← neg_sub, EF]; exact S.neg_mem hH
    · simp
    · rw [← neg_sub, HF]; exact S.neg_mem (S.smul_mem _ hF)
    · rw [HE]; exact S.smul_mem _ hE
    · rw [HF]; exact S.smul_mem _ hF
    · simp
  have step : ∀ a ∈ ({E, F, H} : Set M4), ∀ y ∈ S, a * y - y * a ∈ S := by
    intro a ha y hy
    induction hy using Submodule.span_induction with
    | mem b hb => exact base a ha b hb
    | zero => simp
    | add u v _ _ hu hv =>
      have : a * (u + v) - (u + v) * a = (a * u - u * a) + (a * v - v * a) := by
        rw [mul_add, add_mul]; abel
      rw [this]; exact S.add_mem hu hv
    | smul c u _ hu =>
      have : a * (c • u) - (c • u) * a = c • (a * u - u * a) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [this]; exact S.smul_mem c hu
  induction hx using Submodule.span_induction with
  | mem a ha => exact step a ha y hy
  | zero => simp
  | add u v _ _ hu hv =>
    have : (u + v) * y - y * (u + v) = (u * y - y * u) + (v * y - y * v) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact S.add_mem hu hv
  | smul c u _ hu =>
    have : (c • u) * y - y * (c • u) = c • (u * y - y * u) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [this]; exact S.smul_mem c hu

def L : LieSubalgebra ℂ M4 :=
  { S with
    lie_mem' := fun {x y} hx hy => by
      rw [Ring.lie_def]; exact mem_S_of_lie hx hy }

lemma mem_L {x : M4} : x ∈ L ↔ x ∈ S := Iff.rfl

def u : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, 1]

lemma E_mulVec (v : Fin 2 ⊕ Fin 2 → ℂ) : E *ᵥ v =
    Sum.elim ![v (Sum.inr 0), v (Sum.inl 0) - v (Sum.inr 1)]
      ![v (Sum.inl 0) - v (Sum.inr 1), v (Sum.inl 1)] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [E, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma F_mulVec (v : Fin 2 ⊕ Fin 2 → ℂ) : F *ᵥ v =
    Sum.elim ![v (Sum.inl 1) + v (Sum.inr 0), 3 * v (Sum.inr 1)]
      ![3 * v (Sum.inl 0), -v (Sum.inl 1) - v (Sum.inr 0)] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [F, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

lemma ker_E (x : Fin 2 ⊕ Fin 2 → ℂ) (h : E *ᵥ x = 0) : x = x (Sum.inl 0) • u := by
  rw [E_mulVec] at h
  have h1 := congrFun h (Sum.inl 0)
  have h2 := congrFun h (Sum.inl 1)
  have h4 := congrFun h (Sum.inr 1)
  simp at h1 h2 h4
  have a3 : x (Sum.inr 1) = x (Sum.inl 0) := by linear_combination -h2
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [u, h1, h4, a3]

end OMA.Aux_mo_337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  open OMA.Aux_mo_337233 Matrix in
  refine ⟨2, L, two_pos, ?_, ?_, ?_⟩
  · intro X hX
    rw [mem_L] at hX
    induction hX using Submodule.span_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      simp only [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
      rcases ha with rfl | rfl | rfl <;>
      · ext i j
        rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [E, F, H, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | zero => exact LieSubalgebra.zero_mem _
    | add a b _ _ ha hb => exact LieSubalgebra.add_mem _ ha hb
    | smul c a _ ha => exact LieSubalgebra.smul_mem _ c ha
  · intro X hX
    rw [mem_L] at hX
    induction hX using Submodule.span_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl <;>
        simp [OMA.S_mo_337233.centerGen, E, F, H, Matrix.trace, Matrix.mul_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  · intro W hW
    have hEW : ∀ v ∈ W, E *ᵥ v ∈ W := hW E (Submodule.subset_span (by simp))
    have hFW : ∀ v ∈ W, F *ᵥ v ∈ W := hW F (Submodule.subset_span (by simp))
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    have key : ∀ x ∈ W, x ≠ 0 → E *ᵥ x = 0 → u ∈ W := by
      intro x hx hx0 hEx
      have hxu := ker_E x hEx
      generalize x (Sum.inl 0) = c at hxu
      subst hxu
      have hc : c ≠ 0 := by
        rintro rfl; exact hx0 (zero_smul _ _)
      exact (W.smul_mem_iff hc).1 hx
    have hE4 : ∀ x, E *ᵥ (E *ᵥ (E *ᵥ (E *ᵥ x))) = 0 := by
      intro x
      simp only [E_mulVec]
      funext i
      rcases i with i | i <;> fin_cases i <;> simp
    have huW : u ∈ W := by
      by_cases h1 : E *ᵥ v = 0
      · exact key v hv hv0 h1
      by_cases h2 : E *ᵥ (E *ᵥ v) = 0
      · exact key _ (hEW _ hv) h1 h2
      by_cases h3 : E *ᵥ (E *ᵥ (E *ᵥ v)) = 0
      · exact key _ (hEW _ (hEW _ hv)) h2 h3
      exact key _ (hEW _ (hEW _ (hEW _ hv))) h3 (hE4 v)
    have h1 := hFW _ huW
    have h2 := hFW _ h1
    have h3 := hFW _ h2
    rw [eq_top_iff]
    intro x _
    have hx : x = ((x (Sum.inl 0) + x (Sum.inr 1)) / 2) • u
        + ((x (Sum.inl 1) + x (Sum.inr 0)) / 6) • (F *ᵥ u)
        + ((x (Sum.inl 0) - x (Sum.inr 1)) / 12) • (F *ᵥ (F *ᵥ u))
        + ((x (Sum.inr 0) - x (Sum.inl 1)) / 36) • (F *ᵥ (F *ᵥ (F *ᵥ u))) := by
      simp only [F_mulVec]
      funext i
      rcases i with i | i <;> fin_cases i <;> simp [u] <;> ring
    rw [hx]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ huW) (W.smul_mem _ h1))
      (W.smul_mem _ h2)) (W.smul_mem _ h3)
