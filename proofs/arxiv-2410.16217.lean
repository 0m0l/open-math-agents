import OMAStatements.S_arxiv_2410_16217
import Mathlib

open OMA.S_arxiv_2410_16217

theorem OMA.fold_16217 {n : ℕ} (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (Space n)) (hx : ∀ j, x (v j) = eig j • v j) (j : Fin n) :
    ∀ l : List (Fin n), (l.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) (v j)
      = (l.map (fun i => eig j - eig i)).prod • v j := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih, List.map_cons, List.prod_cons,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hx]
    rw [← sub_smul, smul_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hx S T
  have hF : ∀ s j, flagEndomorphism x eig s (v j) =
      (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod • v j :=
    fun s j => OMA.fold_16217 x eig v hx j _
  have hz : ∀ s j, j < s → (((List.finRange n).filter (fun i => i < s)).map
      (fun i => eig j - eig i)).prod = 0 := by
    intro s j hj
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨j, by simp [List.mem_filter, hj], sub_self _⟩
  have hnz : ∀ s, (((List.finRange n).filter (fun i => i < s)).map
      (fun i => eig s - eig i)).prod ≠ 0 := by
    intro s
    apply List.prod_ne_zero
    intro h
    rw [List.mem_map] at h
    obtain ⟨i, hi, he⟩ := h
    simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hi
    exact hi.ne' (hinj (sub_eq_zero.mp he))
  constructor
  · intro h s hs t ht
    have := h s hs t ht (v s) (Submodule.subset_span ⟨s, le_refl s, rfl⟩)
    rw [hF] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (hnz s)
  · intro h s hs t ht z hzm
    induction hzm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      rw [hF]
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (show j ≤ s from hj) with hlt | rfl
      · rw [hz s j hlt, zero_mul]
      · rw [h j hs t ht, mul_zero]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
