import OMAReductions.R_arxiv_2002_06221_R2_H4_R1
import Mathlib
open Finset

private def fits {k : ℕ} (A B D E : Fin k → ℝ) (N R : ℝ) : Prop :=
  ∃ i, A i ≤ N*R ∧ B i ≤ R ∧ D i ≤ N ∧ E i ≤ 1

private def input {k : ℕ} (A B D E : Fin k → ℝ) (δ N U K : ℝ) : Prop :=
  0 < δ ∧ 0 < N ∧ 0 < U ∧ 0 ≤ K ∧ K*U^2 ≤ 1 ∧
  fits A B D E N U ∧ ¬ fits A B D E N δ ∧
  (∀ i, B i ≤ U → D i ≤ N → E i ≤ 1 → 1 ≤ A i ∧ D i ≤ K*B i)

private def chosen {k : ℕ} (A B D E : Fin k → ℝ) (δ N U R T : ℝ) : Prop :=
  0 < R ∧ 0 < T ∧ δ < R ∧ R ≤ U ∧ T ≤ N ∧ 1 ≤ T*R ∧
  (∀ r, fits A B D E N r → R ≤ r) ∧
  ∃ i, A i = T*R ∧ B i ≤ R ∧ D i ≤ T ∧ E i ≤ 1

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2_H4_R1.H1 := by
  intro k A B D E δ N U K hi
  change input A B D E δ N U K at hi
  obtain ⟨dp,np,up,kn,small,⟨j,aj,bj,dj,ej⟩,low,safe⟩ := hi
  let S := univ.filter (fun i => D i ≤ N ∧ E i ≤ 1)
  have sj : j ∈ S := mem_filter.mpr ⟨mem_univ _,dj,ej⟩
  let cost := fun i => max (A i/N) (B i)
  obtain ⟨i,si,best⟩ := exists_min_image S cost ⟨j,sj⟩
  let R := cost i
  have ru : R ≤ U := (best _ sj).trans
    (max_le ((div_le_iff₀ np).mpr (by rw [mul_comm]; exact aj)) bj)
  have ai : A i ≤ R*N := (div_le_iff₀ np).mp (le_max_left _ _)
  have bi : B i ≤ R := le_max_right _ _
  obtain ⟨di,ei⟩ := (mem_filter.mp si).2
  have dr : δ < R := by
    by_contra! h
    apply low
    refine ⟨i,?_,bi.trans h,di,ei⟩
    rw [mul_comm N]
    exact ai.trans (mul_le_mul_of_nonneg_right h np.le)
  have rp := dp.trans dr
  obtain ⟨al,dl⟩ := safe i (bi.trans ru) di ei
  let T := A i / R
  have tp : 0 < T := div_pos (by linarith) rp
  have eq : T*R = A i := div_mul_cancel₀ _ rp.ne'
  have du : D i ≤ T := by
    apply le_of_mul_le_mul_right _ rp
    calc
      _ ≤ K*R*R := mul_le_mul_of_nonneg_right
        (dl.trans (mul_le_mul_of_nonneg_left bi kn)) rp.le
      _ = K*R^2 := by ring
      _ ≤ K*U^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le ru 2) kn
      _ ≤ T*R := by rw [eq]; exact small.trans al
  refine ⟨R,T,rp,tp,dr,ru,(div_le_iff₀ rp).mpr (by rw [mul_comm]; exact ai),
    by rw [eq]; exact al,?_,i,eq.symm,bi,du,ei⟩
  rintro r ⟨l,a,b,d,e⟩
  exact (best l (mem_filter.mpr ⟨mem_univ _,d,e⟩)).trans
    (max_le ((div_le_iff₀ np).mpr (by rw [mul_comm]; exact a)) b)
