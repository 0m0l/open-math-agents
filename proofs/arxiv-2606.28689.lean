import OMAStatements.S_arxiv_2606_28689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n hn T hsym hnull
  set e : Fin (n+1) → (Fin (n+1) → ℝ) := fun a j => if a = j then 1 else 0 with he
  have hexp : ∀ x y, T x y = ∑ a, ∑ b, x a * y b * T (e a) (e b) := by
    have hv : ∀ v : Fin (n+1) → ℝ, v = ∑ a, v a • e a := fun v => by
      ext j; simp [he, Finset.sum_apply]
    intro x y
    conv_lhs => rw [hv x, hv y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have quad : ∀ a b : Fin (n+1) → ℝ, ∀ s : ℝ, T (a + s • b) (a + s • b) =
      T a a + 2 * s * T a b + s ^ 2 * T b b := by
    intro a b s
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym b a]; ring
  have key1 : ∀ i : Fin n, ∀ s : ℝ, s ^ 2 = 1 → T (e 0 + s • e i.succ) (e 0 + s • e i.succ) = 0 := by
    intro i s hs
    apply hnull
    · simp [he, (Fin.succ_ne_zero i).symm]
    · simp [OMA.S_arxiv_2606_28689.mink, he, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
      linear_combination hs
  have h0 : ∀ i : Fin n, T (e 0) (e i.succ) = 0 ∧ T (e i.succ) (e i.succ) = - T (e 0) (e 0) := by
    intro i
    have h1 := key1 i 1 (by norm_num)
    have h2 := key1 i (-1) (by norm_num)
    rw [quad] at h1 h2
    constructor <;> nlinarith
  have hij : ∀ i j : Fin n, i ≠ j → T (e i.succ) (e j.succ) = 0 := by
    intro i j hne
    have hw := hnull (e 0 + (3/5 : ℝ) • e i.succ + (4/5 : ℝ) • e j.succ) (by simp [he, (Fin.succ_ne_zero _).symm])
      (by
        simp [OMA.S_arxiv_2606_28689.mink, he, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj]
        rw [Fintype.sum_eq_add i j hne (fun x hx => by simp [Ne.symm hx.1, Ne.symm hx.2])]
        simp [hne, Ne.symm hne]
        norm_num)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw
    rw [hsym (e i.succ) (e 0), hsym (e j.succ) (e 0), hsym (e j.succ) (e i.succ)] at hw
    rw [(h0 i).1, (h0 j).1, (h0 i).2, (h0 j).2] at hw
    linarith
  have tval : ∀ i j : Fin n, T (e i.succ) (e j.succ) = if i = j then -T (e 0) (e 0) else 0 := by
    intro i j
    split_ifs with h
    · subst h; exact (h0 i).2
    · exact hij i j h
  have t0 : ∀ j : Fin n, T (e 0) (e j.succ) = 0 := fun j => (h0 j).1
  have t0' : ∀ j : Fin n, T (e j.succ) (e 0) = 0 := fun j => by rw [hsym]; exact (h0 j).1
  refine ⟨-T (e 0) (e 0), fun x y => ?_⟩
  rw [hexp]
  simp only [Fin.sum_univ_succ, t0, t0', tval, mul_zero, Finset.sum_const_zero, add_zero,
    mul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true, OMA.S_arxiv_2606_28689.mink, mul_add,
    Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring
