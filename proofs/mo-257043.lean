import OMAStatements.S_mo_257043
import Mathlib
open OMA.S_mo_257043

namespace OMA.S_mo_257043
namespace Sol

lemma H {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs z : Fin n → ℝ)
    (hz : ∀ j, xs j = 0 → z j = 0) (r : Fin m) :
    A.mulVec z r = ∑ i : supp xs, z i * A r i := by
  calc A.mulVec z r = ∑ j, A r j * z j := rfl
    _ = ∑ j ∈ supp xs, A r j * z j := (Finset.sum_subset (Finset.subset_univ _) (by
        intro j _ hj
        have : xs j = 0 := by simpa [supp] using hj
        simp [hz j this])).symm
    _ = ∑ i : supp xs, A r i * z i := (Finset.sum_coe_sort (supp xs) (fun j => A r j * z j)).symm
    _ = _ := by simp [mul_comm]

lemma mem_supp {n : ℕ} (xs : Fin n → ℝ) (j : Fin n) (h : xs j ≠ 0) : j ∈ supp xs := by
  simp [supp, h]

end Sol
end OMA.S_mo_257043

theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ hA hy hx hxy
  refine ⟨?_, ?_⟩
  · intro hnli
    rw [Fintype.linearIndependent_iff] at hnli
    push_neg at hnli
    obtain ⟨g, hg, i0, hi0⟩ := hnli
    let c : Fin n → ℝ := fun j => if h : xs j ≠ 0 then g ⟨j, Sol.mem_supp xs j h⟩ else 0
    have hc0 : ∀ j, xs j = 0 → c j = 0 := by intro j h; simp [c, h]
    have hcg : ∀ i : supp xs, c i = g i := by
      intro i
      have h : xs i ≠ 0 := by simpa [supp] using i.2
      simp [c, h]
    have hAc : A.mulVec c = 0 := by
      funext r
      rw [Sol.H A xs c hc0 r]
      have := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Pi.zero_apply] at this
      simpa [hcg] using this
    set S : ℝ := ∑ j, |c j| / xs j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hx j))
    set ε : ℝ := 1 / (1 + S) with hε
    have hεpos : 0 < ε := by positivity
    have key : ∀ j, ε * |c j| ≤ xs j := by
      intro j
      by_cases h : xs j = 0
      · simp [hc0 j h, h]
      · have hp : 0 < xs j := lt_of_le_of_ne (hx j) (Ne.symm h)
        have h1 : |c j| / xs j ≤ S :=
          Finset.single_le_sum (f := fun j => |c j| / xs j)
            (fun j _ => div_nonneg (abs_nonneg _) (hx j)) (Finset.mem_univ j)
        rw [div_le_iff₀ hp] at h1
        rw [hε, one_div, inv_mul_le_iff₀ (by positivity)]
        nlinarith
    refine ⟨fun j => xs j + ε * c j, ?_, ?_, ?_⟩
    · intro j
      have := key j
      have h2 := neg_abs_le (c j)
      nlinarith
    · have : A.mulVec (fun j => xs j + ε * c j) = A.mulVec xs + ε • A.mulVec c := by
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]; rfl
      rw [this, hAc, hxy]; simp
    · intro h
      have := congrFun h i0
      have h3 : c i0 = g i0 := hcg i0
      simp at this
      rcases this with h4 | h4
      · exact hεpos.ne' h4
      · exact hi0 (h3 ▸ h4)
  · intro hli
    constructor
    · intro hu x hx0 hxy'
      rw [hu x hx0 hxy']
    · intro hd x hx0 hxy'
      have hdxs : dvec xs ⬝ᵥ xs = 0 := by
        simp only [dotProduct]
        apply Finset.sum_eq_zero
        intro i _
        by_cases h : xs i = 0 <;> simp [dvec, h]
      have hterm : ∀ i, 0 ≤ dvec xs i * x i := by
        intro i; unfold dvec; split_ifs <;> simp [hx0 i]
      have hle : ∑ i, dvec xs i * x i ≤ 0 := by
        have := hd x hx0 hxy'; rw [hdxs] at this; exact this
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).1
        (le_antisymm hle (Finset.sum_nonneg (fun i _ => hterm i)))
      have hsupp : ∀ j, xs j = 0 → x j = 0 := by
        intro j hj
        have := hz j (Finset.mem_univ j)
        simpa [dvec, hj] using this
      rw [Fintype.linearIndependent_iff] at hli
      have hall := hli (fun i => x i - xs i) (by
        funext r
        have h1 := Sol.H A xs (fun j => x j - xs j) (by intro j hj; simp [hsupp j hj, hj]) r
        have h2 : A.mulVec (fun j => x j - xs j) = 0 := by
          have : (fun j => x j - xs j) = x - xs := rfl
          rw [this, Matrix.mulVec_sub, hxy', hxy]; simp
        have := congrFun h2 r
        rw [h1] at this
        simpa [cols, Finset.sum_apply] using this)
      funext j
      by_cases h : xs j = 0
      · simp [h, hsupp j h]
      · have := hall ⟨j, Sol.mem_supp xs j h⟩
        simpa [sub_eq_zero] using this
