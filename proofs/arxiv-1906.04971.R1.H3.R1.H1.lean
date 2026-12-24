import OMAReductions.R_arxiv_1906_04971_R1_H3_R1
import Mathlib
open OMA.S_arxiv_1906_04971

theorem OMA.solution : OMA.R_arxiv_1906_04971_R1_H3_R1.H1 := by
  intro G inst S inv gen μ hm x
  let R (y : G) := ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = y
  have prod {y z : G} (hy : R y) (hz : R z) : R (y*z) := by
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨w,hw,rfl⟩ := hz
    refine ⟨v ++ w,fun s hs => ?_,List.prod_append⟩
    exact (List.mem_append.mp hs).elim (hv s) (hw s)
  have ex (y : G) : R y ∧ R y⁻¹ := by
    have mem : y ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
    induction mem using Subgroup.closure_induction with
    | one =>
      have h : R 1 := ⟨[],by simp,by simp⟩
      exact ⟨h,by simpa using h⟩
    | mem g hg =>
      have h : g ∈ S := hg
      exact ⟨⟨[g],by simpa using h,by simp⟩,⟨[g⁻¹],by simpa using inv g h,by simp⟩⟩
    | inv g _ ih => exact ⟨ih.2,by simpa using ih.1⟩
    | mul g h _ _ ig ih => exact ⟨prod ig.1 ih.1,by rw [mul_inv_rev]; exact prod ih.2 ig.2⟩
  have short (y : G) : ∃ w : List G, w.length = wordLength S y ∧
      (∀ s ∈ w, s ∈ S) ∧ w.prod = y := by
    obtain ⟨w,hw,hy⟩ := (ex y).1
    exact Nat.sInf_mem (s := {n | ∃ v : List G, v.length = n ∧
      (∀ s ∈ v, s ∈ S) ∧ v.prod = y}) ⟨_,w,rfl,hw,hy⟩
  have sub (y : G) : wordLength S (x*y) ≤ wordLength S x + wordLength S y := by
    obtain ⟨v,hlen,hv,hx⟩ := short x
    obtain ⟨w,hlen',hw,hy⟩ := short y
    apply Nat.sInf_le
    exact ⟨v ++ w,by simp [hlen,hlen'],fun s hs =>
      (List.mem_append.mp hs).elim (hv s) (hw s),by rw [List.prod_append,hx,hy]⟩
  obtain ⟨hn,hs,_,_,a,ha,he⟩ := hm
  have h := (hs.summable.mul_left (1 + (wordLength S x : ℝ))).add (he.div_const a)
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hn y) (by positivity)) ?_ h
  intro y
  have hy : (wordLength S y : ℝ) ≤ Real.exp (a * wordLength S y) / a := by
    apply (le_div_iff₀ ha).mpr
    linarith [Real.add_one_le_exp (a * wordLength S y)]
  have hh : (wordLength S (x*y) : ℝ) ≤ wordLength S x + (wordLength S y : ℝ) := by
    exact_mod_cast sub y
  apply (mul_le_mul_of_nonneg_left (show 1 + (wordLength S (x*y) : ℝ) ≤
    1 + (wordLength S x : ℝ) + Real.exp (a * wordLength S y) / a by linarith) (hn y)).trans
  exact le_of_eq (by ring)
