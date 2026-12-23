import OMAStatements.S_arxiv_2203_11037
import Mathlib
open OMA.S_arxiv_2203_11037

private lemma ins (a b : ℕ) (h : a ≤ b+1) : Finset.Icc a (b+1) = insert (b+1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hb hz hr
  let rec hp (n m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) : 0 < Z n m := by
    by_cases e : (n,m) = (1,1)
    · simpa [Prod.mk.injEq] using (show 0 < Z n m by obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact hb)
    rw [hr n m hm hn e]
    apply mul_pos (hw ..)
    by_cases h : m ≤ n-1
    · apply add_pos_of_pos_of_nonneg (hp _ _ hm h)
      by_cases t : 1 ≤ m-1
      · exact (hp _ _ t (by omega)).le
      · rw [hz _ _ (by omega)]
    · rw [hz _ _ (by omega), zero_add]
      simp only [Prod.mk.injEq] at e
      apply hp <;> omega

  termination_by n+m
  decreasing_by all_goals omega
  refine ⟨hp, ?_, ?_⟩
  · intro n m hm hn
    have a := (hp (n-1) m (by omega) (by omega)).ne'
    have b := (hp n (m-1) (by omega) (by omega)).ne'
    have c := (hp (n-1) (m-1) (by omega) (by omega)).ne'
    unfold U V
    rw [hr n m (by omega) (by omega) (by simp; omega)]
    constructor <;> field_simp <;> ring
  have row (k : ℕ) : Z (k+2) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (k+2), w i 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hr _ 1 (by omega) (by omega) (by simp), hz _ 0 (by simp)]
      simp only [Nat.add_sub_cancel, add_zero, Nat.reduceSub, Nat.succ_add, Nat.succ_sub_one] at *
      rw [ins 3 (k+2) (by omega), Finset.prod_insert (by simp), ih]
      ring
  have diag : Z 2 2 = w 2 2 * Z 2 1 := by
    rw [hr 2 2 (by decide) (by decide) (by decide), hz 1 2 (by decide)]; simp
  have form (k : ℕ) : Z (k+2) 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 (k+2), (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k+2), w j 2 := by
    induction k with
    | zero => simpa [mul_comm] using diag
    | succ k ih =>
      rw [hr _ 2 (by omega) (by omega) (by simp), row, Nat.succ_add, ins 2 (k+2) (by omega), Finset.sum_insert (by simp)]
      simp only [Nat.succ_sub_one, Nat.add_sub_cancel, Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton, ih]
      have eq : ∀ l ∈ Finset.Icc 2 (k+2), (∏ j ∈ Finset.Icc l (k+2+1), w j 2) = w (k+2+1) 2 * ∏ j ∈ Finset.Icc l (k+2), w j 2 := by
        intro l hl
        rw [ins l (k+2) (by have := (Finset.mem_Icc.mp hl).2; omega), Finset.prod_insert (by simp)]
      rw [Finset.sum_congr rfl (fun l hl => congrArg (fun x => (∏ i ∈ Finset.Icc 3 l, w i 1)*x) (eq l hl))]
      simp_rw [mul_left_comm _ (w (k+2+1) 2) _, ← Finset.mul_sum]
      ring
  intro k
  rw [Nat.add_comm 2 k, form, diag]
  field_simp [(hw 2 2).ne', (hp 2 1 (by decide) (by decide)).ne']
