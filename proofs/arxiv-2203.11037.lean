import OMAStatements.S_arxiv_2203_11037
import Mathlib

open OMA.S_arxiv_2203_11037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hsupp hrec
  have key : ∀ N n m, n + m ≤ N → 0 ≤ Z n m ∧ (1 ≤ m → m ≤ n → 0 < Z n m) := by
    intro N
    induction N with
    | zero =>
      intro n m h
      have hm : m = 0 := by omega
      have : Z n m = 0 := hsupp n m (by omega)
      exact ⟨this.ge, fun h1 _ => by omega⟩
    | succ N ih =>
      intro n m h
      by_cases hin : 1 ≤ m ∧ m ≤ n
      · by_cases h11 : (n, m) = (1, 1)
        · simp only [Prod.mk.injEq] at h11
          obtain ⟨rfl, rfl⟩ := h11
          exact ⟨hZ11.le, fun _ _ => hZ11⟩
        · have hr := hrec n m hin.1 hin.2 h11
          have a := ih (n - 1) m (by omega)
          have b := ih n (m - 1) (by omega)
          have hpos : 0 < Z (n - 1) m + Z n (m - 1) := by
            by_cases hc : m ≤ n - 1
            · have := a.2 hin.1 hc; linarith [b.1]
            · have hn2 : 2 ≤ n := by
                by_contra hh
                apply h11
                have : n = 1 := by omega
                have : m = 1 := by omega
                subst_vars; rfl
              have := b.2 (by omega) (by omega); linarith [a.1]
          have : 0 < Z n m := by rw [hr]; exact mul_pos (hw n m) hpos
          exact ⟨this.le, fun _ _ => this⟩
      · have : Z n m = 0 := hsupp n m hin
        exact ⟨this.ge, fun h1 h2 => absurd ⟨h1, h2⟩ hin⟩
  have hpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := fun n m h1 h2 => (key (n + m) n m le_rfl).2 h1 h2
  refine ⟨hpos, ?_, ?_⟩
  · intro n m hm hmn
    have h11 : (n, m) ≠ (1, 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have hr := hrec n m (by omega) hmn.le h11
    have p1 := hpos (n - 1) m (by omega) (by omega)
    have p2 := hpos n (m - 1) (by omega) (by omega)
    have p3 := hpos (n - 1) (m - 1) (by omega) (by omega)
    unfold U V
    rw [hr]
    constructor
    · field_simp
    · field_simp
      ring
  · -- first column
    have hcol : ∀ l, 2 ≤ l → Z l 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 l, w i 1 := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => simp
      | succ l hl ih =>
        have hr := hrec (l + 1) 1 le_rfl (by omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
        rw [hr, Finset.prod_Icc_succ_top (by omega), show l + 1 - 1 = l by omega,
          hsupp (l + 1) (1 - 1) (by omega), add_zero, ih]
        ring
    have h22 : Z 2 2 = w 2 2 * Z 2 1 := by
      rw [hrec 2 2 (by norm_num) le_rfl (by decide), hsupp 1 2 (by omega)]
      norm_num
    have hsec : ∀ k : ℕ, Z (k + 2) 2 =
        ∑ l ∈ Finset.Icc 2 (k + 2), Z l 1 * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
      intro k
      induction k with
      | zero => simp [h22]; ring
      | succ k ih =>
        have hr : Z (k + 2 + 1) 2 = w (k + 2 + 1) 2 * (Z (k + 2) 2 + Z (k + 2 + 1) 1) := by
          have := hrec (k + 2 + 1) 2 (by omega) (by omega)
            (by intro h; simp only [Prod.mk.injEq] at h; omega)
          simpa using this
        rw [show k + 1 + 2 = k + 2 + 1 by ring, hr, ih,
          Finset.sum_Icc_succ_top (show 2 ≤ k + 2 + 1 by omega)
            (fun l => Z l 1 * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2),
          Finset.Icc_self, Finset.prod_singleton]
        have : ∀ l ∈ Finset.Icc 2 (k + 2),
            Z l 1 * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2 =
              (Z l 1 * ∏ j ∈ Finset.Icc l (k + 2), w j 2) * w (k + 2 + 1) 2 := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          rw [Finset.prod_Icc_succ_top (by omega)]
          ring
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
        ring
    intro k
    have p21 := hpos 2 1 (by norm_num) (by norm_num)
    have pw := hw 2 2
    rw [add_comm 2 k, hsec k, h22]
    have : ∀ l ∈ Finset.Icc 2 (k + 2), Z l 1 * ∏ j ∈ Finset.Icc l (k + 2), w j 2 =
        Z 2 1 * ((∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [hcol l hl.1]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    field_simp
