import OMAReductions.R_oeis_a109904_R1

/-!
OEIS A109904 (Sudharsan Rajendiran), reduction by survexman.
The candidate at 1 preserves the lower bound. A finite nonempty supremum
is attained, so the filter preserves primality. We use the Finset lattice
lemmas of Mario Carneiro and Mathlib contributors.
-/

open OMA.S_oeis_a109904

theorem OMA.solution : OMA.R_oeis_a109904_R1.H1 := by
  have step (m : ℕ) (hp : m.Prime) (hm : 5 ≤ m) :
      (OMA.S_oeis_a109904.next m).Prime ∧ 5 ≤ OMA.S_oeis_a109904.next m := by
    let f := fun k : ℕ => k * (m - k) + 1
    let S := (Finset.Icc 1 (m / 2)).filter fun k => (f k).Prime
    have h : f 1 = m := by simp [f]; omega
    have h1 : 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [h]; exact hp⟩
    change (S.sup f).Prime ∧ 5 ≤ S.sup f
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup S ⟨1, h1⟩ f
    exact ⟨by rw [he]; exact (Finset.mem_filter.mp hk).2, hm.trans (h.ge.trans (Finset.le_sup (f := f) h1))⟩
  have inv (j : ℕ) : (b j).Prime ∧ 5 ≤ b j := by
    induction j with
    | zero => exact ⟨by decide, le_rfl⟩
    | succ j ih => exact step (b j) ih.1 ih.2
  exact fun n _ => inv (n - 1)

