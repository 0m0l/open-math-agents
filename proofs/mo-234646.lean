import OMAStatements.S_mo_234646
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Matrix.Mul

private lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  have hneg : Summable (fun k : ℕ => Real.exp (-c * ((-((k : ℕ) : ℤ) : ℤ) : ℝ) ^ 2)) := by
    refine hnat.congr fun k => ?_
    simp [sq]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

private lemma summable_fin_prod_exp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Summable (fun x : Fin n → ℤ => ∏ i : Fin n, Real.exp (-c * (x i : ℝ) ^ 2)) := by
  let g : ℤ → ℝ := fun k => Real.exp (-c * (k : ℝ) ^ 2)
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := fun _ => (Real.exp_pos _).le
  have hg_sum : Summable g := summable_exp_neg_mul_sq hc
  refine summable_of_sum_le (c := (∑' k : ℤ, g k) ^ n)
    (fun _ => Finset.prod_nonneg fun _ _ => hg_nonneg _) (fun s => ?_)
  let t : Finset ℤ := s.biUnion (fun x => Finset.univ.image x)
  have hs : s ⊆ Fintype.piFinset (fun _ : Fin n => t) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  calc ∑ x ∈ s, ∏ i : Fin n, g (x i)
      ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin n => t), ∏ i : Fin n, g (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg_nonneg _)
    _ = ∏ _i : Fin n, ∑ k ∈ t, g k :=
        (Finset.prod_univ_sum (t := fun _ : Fin n => t) (f := fun _ k => g k)).symm
    _ ≤ ∏ _i : Fin n, ∑' k : ℤ, g k :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hg_nonneg _)
          (fun _ _ => hg_sum.sum_le_tsum t (fun _ _ => hg_nonneg _))
    _ = (∑' k : ℤ, g k) ^ n := by simp

theorem OMA.solution : type_of% @OMA.S_mo_234646.main := by
  intro n M ⟨c, hc, hM⟩
  refine (summable_fin_prod_exp hc n).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h1 := hM (fun i => (x i : ℝ))
  have h2 : ∑ i : Fin n, -c * (x i : ℝ) ^ 2 = -(c * ∑ i : Fin n, (x i : ℝ) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith
