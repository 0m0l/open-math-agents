import OMAStatements.S_mo_368757

open OMA.S_mo_368757
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_368757.main := by
  classical
  intro a ha w N
  constructor
  · unfold thetaWindow factorizedWindow
    symm
    calc
      _ = ∑ c ∈ code, ∑ x ∈ (box a N).filter (fun x => residue x = c),
          ∏ i, term a w i (x i) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.prod_univ_sum]
        congr 1
        ext x
        simp only [Fintype.mem_piFinset, Finset.mem_filter, box]
        constructor
        · intro h
          exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩
        · rintro ⟨h, rfl⟩ i
          exact ⟨h i, rfl⟩
      _ = ∑ x ∈ (box a N).filter (fun x => residue x ∈ code), ∏ i, term a w i (x i) :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = _ := by
        congr 1
        ext x
        simp only [Finset.mem_filter, IsLattice]
  · intro x hx
    unfold box
    apply Fintype.mem_piFinset.mpr
    intro i
    have hsq : (2 * x i + a i).natAbs ^ 2 ≤ N :=
      (Finset.single_le_sum (f := fun j => (2 * x j + a j).natAbs ^ 2)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx
    have hab : (2 * x i + a i).natAbs ≤ N := by
      by_cases hz : (2 * x i + a i).natAbs = 0
      · omega
      · have hpos : 1 ≤ (2 * x i + a i).natAbs := by omega
        nlinarith
    have h1 : |2 * x i + a i| ≤ (N : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hab
    have h2 := abs_le.mp h1
    have h3 := le_abs_self (a i)
    have h4 := neg_le_abs (a i)
    rw [Int.abs_eq_natAbs] at h3 h4
    unfold interval bound
    apply Finset.mem_Icc.mpr
    omega
