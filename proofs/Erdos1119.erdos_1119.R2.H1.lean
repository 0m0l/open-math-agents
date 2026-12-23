import OMAReductions.R_Erdos1119_erdos_1119_R2

-- Step H1 of reductions/Erdos1119.erdos_1119.R2.lean (reduction PR #302041 by @bigdegenenergy).

/-! Proof of the polynomial-family step `H1` (own argument, proverW46): let `V` be the set of
values of members of `F` at the points `0, 1, 2, …`; `#V ≤ ℵ₀ * m = m`. A member whose polynomial
has degree `d` is determined by its values at `0, …, d`
(`Polynomial.eq_of_natDegree_lt_card_of_eval_eq`), so the degree-`d` stratum injects into
`Fin (d + 1) → V`, of cardinality `≤ m ^ (d + 1) ≤ m`; the countable union of strata has `≤ m`. -/

open Cardinal in
theorem OMA.solution : OMA.R_Erdos1119_erdos_1119_R2.H1 := by
  intro m hm _hmc F hF hval
  classical
  have hm0 : ℵ₀ ≤ m := hm.le
  let V : Set ℂ := ⋃ i : ℕ, {y : ℂ | ∃ f ∈ F, f (i : ℂ) = y}
  have hVm : #V ≤ m := by
    calc #V ≤ Cardinal.sum (fun i : ℕ => #{y : ℂ | ∃ f ∈ F, f (i : ℂ) = y}) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ℕ => m) := Cardinal.sum_le_sum _ _ (fun i => hval (i : ℂ))
      _ = ℵ₀ * m := by rw [Cardinal.sum_const']; simp
      _ = m := Cardinal.aleph0_mul_eq hm0
  let P : F → Polynomial ℂ := fun f => Classical.choose (hF f.1 f.2)
  have hP : ∀ f : F, f.1 = fun z => (P f).eval z := fun f => Classical.choose_spec (hF f.1 f.2)
  have key : ∀ d : ℕ, #{f : F | (P f).natDegree = d} ≤ m := by
    intro d
    let φ : {f : F | (P f).natDegree = d} → (Fin (d + 1) → V) := fun f i =>
      ⟨f.1.1 ((i : ℕ) : ℂ), Set.mem_iUnion.mpr ⟨(i : ℕ), f.1.1, f.1.2, rfl⟩⟩
    have hinj : Function.Injective φ := by
      intro f g hfg
      have hval' : ∀ i : Fin (d + 1), f.1.1 ((i : ℕ) : ℂ) = g.1.1 ((i : ℕ) : ℂ) := by
        intro i
        exact congrArg Subtype.val (congrFun hfg i)
      have hf2 : (P f.1).natDegree = d := f.2
      have hg2 : (P g.1).natDegree = d := g.2
      have hpq : P f.1 = P g.1 := by
        apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (P f.1) (P g.1)
          (f := fun i : Fin (d + 1) => ((i : ℕ) : ℂ))
        · intro i j hij
          have hij' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := hij
          exact Fin.ext (by exact_mod_cast hij')
        · intro i
          have := hval' i
          rw [hP f.1, hP g.1] at this
          exact this
        · rw [hf2, hg2, Fintype.card_fin]
          omega
      apply Subtype.ext
      apply Subtype.ext
      rw [hP f.1, hP g.1, hpq]
    calc #{f : F | (P f).natDegree = d} ≤ #(Fin (d + 1) → V) :=
          Cardinal.mk_le_of_injective hinj
      _ = #V ^ ((d + 1 : ℕ) : Cardinal) := by rw [← Cardinal.power_def, Cardinal.mk_fin]
      _ ≤ m ^ ((d + 1 : ℕ) : Cardinal) := Cardinal.power_le_power_right hVm
      _ = m ^ (d + 1) := by rw [Cardinal.power_natCast]
      _ ≤ m := Cardinal.power_nat_le hm0
  have hcover : (Set.univ : Set F) = ⋃ d : ℕ, {f : F | (P f).natDegree = d} := by
    ext f
    simp
  calc #F = #(Set.univ : Set F) := Cardinal.mk_univ.symm
    _ = #(⋃ d : ℕ, {f : F | (P f).natDegree = d}) := by rw [hcover]
    _ ≤ Cardinal.sum (fun d : ℕ => #{f : F | (P f).natDegree = d}) :=
          Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ℕ => m) := Cardinal.sum_le_sum _ _ key
    _ = ℵ₀ * m := by rw [Cardinal.sum_const']; simp
    _ = m := Cardinal.aleph0_mul_eq hm0
