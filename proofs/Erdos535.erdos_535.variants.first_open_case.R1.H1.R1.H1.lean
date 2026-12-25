import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R1_H1_R1.H1 := by
  classical
  intro k hk F hF
  have bound : k ^ k ≤ 3 ^ k * k.factorial := by
    have h : (k : ℝ) ^ k / k.factorial ≤ (3 : ℝ) ^ k := calc
      _ ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp h
  let U := F.biUnion id
  let C := ↥U → Fin k
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let extC (c : C) (x : ℕ) := if h : x ∈ U then c ⟨x, h⟩ else ⟨0, hk⟩
  let good (c : C) (A : Finset ℕ) := Function.Bijective (fun x : A => extC c x)
  have count (A : Finset ℕ) (ha : A ∈ F) :
      Fintype.card C ≤ 3 ^ k * (univ.filter fun c : C => good c A).card := by
    let R := univ.filter fun c : C => good c A
    have sub : A ⊆ U := fun x hx => mem_biUnion.mpr ⟨A, ha, hx⟩
    let inc (x : A) : U := ⟨x, sub x.property⟩
    let paint (e : ↥A ≃ Fin k) (c : C) : C :=
      fun x => if h : x.val ∈ A then e ⟨x, h⟩ else c x
    have onA (e : ↥A ≃ Fin k) (c : C) (x : A) : paint e c (inc x) = e x := by
      simp [paint, inc, x.property]
    have memR (e : ↥A ≃ Fin k) (c : C) : paint e c ∈ R := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have eq : (fun x : A => extC (paint e c) x) = ⇑e := by
        funext x
        unfold extC
        rw [dif_pos (sub x.property)]
        exact onA e c x
      unfold good
      rw [eq]
      exact e.bijective
    -- Save the overwritten colors to recover the original coloring.
    let save : (↥A ≃ Fin k) × C → ↥R × (↥A → Fin k) :=
      fun p => (⟨paint p.1 p.2, memR _ _⟩, fun x => p.2 (inc x))
    have inj : Function.Injective save := by
      rintro ⟨e,c⟩ ⟨f,d⟩ h
      have hp : paint e c = paint f d := congrArg (fun p => p.1.val) h
      refine Prod.ext ?_ ?_
      · apply Equiv.ext
        intro x
        exact (onA e c x).symm.trans ((congrFun hp (inc x)).trans (onA f d x))
      · funext x
        by_cases hx : x.val ∈ A
        · exact congrFun (congrArg Prod.snd h) ⟨x, hx⟩
        · simpa [paint, hx] using congrFun hp x
    have n := Fintype.card_le_of_injective save inj
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_equiv (Fintype.equivFinOfCardEq
      (show Fintype.card ↥A = k by simp [hF A ha])), Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fun (α := ↥A), Fintype.card_fin,
      Fintype.card_coe, hF A ha] at n
    apply le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    refine n.trans ((Nat.mul_le_mul_left R.card bound).trans_eq ?_)
    change R.card * (3 ^ k * k.factorial) = k.factorial * (3 ^ k * R.card)
    ac_rfl
  have total : (∑ _c : C, F.card) ≤ ∑ c : C, 3 ^ k * (F.filter (good c)).card := by
    calc
      _ = ∑ _A ∈ F, Fintype.card C := by simp [mul_comm]
      _ ≤ ∑ A ∈ F, 3 ^ k * (univ.filter fun c : C => good c A).card := sum_le_sum count
      _ = _ := by
        simp only [card_filter, ← mul_sum]
        rw [sum_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨extC c, F.filter (good c), filter_subset _ _,
    fun _ h => (mem_filter.mp h).2, hc⟩
