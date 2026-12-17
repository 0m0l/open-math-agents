import OMAStatements.S_mo_51489

open OMA.S_mo_51489

private theorem cast_gcd_finset {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    s.gcd (fun i => (k i : ℤ)) = ((s.gcd k : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    simp only [← Int.coe_gcd, Int.gcd_natCast_natCast, gcd_eq_nat_gcd]

private theorem lift_phase (g : ℕ) (hg : 0 < g) (u : Phase) :
    ∃ t : Phase, g • t = u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨((r / (g : ℝ) : ℝ) : Phase), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  congr 1
  exact mul_div_cancel₀ r h |>.trans (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_51489.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n w hw
    obtain ⟨i, hi⟩ := hw
    let g := Finset.univ.gcd w
    have hg : 0 < g := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hi.ne' (Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i))
    obtain ⟨k, hk, hkg⟩ := Finset.extract_gcd w (s := Finset.univ)
      ⟨i, Finset.mem_univ i⟩
    have hwk : ∀ i, w i = g * k i := fun i => hk i (Finset.mem_univ i)
    obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i => (k i : ℤ))
    rw [cast_gcd_finset, hkg] at ha
    have ha' : ∑ i, a i * (k i : ℤ) = 1 := by
      simpa [mul_comm] using ha.symm
    refine ⟨g, k, a, rfl, hg, hwk, ha', ?_⟩
    intro p q
    constructor
    · intro h
      obtain ⟨t, ht⟩ := lift_phase g hg ((∑ j, a j • q j) - ∑ j, a j • p j)
      refine ⟨t, ?_⟩
      funext i
      have he := congrFun h i
      change p i - (k i : ℤ) • (∑ j, a j • p j) =
        q i - (k i : ℤ) • (∑ j, a j • q j) at he
      rw [rotate, hwk, mul_nsmul, ht, ← natCast_zsmul, zsmul_sub]
      calc
        q i = (q i - (k i : ℤ) • (∑ j, a j • q j)) +
          (k i : ℤ) • (∑ j, a j • q j) := by abel
        _ = _ := by rw [← he]; abel
    · rintro ⟨t, rfl⟩
      let u : Phase := g • t
      have hr : ∀ j, rotate w t p j = p j + (k j : ℤ) • u := by
        intro j
        rw [rotate, hwk, mul_nsmul, natCast_zsmul]
      have hs : (∑ j, a j • rotate w t p j) = (∑ j, a j • p j) + u := by
        simp_rw [hr, zsmul_add, ← mul_zsmul]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, ha', one_zsmul]
      funext i
      simp only [encode]
      rw [hs, hr i, zsmul_add]
      abel
  · intro n p q
    constructor
    · intro h
      refine ⟨0, ?_⟩
      funext j
      simp [rotate, ← h]
    · rintro ⟨t, ht⟩
      funext j
      have h := congrFun ht j
      simpa [rotate] using h.symm
  · intro X Y Z inst f h mass _ _ he
    unfold entropy
    simp_rw [he]
  · intro S y hy
    dsimp
    constructor
    · intro z hz
      exact Finset.prod_eq_zero hz (by simp)
    · apply Finset.prod_pos
      intro z hz
      have hne : y ≠ z := fun h => hy (h.symm ▸ hz)
      by_contra! h
      have h1 : y.1 - z.1 = 0 := by nlinarith [sq_nonneg (y.1-z.1), sq_nonneg (y.2-z.2)]
      have h2 : y.2 - z.2 = 0 := by nlinarith [sq_nonneg (y.1-z.1), sq_nonneg (y.2-z.2)]
      exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
