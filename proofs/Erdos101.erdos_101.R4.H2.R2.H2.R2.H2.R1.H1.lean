import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial

private lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma mvpoly_deg_le_one_eq (F : MvPolynomial (Fin 2) ℝ) (hd : F.totalDegree ≤ 1) :
    F = C (F.coeff 0) + C (F.coeff (Finsupp.single 0 1)) * X 0 +
      C (F.coeff (Finsupp.single 1 1)) * X 1 := by
  have hsum : F = ∑ d ∈ F.support, monomial d (F.coeff d) := F.as_sum
  have hsub : F.support ⊆ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd_mem
    have hdeg : d.sum (fun _ n => n) ≤ 1 := (MvPolynomial.le_totalDegree hd_mem).trans hd
    have hsum2 : d 0 + d 1 ≤ 1 := by
      have h01 : d.sum (fun _ n => n) = d 0 + d 1 := by
        rw [Finsupp.sum_fintype]
        · simp [Fin.sum_univ_two]
        · intro _; rfl
      omega
    have h0 : d 0 = 0 ∨ d 0 = 1 := by omega
    have h1 : d 1 = 0 ∨ d 1 = 1 := by omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · have hz : d = 0 := by ext i; fin_cases i <;> assumption
      simp [hz]
    · have hs : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs]
    · have hs : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs]
    · omega
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; simpa using DFunLike.congr_fun h 0
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; simpa using DFunLike.congr_fun h 1
  have hne12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h; simpa using DFunLike.congr_fun h 0
  nth_rw 1 [hsum]
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [monomial_zero', ← C_mul_X_pow_eq_monomial, pow_one]
      ring
    · simp [hne12]
    · simp [hne01, hne02]
  · intro d _ hdn
    simp [MvPolynomial.notMem_support_iff.mp hdn]

private lemma collinear_zero_set_of_deg_le_one (F : MvPolynomial (Fin 2) ℝ)
    (hirr : Irreducible F) (hd : F.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun t => p t) F = 0} := by
  let c := F.coeff 0
  let a := F.coeff (Finsupp.single 0 1)
  let b := F.coeff (Finsupp.single 1 1)
  have hF : F = C c + C a * X 0 + C b * X 1 := mvpoly_deg_le_one_eq F hd
  by_cases hab : a = 0 ∧ b = 0
  · have hFc : F = C c := by rw [hF, hab.1, hab.2]; simp
    have hc0 : c ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hFc
      exact hirr.ne_zero hFc
    have hempty : {p : ℝ² | eval (fun t => p t) F = 0} = ∅ := by
      ext p
      simp [hFc, hc0]
    rw [hempty]
    exact collinear_empty ℝ ℝ²
  · have hev : ∀ p : ℝ², eval (fun t => p t) F = c + a * p 0 + b * p 1 := by
      intro p
      rw [hF]
      simp [eval_add, eval_mul, eval_C, eval_X]
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases ha : a ≠ 0
    · refine ⟨WithLp.toLp 2 ![-c / a, 0], WithLp.toLp 2 ![-b, a], ?_⟩
      intro p hp
      have hp0 : c + a * p 0 + b * p 1 = 0 := by simpa [hev] using hp
      refine ⟨p 1 / a, ?_⟩
      apply coords_eq
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p 0 = (p 1 / a) * (-b) + (-c / a)
        field_simp [ha]
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p 1 = (p 1 / a) * a + 0
        field_simp [ha]
        ring
    · have ha0 : a = 0 := not_not.mp ha
      have hb : b ≠ 0 := fun hb0 => hab ⟨ha0, hb0⟩
      refine ⟨WithLp.toLp 2 ![0, -c / b], WithLp.toLp 2 ![b, -a], ?_⟩
      intro p hp
      have hp0 : c + a * p 0 + b * p 1 = 0 := by simpa [hev] using hp
      refine ⟨p 0 / b, ?_⟩
      apply coords_eq
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p 0 = (p 0 / b) * b + 0
        field_simp [hb]
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p 1 = (p 0 / b) * (-a) + (-c / b)
        field_simp [hb]
        linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro S hnc G hGirr ⟨i0, hi0⟩ B hB
  let T : Finset ℝ² := S.filter (fun p => eval (fun t => p t) (G i0) = 0)
  have hT_col : Collinear ℝ (T : Set ℝ²) := by
    apply (collinear_zero_set_of_deg_le_one (G i0) (hGirr i0) hi0).subset
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have hT_card : T.card ≤ 4 := by
    by_contra! hgt
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ T.card by omega)
    apply hnc (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset ..)))
      U.finite_toSet (by simpa using hUcard)
    exact hT_col.subset (Finset.coe_subset.mpr hUsub)
  let j0 : Fin 3 := if i0 = 0 then 1 else 0
  have hij : i0 ≠ j0 := by
    fin_cases i0 <;> decide
  choose x hx_line hx_prop using fun L (hL : L ∈ B) => hB L hL
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² :=
    fun L => if hL : L ∈ B then (x L hL i0, x L hL j0) else (0, 0)
  have hle : B.card ≤ (T ×ˢ S).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro L hL
      have hLB : L ∈ B := Finset.mem_coe.mp hL
      change f L ∈ T ×ˢ S
      dsimp only [f]
      rw [dif_pos hLB]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hx_prop L hLB i0).1, (hx_prop L hLB i0).2.2⟩,
        (hx_prop L hLB j0).1⟩
    · intro L1 hL1 L2 hL2 heq
      have hL1B : L1 ∈ B := Finset.mem_coe.mp hL1
      have hL2B : L2 ∈ B := Finset.mem_coe.mp hL2
      have hf1 : f L1 = (x L1 hL1B i0, x L1 hL1B j0) := dif_pos hL1B
      have hf2 : f L2 = (x L2 hL2B i0, x L2 hL2B j0) := dif_pos hL2B
      rw [hf1, hf2] at heq
      have heq0 : x L1 hL1B i0 = x L2 hL2B i0 := (Prod.mk.inj heq).1
      have heq1 : x L1 hL1B j0 = x L2 hL2B j0 := (Prod.mk.inj heq).2
      have hne1 : x L1 hL1B i0 ≠ x L1 hL1B j0 := (x L1 hL1B).injective.ne hij
      have hne2 : x L2 hL2B i0 ≠ x L2 hL2B j0 := (x L2 hL2B).injective.ne hij
      have hL1_eq : line[ℝ, x L1 hL1B i0, x L1 hL1B j0] = L1 := by
        conv_rhs => rw [← hx_line L1 hL1B]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne
          ((hx_line L1 hL1B).symm ▸ (hx_prop L1 hL1B i0).2.1)
          ((hx_line L1 hL1B).symm ▸ (hx_prop L1 hL1B j0).2.1) hne1
      have hL2_eq : line[ℝ, x L2 hL2B i0, x L2 hL2B j0] = L2 := by
        conv_rhs => rw [← hx_line L2 hL2B]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne
          ((hx_line L2 hL2B).symm ▸ (hx_prop L2 hL2B i0).2.1)
          ((hx_line L2 hL2B).symm ▸ (hx_prop L2 hL2B j0).2.1) hne2
      calc
        L1 = line[ℝ, x L1 hL1B i0, x L1 hL1B j0] := hL1_eq.symm
        _ = line[ℝ, x L2 hL2B i0, x L2 hL2B j0] := by rw [heq0, heq1]
        _ = L2 := hL2_eq
  calc
    B.card ≤ (T ×ˢ S).card := hle
    _ = T.card * S.card := Finset.card_product T S
    _ ≤ 4 * S.card := Nat.mul_le_mul_right S.card hT_card
