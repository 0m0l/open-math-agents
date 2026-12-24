import OMAStatements.S_mo_431861
import Mathlib

open OMA.S_mo_431861

private lemma fermat_pderiv_eq (K : Type) [Field K] (n d : ℕ) (hd : 2 ≤ d) (hdk : (d : K) ≠ 0) :
    Ideal.span (Set.range fun i : Fin (n + 2) => MvPolynomial.pderiv i (fermatPoly K n d)) =
      Ideal.span (Set.range fun i : Fin (n + 2) =>
        (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K) ^ (d - 1)) := by
  have hpd : ∀ i : Fin (n + 2), MvPolynomial.pderiv i (fermatPoly K n d) =
      MvPolynomial.C (d : K) * (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K) ^ (d - 1) := by
    intro i
    simp only [fermatPoly, map_sum]
    rw [Finset.sum_eq_single i]
    · simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
      rw [← MvPolynomial.C_eq_coe_nat]
    · intro j _ hji
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hji, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only; rw [hpd i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hmem : MvPolynomial.pderiv i (fermatPoly K n d) ∈
        Ideal.span (Set.range fun j : Fin (n + 2) => MvPolynomial.pderiv j (fermatPoly K n d)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [hpd i] at hmem
    have := Ideal.mul_mem_left _ (MvPolynomial.C (d : K)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdk, map_one, one_mul] at this

private lemma fermat_faithful_general_type (K : Type) [Field K] (n d : ℕ)
    (hn : 1 ≤ n) (hd : n + 3 ≤ d) (ζ : Fin (n + 2) → Kˣ) (σ : Equiv.Perm (Fin (n + 2)))
    (hζ : ∀ i, ζ i ^ d = 1)
    (hact : ∀ f : jacBasis n d (d - (n + 2)) → K, actLin ζ σ f = f) :
    σ = 1 ∧ ∀ i j : Fin (n + 2), ζ i = ζ j := by
  set deg := d - (n + 2)
  have hdeg_pos : 1 ≤ deg := by omega
  have hdeg_le : deg ≤ d - 2 := by omega
  let basisPt (i : Fin (n + 2)) : jacBasis n d deg :=
    ⟨fun t => if t = i then deg else 0,
      ⟨fun t => by dsimp only; split_ifs <;> omega, by simp⟩⟩
  let pairPt (i j : Fin (n + 2)) (hij : i ≠ j) : jacBasis n d deg :=
    ⟨fun t => if t = i then deg - 1 else if t = j then 1 else 0,
      ⟨fun t => by dsimp only; split_ifs <;> omega, by
        have hsplit : (∑ t : Fin (n + 2), if t = i then deg - 1 else if t = j then 1 else 0) =
            (deg - 1) + (∑ t ∈ Finset.univ.erase i, if t = j then 1 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          simp [Finset.ne_of_mem_erase ht]
        rw [hsplit]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j]
        · simp; omega
        · intro t _ htj; simp [htj]
        · intro h; exact absurd hjmem h⟩⟩
  classical
  have hσ_eq : σ = 1 := by
    ext i
    let f : jacBasis n d deg → K := fun b => if b = basisPt i then 1 else 0
    have hf := congrFun (hact f) (actBasis ζ σ (basisPt i))
    have hback : actBasis ζ σ.symm (actBasis ζ σ (basisPt i)) = basisPt i := by
      apply Subtype.ext; funext t; simp [actBasis]
    have hne_zero : actLin ζ σ f (actBasis ζ σ (basisPt i)) ≠ 0 := by
      simp only [actLin, hback, f, ↓reduceIte, mul_one]
      have hsgn : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [zsmul_eq_mul]; exact mul_ne_zero hsgn (fermatChar ζ _).ne_zero
    rw [hf] at hne_zero
    have heq : actBasis ζ σ (basisPt i) = basisPt i := by
      by_contra hne
      simp [f, hne] at hne_zero
    have hval : deg = (if σ i = i then deg else 0) := by
      have h := congrFun (congrArg Subtype.val heq) (σ i)
      simpa [actBasis, basisPt] using h
    by_contra hσi
    have hne : σ i ≠ i := fun heq => hσi (by simp [heq])
    rw [if_neg hne] at hval; omega
  refine ⟨hσ_eq, ?_⟩
  subst hσ_eq
  have hchar1 : ∀ b : jacBasis n d deg, fermatChar ζ b.1 = 1 := by
    intro b
    have hf := congrFun (hact (fun _ => 1)) b
    have hb : actBasis ζ (1 : Equiv.Perm (Fin (n + 2))).symm b = b := by
      apply Subtype.ext; funext t; rfl
    simp only [actLin, Equiv.Perm.sign_one, Units.val_one, one_smul, hb, mul_one] at hf
    exact Units.ext hf
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (fermatChar ζ (basisPt i).1 : K) = 1 := congrArg Units.val (hchar1 (basisPt i))
    have h2 : (fermatChar ζ (pairPt i j hij).1 : K) = 1 :=
      congrArg Units.val (hchar1 (pairPt i j hij))
    have hratio : (fermatChar ζ (basisPt i).1 : K) * (ζ j : K) =
        (fermatChar ζ (pairPt i j hij).1 : K) * (ζ i : K) := by
      have hcomm : ∀ (a : Fin (n + 2) → ℕ), (fermatChar ζ a : K) = ∏ t, (ζ t : K) ^ (a t + 1) := by
        intro a; simp [fermatChar]
      rw [hcomm, hcomm]
      have hrest : ∀ t : Fin (n + 2), t ≠ i → t ≠ j →
          (ζ t : K) ^ ((basisPt i).1 t + 1) = (ζ t : K) ^ ((pairPt i j hij).1 t + 1) := by
        intro t hti htj; simp [basisPt, pairPt, hti, htj]
      have split_ij : ∀ g : Fin (n + 2) → K,
          ∏ t : Fin (n + 2), g t = g i * g j * ∏ t ∈ (Finset.univ.erase i).erase j, g t := by
        intro g
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hjmem, mul_assoc]
      rw [split_ij, split_ij]
      have hprod_eq : ∏ t ∈ (Finset.univ.erase i).erase j, (ζ t : K) ^ ((basisPt i).1 t + 1) =
          ∏ t ∈ (Finset.univ.erase i).erase j, (ζ t : K) ^ ((pairPt i j hij).1 t + 1) :=
        Finset.prod_congr rfl fun t ht =>
          hrest t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht)
      rw [hprod_eq]
      have hi1 : (basisPt i).1 i + 1 = deg + 1 := by simp [basisPt]
      have hj1 : (basisPt i).1 j + 1 = 1 := by simp [basisPt, Ne.symm hij]
      have hi2 : (pairPt i j hij).1 i + 1 = deg := by simp [pairPt]; omega
      have hj2 : (pairPt i j hij).1 j + 1 = 2 := by simp [pairPt, Ne.symm hij]
      rw [hi1, hj1, hi2, hj2, pow_succ, pow_one, pow_two]
      ring
    rw [h1, h2, one_mul, one_mul] at hratio
    exact Units.ext hratio.symm

theorem OMA.solution : type_of% @OMA.S_mo_431861.main := by
  refine ⟨?_, ?_, fermat_pderiv_eq, ?_, fermat_faithful_general_type, ?_, ?_⟩
  · intro X _ H _ act hinv f hf
    exact hinv f (ContinuousMap.id X) hf
  · intro m u
    let γ : ContinuousMap unitInterval (Matrix (Fin m) (Fin m) ℂ) :=
      { toFun := fun t => Matrix.diagonal fun i => Complex.exp ((t.1 : ℂ) * Complex.log (u i : ℂ))
        continuous_toFun := by
          apply continuous_matrix
          intro i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
          · simpa [Matrix.diagonal_apply_ne _ hij] using continuous_const }
    refine ⟨γ, ?_, ?_, ?_⟩
    · ext i j; by_cases hij : i = j
      · subst hij; simp [γ, Matrix.diagonal_apply_eq]
      · simp [γ, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · ext i j; by_cases hij : i = j
      · subst hij; simp [γ, diagGL, Complex.exp_log (u i).ne_zero]
      · simp [γ, diagGL, hij]
    · intro t
      change (Matrix.diagonal fun i => Complex.exp ((t.1 : ℂ) * Complex.log (u i : ℂ))).det ≠ 0
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
  · intro K _ n d p c hcd a hle
    simp only [fermatChar, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin (n + 2), (a.1 i + 1) = (p + 1) * d := by
      rw [Finset.sum_add_distrib, a.2.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    rw [hsum, mul_comm, pow_mul, hcd, one_pow]
  · let ω0 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω3 : ω0 ^ 3 = 1 := by
      change (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 3 = 1
      rw [← Complex.exp_nat_mul]
      have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
    have hω_ne1 : ω0 ≠ 1 := by
      intro h1
      have him : ω0.im = 0 := by rw [h1]; simp
      have hre : ω0.im = Real.sin (2 * Real.pi / 3) := by
        have heq : ω0 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
          change Complex.exp (2 * Real.pi * Complex.I / 3) = _
          congr 1; push_cast; ring
        rw [heq, Complex.exp_ofReal_mul_I_im]
      rw [hre] at him
      have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    let ω : ℂˣ := Units.mk0 ω0 (Complex.exp_ne_zero _)
    have hωu3 : ω ^ 3 = 1 := Units.ext (by change ω0 ^ 3 = 1; exact hω3)
    have hωu_ne : ω ≠ 1 := fun h => hω_ne1 (congrArg Units.val h)
    refine ⟨ω, hωu3, hωu_ne, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · simp
      · exact hωu3
      · change (ω ^ 2) ^ 3 = 1; rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hωu3, one_pow]
    · exact hωu_ne.symm
    · intro a
      have h0 : ∀ i : Fin 3, a.1 i = 0 := fun i =>
        Finset.sum_eq_zero_iff.mp a.2.2 i (Finset.mem_univ i)
      rw [show fermatChar (![1, ω, ω ^ 2] : Fin 3 → ℂˣ) a.1 = 1 * ω * ω ^ 2 by
        simp [fermatChar, h0, Fin.prod_univ_three]]
      rw [one_mul, ← pow_succ', hωu3]
    · intro a
      have h1 : ∀ i : Fin 3, a.1 i = 1 := by
        obtain ⟨av, hle, hsum⟩ := a
        have h0' : av 0 ≤ 1 := hle 0
        have h1' : av 1 ≤ 1 := hle 1
        have h2' : av 2 ≤ 1 := hle 2
        have hs : av 0 + av 1 + av 2 = 3 := by simpa [Fin.sum_univ_three, add_assoc] using hsum
        intro i; fin_cases i
        · show av 0 = 1; omega
        · show av 1 = 1; omega
        · show av 2 = 1; omega
      rw [show fermatChar (![1, ω, ω ^ 2] : Fin 3 → ℂˣ) a.1 = 1 ^ 2 * ω ^ 2 * (ω ^ 2) ^ 2 by
        simp [fermatChar, h1, Fin.prod_univ_three]]
      rw [one_pow, one_mul, ← pow_mul, ← pow_add, show 2 + 2 * 2 = 3 * 2 by norm_num, pow_mul, hωu3, one_pow]
  · constructor
    · let ζ : Fin 4 → ℂˣ := ![1, -1, 1, -1]
      refine ⟨ζ, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [ζ] <;> norm_num
      · intro h; have := congrArg Units.val h; simp [ζ] at this; norm_num at this
      · intro a
        have h0 : ∀ i : Fin 4, a.1 i = 0 := fun i =>
          Finset.sum_eq_zero_iff.mp a.2.2 i (Finset.mem_univ i)
        simp only [fermatChar, h0, zero_add, pow_one]
        rw [Fin.prod_univ_four]; apply Units.ext; simp [ζ]
    · intro ζ hζ hchar i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
          fin_cases i <;> fin_cases j <;> first | contradiction | decide
        obtain ⟨k, hki, hkj⟩ := hex
        let a : jacBasis 2 4 4 :=
          ⟨fun t => if t = k then 2 else if t = i then 2 else 0,
            ⟨fun t => by dsimp only; split_ifs <;> omega, by
              --
              have h1 : ∑ t : Fin 4, (if t = k then 2 else if t = i then 2 else 0) =
                  (if k = k then 2 else if k = i then 2 else 0) +
                  (if i = k then 2 else if i = i then 2 else 0) +
                  ∑ t ∈ (Finset.univ.erase k).erase i, (if t = k then 2 else if t = i then 2 else 0) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
                rw [← Finset.add_sum_erase _ _ himem]; simp only [add_assoc]
              rw [h1]
              have hz : ∑ t ∈ (Finset.univ.erase k).erase i,
                  (if t = k then 2 else if t = i then 2 else 0) = 0 :=
                Finset.sum_eq_zero fun t ht => by
                  simp [Finset.ne_of_mem_erase ht, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)]
              simp [Ne.symm hki, hz]⟩⟩
        let b : jacBasis 2 4 4 :=
          ⟨fun t => if t = k then 2 else if t = i then 1 else if t = j then 1 else 0,
            ⟨fun t => by dsimp only; split_ifs <;> omega, by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
              rw [← Finset.add_sum_erase _ _ himem]
              have hjmem : j ∈ (Finset.univ.erase k).erase i :=
                Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩⟩
              rw [← Finset.add_sum_erase _ _ hjmem]
              have hz : ∑ t ∈ ((Finset.univ.erase k).erase i).erase j,
                  (if t = k then 2 else if t = i then 1 else if t = j then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun t ht => by
                  have htj := Finset.ne_of_mem_erase ht
                  have hti := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
                  have htk := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
                  simp [htk, hti, htj]
              simp [Ne.symm hki, Ne.symm hkj, Ne.symm hij, hz]⟩⟩
        have ha : (fermatChar ζ a.1 : ℂ) = 1 := congrArg Units.val (hchar a)
        have hb : (fermatChar ζ b.1 : ℂ) = 1 := congrArg Units.val (hchar b)
        have hratio : (fermatChar ζ a.1 : ℂ) * (ζ j : ℂ) = (fermatChar ζ b.1 : ℂ) * (ζ i : ℂ) := by
          have hc : ∀ (x : Fin 4 → ℕ), (fermatChar ζ x : ℂ) = ∏ t : Fin 4, (ζ t : ℂ) ^ (x t + 1) := fun x => by simp [fermatChar]
          rw [hc, hc]
          have sp : ∀ g : Fin 4 → ℂ, ∏ t : Fin 4, g t =
              g k * g i * g j * ∏ t ∈ ((Finset.univ.erase k).erase i).erase j, g t := by
            intro g
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
            rw [← Finset.mul_prod_erase _ _ himem]
            have hjmem : j ∈ (Finset.univ.erase k).erase i :=
              Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩⟩
            rw [← Finset.mul_prod_erase _ _ hjmem]; ring
          rw [sp, sp]
          have hpeq : ∏ t ∈ ((Finset.univ.erase k).erase i).erase j, (ζ t : ℂ) ^ (a.1 t + 1) =
              ∏ t ∈ ((Finset.univ.erase k).erase i).erase j, (ζ t : ℂ) ^ (b.1 t + 1) :=
            Finset.prod_congr rfl fun t ht => by
              have htj := Finset.ne_of_mem_erase ht
              have hti := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
              have htk := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
              simp [a, b, htk, hti, htj]
          rw [hpeq]
          simp [a, b, Ne.symm hki, Ne.symm hkj, Ne.symm hij]; ring
        rw [ha, hb, one_mul, one_mul] at hratio
        exact Units.ext hratio.symm
