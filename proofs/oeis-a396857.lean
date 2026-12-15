import OMAStatements.S_oeis_a396857
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Polynomial.HasseDeriv

/- adapted from `BakerFeldman.baker_feldman_core` in proofs/Erdos240.erdos_240.variants.tijdeman_finite.lean. -/

namespace A396857.BakerFeldman

open Filter Asymptotics Polynomial

private lemma hasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : Polynomial R) (n : ℕ) :
    hasseDeriv n (P.map f) = (hasseDeriv n P).map f := by
  ext i
  simp [Polynomial.hasseDeriv_coeff]

lemma siegel_lemma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → ι → ℤ) (H : ℕ) (hH : ∀ j i, (A j i).natAbs ≤ H)
    (hcard : 0 < Fintype.card ι) (h2 : 2 * Fintype.card κ ≤ Fintype.card ι) :
    ∃ x : ι → ℤ, (∃ i, x i ≠ 0) ∧
      (∀ i, (x i).natAbs ≤ 2 * Fintype.card ι * H + 1) ∧
      (∀ j, ∑ i, A j i * x i = 0) := by
  classical
  set X := Fintype.card ι
  set Y := Fintype.card κ
  set M := 2 * X * H + 1
  have hMpos : 1 ≤ M := by omega
  set R := X * H * M
  let f : (ι → Fin (M + 1)) → (κ → Fin (2 * R + 1)) := fun v j =>
    let s : ℤ := ∑ i : ι, A j i * (v i : ℤ)
    ⟨(s + R).toNat, by
      have habs : |s| ≤ (R : ℤ) := by
        calc |s| = |∑ i : ι, A j i * (v i : ℤ)| := rfl
          _ ≤ ∑ i : ι, |A j i * (v i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, ((H : ℤ) * (M : ℤ)) := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              have h1 : |A j i| ≤ (H : ℤ) := by
                rw [← Int.natCast_natAbs]
                exact_mod_cast hH j i
              have h2v : |(v i : ℤ)| ≤ (M : ℤ) := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast Nat.lt_succ_iff.mp (v i).isLt
              exact mul_le_mul h1 h2v (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (R : ℤ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, X, R]
              push_cast
              ring
      have hlo : -(R : ℤ) ≤ s := (abs_le.mp habs).1
      have hhi : s ≤ (R : ℤ) := (abs_le.mp habs).2
      omega⟩
  have hlt : Fintype.card (κ → Fin (2 * R + 1)) < Fintype.card (ι → Fin (M + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hstep : 2 * R + 1 < (M + 1) ^ 2 := by
      have h2R : 2 * R = 2 * X * H * M := by dsimp only [R]; ring
      have hM : 2 * X * H + 1 = M := rfl
      nlinarith
    by_cases hY : Y = 0
    · change (2 * R + 1) ^ Y < (M + 1) ^ X
      rw [hY, pow_zero]
      exact one_lt_pow₀ (by omega : 1 < M + 1) (by omega)
    · calc (2 * R + 1) ^ Y
          < ((M + 1) ^ 2) ^ Y := Nat.pow_lt_pow_left hstep hY
        _ = (M + 1) ^ (2 * Y) := by rw [← pow_mul]
        _ ≤ (M + 1) ^ X := Nat.pow_le_pow_right (by omega) h2
  obtain ⟨v₁, v₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun i => (v₁ i : ℤ) - (v₂ i : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext i
    have hi := hall i
    ext
    omega
  · intro i
    have h1 := (v₁ i).isLt
    have h2i := (v₂ i).isLt
    have habs : |((v₁ i : ℤ) - (v₂ i : ℤ))| ≤ (M : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact habs)
  · intro j
    have hjeq := congr_fun hfeq j
    have hval := congr_arg Fin.val hjeq
    dsimp only [f] at hval
    have hbound : ∀ v : ι → Fin (M + 1), -(R : ℤ) ≤ ∑ i : ι, A j i * (v i : ℤ) := by
      intro v
      have habs : |∑ i : ι, A j i * (v i : ℤ)| ≤ (R : ℤ) := by
        calc |∑ i : ι, A j i * (v i : ℤ)|
            ≤ ∑ i : ι, |A j i * (v i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, ((H : ℤ) * (M : ℤ)) := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              have h1 : |A j i| ≤ (H : ℤ) := by
                rw [← Int.natCast_natAbs]; exact_mod_cast hH j i
              have h2v : |(v i : ℤ)| ≤ (M : ℤ) := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast Nat.lt_succ_iff.mp (v i).isLt
              exact mul_le_mul h1 h2v (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (R : ℤ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, X, R]
              push_cast; ring
      exact (abs_le.mp habs).1
    have h1 := hbound v₁
    have h2v := hbound v₂
    have heqsum : ∑ i : ι, A j i * (v₁ i : ℤ) = ∑ i : ι, A j i * (v₂ i : ℤ) := by omega
    calc ∑ i : ι, A j i * ((v₁ i : ℤ) - (v₂ i : ℤ))
        = (∑ i : ι, A j i * (v₁ i : ℤ)) - (∑ i : ι, A j i * (v₂ i : ℤ)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := sub_eq_zero.mpr heqsum

noncomputable def deltaPoly (a : ℕ) : Polynomial ℚ :=
  ((a.factorial : ℚ)⁻¹) • ∏ r ∈ Finset.range a, (X + C ((r + 1 : ℕ) : ℚ))

noncomputable def binomPoly (j : ℕ) : Polynomial ℚ :=
  ((j.factorial : ℚ)⁻¹) • ∏ r ∈ Finset.range j, (X - C (r : ℚ))

noncomputable def feldmanPoly (k l₀ : ℕ) : Polynomial ℚ :=
  (deltaPoly k) ^ (l₀ / k) * deltaPoly (l₀ % k)

lemma binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

lemma natDegree_deltaPoly (a : ℕ) : (deltaPoly a).natDegree = a := by
  unfold deltaPoly
  have hfac : ((a.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a)
  rw [Polynomial.smul_eq_C_mul, natDegree_C_mul hfac]
  rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma deltaPoly_ne_zero (a : ℕ) : deltaPoly a ≠ 0 := by
  unfold deltaPoly
  have hfac : ((a.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a)
  have hmon : (∏ r ∈ Finset.range a, (X + C ((r + 1 : ℕ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun r _ => monic_X_add_C _
  exact smul_ne_zero hfac hmon.ne_zero

lemma natDegree_feldmanPoly {k : ℕ} (_hk : 0 < k) (l₀ : ℕ) :
    (feldmanPoly k l₀).natDegree = l₀ := by
  unfold feldmanPoly
  rw [natDegree_mul (pow_ne_zero _ (deltaPoly_ne_zero k)) (deltaPoly_ne_zero _),
    natDegree_pow, natDegree_deltaPoly, natDegree_deltaPoly]
  rw [mul_comm]
  exact Nat.div_add_mod l₀ k

lemma feldmanPoly_ne_zero (k l₀ : ℕ) : feldmanPoly k l₀ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (deltaPoly_ne_zero k)) (deltaPoly_ne_zero _)

lemma sum_feldmanPoly_ne_zero {k L₀ : ℕ} (hk : 0 < k) (c : Fin (L₀ + 1) → ℚ)
    (hne : ∃ i, c i ≠ 0) :
    ∑ i : Fin (L₀ + 1), C (c i) * feldmanPoly k i.val ≠ 0 := by
  classical
  set S := Finset.univ.filter (fun i : Fin (L₀ + 1) => c i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set imax := S.max' hSne
  have himax_mem : imax ∈ S := Finset.max'_mem S hSne
  have himax_ne : c imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
  have hterm_deg : (C (c imax) * feldmanPoly k imax.val).natDegree = imax.val := by
    rw [natDegree_C_mul himax_ne, natDegree_feldmanPoly hk]
  have hterm_ne : C (c imax) * feldmanPoly k imax.val ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr himax_ne) (feldmanPoly_ne_zero k _)
  have hsum_eq : ∑ i : Fin (L₀ + 1), C (c i) * feldmanPoly k i.val =
      C (c imax) * feldmanPoly k imax.val +
      ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.add_sum_erase _ _ himax_mem]
    · intro i _ hi
      have h0 : c i = 0 := by
        by_contra hc
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
      simp [h0]
  rw [hsum_eq]
  have hrest_deg : (∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val).natDegree < imax.val ∨
      ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val = 0 := by
    by_cases h0 : ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val = 0
    · exact Or.inr h0
    · left
      have hlt : ∀ i ∈ S.erase imax, (C (c i) * feldmanPoly k i.val).natDegree < imax.val := by
        intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hine : i ≠ imax := Finset.ne_of_mem_erase hi
        have hle : i ≤ imax := Finset.le_max' S i hiS
        have hlt_i : i < imax := lt_of_le_of_ne hle hine
        have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
        rw [natDegree_C_mul hci, natDegree_feldmanPoly hk]
        exact hlt_i
      have hle_max := natDegree_sum_le (S.erase imax) (fun i => C (c i) * feldmanPoly k i.val)
      have hfold : (S.erase imax).fold max 0 (fun i => (C (c i) * feldmanPoly k i.val).natDegree) <
          imax.val := by
        rw [Finset.fold_max_lt]
        refine ⟨?_, hlt⟩
        have hne_er : (S.erase imax).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem, Finset.sum_empty] at h0
          exact h0 rfl
        obtain ⟨j, hj⟩ := hne_er
        exact lt_of_le_of_lt (Nat.zero_le _) (hlt j hj)
      exact lt_of_le_of_lt hle_max hfold
  rcases hrest_deg with hlt | h0
  · intro heq
    have hneg : C (c imax) * feldmanPoly k imax.val =
        -(∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val) := eq_neg_of_add_eq_zero_left heq
    have hdeg := congr_arg Polynomial.natDegree hneg
    rw [natDegree_neg, hterm_deg] at hdeg
    omega
  · rw [h0, add_zero]
    exact hterm_ne

lemma eval_binomPoly_nat (j n : ℕ) : (binomPoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  unfold binomPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hprod : ∏ r ∈ Finset.range j, ((n : ℚ) - (r : ℚ)) = (n.descFactorial j : ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hjn : j ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hjn, mul_comm]
      · have hzero : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  rw [hprod, inv_mul_eq_div, Nat.choose_eq_descFactorial_div_factorial]
  rw [Nat.cast_div (Nat.factorial_dvd_descFactorial n j) (by exact_mod_cast Nat.factorial_ne_zero j)]

lemma eval_deltaPoly_nat (a n : ℕ) : (deltaPoly a).eval (n : ℚ) = ((n + a).choose a : ℚ) := by
  unfold deltaPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  have hprod : ∏ r ∈ Finset.range a, ((n : ℚ) + ((r + 1 : ℕ) : ℚ)) =
      ((n + a).descFactorial a : ℚ) := by
    have hnat : ∏ r ∈ Finset.range a, (n + (r + 1)) = (n + a).descFactorial a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Finset.prod_range_succ, ih, ← add_assoc, Nat.succ_descFactorial_succ, mul_comm]
    have hcast : ∏ r ∈ Finset.range a, ((n : ℚ) + ((r + 1 : ℕ) : ℚ)) =
        ((∏ r ∈ Finset.range a, (n + (r + 1)) : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast, hnat]
  rw [hprod, inv_mul_eq_div, Nat.choose_eq_descFactorial_div_factorial]
  rw [Nat.cast_div (Nat.factorial_dvd_descFactorial (n + a) a)
    (by exact_mod_cast Nat.factorial_ne_zero a)]

lemma taylor_deltaPoly_eq (a s : ℕ) :
    Polynomial.taylor (s : ℚ) (deltaPoly a) =
      ∑ j ∈ Finset.range (a + 1), C (((s + a).choose (a - j) : ℕ) : ℚ) * binomPoly j := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℚ))) ?_ ?_
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq, Polynomial.taylor_apply, eval_comp, eval_add, eval_X, eval_C,
      eval_finsetSum, eval_mul]
    rw [show (n : ℚ) + (s : ℚ) = ((n + s : ℕ) : ℚ) by push_cast; ring]
    rw [eval_deltaPoly_nat]
    have hch : ((n + s + a).choose a : ℚ) =
        ∑ j ∈ Finset.range (a + 1), (((s + a).choose (a - j) : ℕ) : ℚ) * (n.choose j : ℚ) := by
      have h1 : n + s + a = (s + a) + n := by omega
      rw [h1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      push_cast
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : a - (a - j) = j := by omega
      simp [hsub]
    rw [hch]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_binomPoly_nat]
  · exact Set.infinite_range_of_injective Nat.cast_injective

lemma dvd_lcmUpto {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) : r ∣ Nat.lcmUpto k := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hr1, hrk⟩)

lemma lcmUpto_pow_mul_coeff_binomPoly_int {k j m : ℕ} (hjk : j ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (binomPoly j).coeff m := by
  set d := Nat.lcmUpto k
  have hcomp_coeff : ((binomPoly j).comp (C (d : ℚ) * X)).coeff m =
      (d : ℚ) ^ m * (binomPoly j).coeff m := by
    rw [Polynomial.comp_C_mul_X_coeff]
    ring
  rw [← hcomp_coeff]
  suffices hmem : ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) =
      (binomPoly j).comp (C (d : ℚ) * X) by
    obtain ⟨P, hP⟩ := hmem
    refine ⟨P.coeff m, ?_⟩
    rw [← hP, Polynomial.coeff_map, Int.coe_castRingHom]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · refine ⟨1, ?_⟩
    simp [binomPoly_zero]
  · have hfac : (j.factorial : ℚ) = (j : ℚ) * ∏ r ∈ Finset.Ico 1 j, (r : ℚ) := by
      have hnat : j.factorial = j * ∏ r ∈ Finset.Ico 1 j, r := by
        cases j with
        | zero => omega
        | succ j' =>
          rw [Nat.factorial_succ]
          congr 1
          clear hcomp_coeff hjpos hjk
          induction j' with
          | zero => simp
          | succ t ih =>
            rw [Nat.factorial_succ, ih]
            have hIco : Finset.Ico 1 (t + 2) = insert (t + 1) (Finset.Ico 1 (t + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.prod_insert (by simp)]
      rw [← Nat.cast_prod, ← Nat.cast_mul]
      exact_mod_cast hnat
    have hprod_split : ∏ r ∈ Finset.range j, (X - C (r : ℚ)) =
        X * ∏ r ∈ Finset.Ico 1 j, (X - C (r : ℚ)) := by
      have hrg : Finset.range j = insert 0 (Finset.Ico 1 j) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.prod_insert (by simp), Nat.cast_zero, C_0, sub_zero]
    have hbinom_eq : binomPoly j =
        (C ((j : ℚ)⁻¹) * X) * ∏ r ∈ Finset.Ico 1 j, (C ((r : ℚ)⁻¹) * X - 1) := by
      unfold binomPoly
      rw [hprod_split, hfac, mul_inv, Polynomial.smul_eq_C_mul, C_mul, ← Finset.prod_inv_distrib]
      have h1 : C (∏ r ∈ Finset.Ico 1 j, (r : ℚ)⁻¹) * (∏ r ∈ Finset.Ico 1 j, (X - C (r : ℚ))) =
          ∏ r ∈ Finset.Ico 1 j, (C ((r : ℚ)⁻¹) * X - 1) := by
        rw [map_prod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro r hr
        have hr0 : (r : ℚ) ≠ 0 := by
          have := (Finset.mem_Ico.mp hr).1
          exact_mod_cast (by omega : r ≠ 0)
        rw [mul_sub, ← C_mul, inv_mul_cancel₀ hr0, C_1]
      calc (C (j : ℚ)⁻¹ * C (∏ r ∈ Finset.Ico 1 j, (r : ℚ)⁻¹)) *
            (X * ∏ r ∈ Finset.Ico 1 j, (X - C (r : ℚ)))
          = (C (j : ℚ)⁻¹ * X) *
            (C (∏ r ∈ Finset.Ico 1 j, (r : ℚ)⁻¹) * ∏ r ∈ Finset.Ico 1 j, (X - C (r : ℚ))) := by ring
        _ = (C (j : ℚ)⁻¹ * X) * ∏ r ∈ Finset.Ico 1 j, (C ((r : ℚ)⁻¹) * X - 1) := by rw [h1]
    have hdvd_j : j ∣ d := dvd_lcmUpto hjpos hjk
    refine ⟨(C ((d / j : ℕ) : ℤ) * X) * ∏ r ∈ Finset.Ico 1 j, (C ((d / r : ℕ) : ℤ) * X - 1), ?_⟩
    rw [hbinom_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.prod_comp]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Int.coe_castRingHom, Int.cast_natCast]
    congr 1
    · rw [← mul_assoc, ← C_mul]
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hq : ((d / j : ℕ) : ℚ) = (j : ℚ)⁻¹ * (d : ℚ) := by
        rw [Nat.cast_div hdvd_j hj0, div_eq_inv_mul]
      rw [hq]
    · apply Finset.prod_congr rfl
      intro r hr
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.one_comp, ← mul_assoc, ← C_mul]
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrk : r ≤ k := le_trans (le_of_lt (Finset.mem_Ico.mp hr).2) hjk
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hq : ((d / r : ℕ) : ℚ) = (r : ℚ)⁻¹ * (d : ℚ) := by
        rw [Nat.cast_div (dvd_lcmUpto hr1 hrk) hr0, div_eq_inv_mul]
      rw [hq]

lemma lcmUpto_pow_mul_hasseDeriv_deltaPoly_int {k a m s : ℕ} (hak : a ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (deltaPoly a)).eval (s : ℚ) := by
  rw [← Polynomial.taylor_coeff, taylor_deltaPoly_eq, Polynomial.finsetSum_coeff, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (a + 1), ∃ z : ℤ,
      (z : ℚ) = (Nat.lcmUpto k : ℚ) ^ m * (C (((s + a).choose (a - j) : ℕ) : ℚ) * binomPoly j).coeff m := by
    intro j hj
    have hjk : j ≤ k := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hak
    obtain ⟨z, hz⟩ := lcmUpto_pow_mul_coeff_binomPoly_int (m := m) hjk
    refine ⟨(((s + a).choose (a - j) : ℕ) : ℤ) * z, ?_⟩
    rw [Polynomial.coeff_C_mul, Int.cast_mul, Int.cast_natCast, hz]
    ring
  choose f hf using hterm
  refine ⟨∑ j ∈ (Finset.range (a + 1)).attach, f j.1 j.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (a + 1))]
  apply Finset.sum_congr rfl
  intro j _
  exact hf j.1 j.2

lemma lcmUpto_pow_mul_hasseDeriv_mul_int {k s : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m P).eval (s : ℚ))
    (hQ : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m Q).eval (s : ℚ))
    (m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (P * Q)).eval (s : ℚ) := by
  rw [Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum, Finset.mul_sum]
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ∃ z : ℤ,
      (z : ℚ) = (Nat.lcmUpto k : ℚ) ^ m *
        ((Polynomial.hasseDeriv ij.1 P * Polynomial.hasseDeriv ij.2 Q).eval (s : ℚ)) := by
    intro ij hij
    obtain ⟨z₁, hz₁⟩ := hP ij.1
    obtain ⟨z₂, hz₂⟩ := hQ ij.2
    refine ⟨z₁ * z₂, ?_⟩
    rw [Int.cast_mul, hz₁, hz₂, Polynomial.eval_mul]
    have hsum : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hsum, pow_add]
    ring
  choose f hf using hterm
  refine ⟨∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).attach, f ij.1 ij.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal m)]
  apply Finset.sum_congr rfl
  intro ij _
  exact hf ij.1 ij.2

lemma lcmUpto_pow_mul_hasseDeriv_pow_int {k s : ℕ} {P : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m P).eval (s : ℚ))
    (q m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) * (Polynomial.hasseDeriv m (P ^ q)).eval (s : ℚ) := by
  induction q generalizing m with
  | zero =>
    rw [pow_zero]
    cases m with
    | zero => exact ⟨1, by simp⟩
    | succ m =>
      refine ⟨0, ?_⟩
      have h0 : Polynomial.hasseDeriv (m + 1) (1 : Polynomial ℚ) = 0 := by
        ext j
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
        have hlt : 1 ≤ j + (m + 1) := by omega
        rw [Polynomial.coeff_one, if_neg (by omega), mul_zero]
      rw [h0, Polynomial.eval_zero, mul_zero, Int.cast_zero]
  | succ q ih =>
    rw [pow_succ]
    exact lcmUpto_pow_mul_hasseDeriv_mul_int ih hP m

lemma lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int {k : ℕ} (hk : 0 < k) (l₀ m s : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((Nat.lcmUpto k : ℚ) ^ m) *
      (Polynomial.hasseDeriv m (feldmanPoly k l₀)).eval (s : ℚ) := by
  unfold feldmanPoly
  apply lcmUpto_pow_mul_hasseDeriv_mul_int
  · exact lcmUpto_pow_mul_hasseDeriv_pow_int
      (fun r => lcmUpto_pow_mul_hasseDeriv_deltaPoly_int le_rfl) _
  · exact fun r => lcmUpto_pow_mul_hasseDeriv_deltaPoly_int (le_of_lt (Nat.mod_lt l₀ hk))

lemma log_lcmUpto_le (k : ℕ) : Real.log (Nat.lcmUpto k : ℝ) ≤ 6 * (k : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k)
  have hlog4 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have := Real.log_two_lt_d9
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

lemma lcmUpto_le_exp (k : ℕ) : (Nat.lcmUpto k : ℝ) ≤ Real.exp (6 * (k : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto k : ℝ) := by exact_mod_cast Nat.lcmUpto_pos k
  rw [← Real.log_le_iff_le_exp hpos]
  exact log_lcmUpto_le k

noncomputable def normSum (P : Polynomial ℂ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖

lemma normSum_nonneg (P : Polynomial ℂ) : 0 ≤ normSum P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma normSum_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSum P = ∑ m ∈ Finset.range (N + 1), ‖P.coeff m‖ := by
  unfold normSum
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro m _ hm
  rw [Finset.mem_range] at hm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]

lemma norm_coeff_le_normSum (P : Polynomial ℂ) (m : ℕ) : ‖P.coeff m‖ ≤ normSum P := by
  by_cases hm : m ≤ P.natDegree
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact normSum_nonneg P

lemma normSum_smul (c : ℂ) (P : Polynomial ℂ) : normSum (c • P) = ‖c‖ * normSum P := by
  by_cases hc : c = 0
  · subst hc; simp [normSum]
  · rw [normSum_eq_sum_of_natDegree_le (Polynomial.natDegree_smul_le c P)]
    unfold normSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Polynomial.coeff_smul, smul_eq_mul, norm_mul]

lemma normSum_X_add_C (a : ℂ) : normSum (X + C a) ≤ 1 + ‖a‖ := by
  rw [normSum_eq_sum_of_natDegree_le (show (X + C a).natDegree ≤ 1 by
    exact le_trans (Polynomial.natDegree_add_le _ _) (by simp))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero, norm_one]
  linarith

lemma normSum_mul_le (P Q : Polynomial ℂ) : normSum (P * Q) ≤ normSum P * normSum Q := by
  set N := P.natDegree + Q.natDegree
  rw [normSum_eq_sum_of_natDegree_le (Polynomial.natDegree_mul_le)]
  calc ∑ m ∈ Finset.range (N + 1), ‖(P * Q).coeff m‖
      ≤ ∑ m ∈ Finset.range (N + 1),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
        apply Finset.sum_le_sum
        intro m _
        rw [Polynomial.coeff_mul]
        calc ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff ij.1 * Q.coeff ij.2‖
            ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖P.coeff ij.1 * Q.coeff ij.2‖ :=
              norm_sum_le _ _
          _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              apply Finset.sum_congr rfl; intro ij _; rw [norm_mul]
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) *
        (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) := by
        rw [Finset.sum_mul_sum]
        set S := (Finset.range (P.natDegree + 1)) ×ˢ (Finset.range (Q.natDegree + 1))
        calc ∑ m ∈ Finset.range (N + 1),
              ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖
            = ∑ m ∈ Finset.range (N + 1),
              ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (· ∈ S),
                ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              apply Finset.sum_congr rfl
              intro m _
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro ij hij_mem hij
              have hnotS : ij ∉ S := fun hS => hij (Finset.mem_filter.mpr ⟨hij_mem, hS⟩)
              simp only [S, Finset.mem_product, Finset.mem_range, not_and] at hnotS
              by_cases h1 : ij.1 < P.natDegree + 1
              · have h2 : ¬ (ij.2 < Q.natDegree + 1) := hnotS h1
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), norm_zero, mul_zero]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega), norm_zero, zero_mul]
          _ = ∑ ij ∈ S, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              rw [← Finset.sum_biUnion]
              · congr 1
                ext ij
                simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                  Finset.HasAntidiagonal.mem_antidiagonal, S, Finset.mem_product]
                constructor
                · rintro ⟨_, _, _, hmem⟩; exact hmem
                · intro hmem
                  exact ⟨ij.1 + ij.2, by omega, rfl, hmem⟩
              · intro m₁ _ m₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro ij h1 h2
                rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
                exact hne (h1.1.symm.trans h2.1)
          _ = ∑ i ∈ Finset.range (P.natDegree + 1),
              ∑ j ∈ Finset.range (Q.natDegree + 1), ‖P.coeff i‖ * ‖Q.coeff j‖ :=
              Finset.sum_product (Finset.range (P.natDegree + 1)) (Finset.range (Q.natDegree + 1))
                (fun ij => ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖)

lemma normSum_one : normSum 1 = 1 := by
  simp [normSum]

lemma normSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normSum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (normSum_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (normSum_nonneg _))

lemma normSum_pow_le (P : Polynomial ℂ) (q : ℕ) : normSum (P ^ q) ≤ (normSum P) ^ q := by
  induction q with
  | zero => simp [normSum_one]
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (normSum_mul_le _ _) (mul_le_mul_of_nonneg_right ih (normSum_nonneg _))

lemma pow_div_factorial_mono {X : ℝ} (hX : 0 ≤ X) {a k : ℕ} (hak : a ≤ k) :
    (X + (a : ℝ)) ^ a / (a.factorial : ℝ) ≤ (X + (k : ℝ)) ^ k / (k.factorial : ℝ) := by
  induction hak with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ih ?_
    have h1 : (1 : ℝ) ≤ (X + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]
      push_cast; linarith
    have h2 : (X + (m : ℝ)) ^ m ≤ (X + ((m + 1 : ℕ) : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    calc (X + (m : ℝ)) ^ m / (m.factorial : ℝ)
        = (X + (m : ℝ)) ^ m / (m.factorial : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X + ((m + 1 : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) *
          ((X + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul (div_le_div_of_nonneg_right h2 (by positivity)) h1 zero_le_one
            (by positivity)
      _ = (X + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
          rw [pow_succ, hfac]; ring

lemma pow_div_factorial_le_exp_pow {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 0 < k) :
    (X + (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (X + (k : ℝ)) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg hkpos.le (k + 1)
    exact le_trans (Finset.single_le_sum
      (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hkpos.le _) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))) h
  have hfac_inv : ((k.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    rw [le_div_iff₀ (pow_pos hkpos k), inv_mul_eq_div]
    exact hexp
  calc (X + (k : ℝ)) ^ k / (k.factorial : ℝ)
      = (X + (k : ℝ)) ^ k * ((k.factorial : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (X + (k : ℝ)) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hfac_inv (by positivity)
    _ = (Real.exp 1 * (X + (k : ℝ)) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; ring_nf

lemma normSum_taylor_deltaPoly_le {a k : ℕ} (hk : 0 < k) (hak : a ≤ k) (z : ℂ) {R : ℝ}
    (hR : ‖z‖ ≤ R) :
    normSum (Polynomial.taylor z ((deltaPoly a).map (algebraMap ℚ ℂ))) ≤
      (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  unfold deltaPoly
  rw [Polynomial.map_smul, Polynomial.map_prod, Polynomial.taylor_apply,
    Polynomial.smul_comp, Polynomial.prod_comp, normSum_smul]
  have hnorm_smul : ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ = ((a.factorial : ℝ))⁻¹ := by
    simp
  have hprod : normSum (∏ r ∈ Finset.range a,
      (Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) ≤
      (R + 1 + (a : ℝ)) ^ a := by
    calc normSum (∏ r ∈ Finset.range a,
            (Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z))
        ≤ ∏ r ∈ Finset.range a,
            normSum ((Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) :=
          normSum_prod_le _ _
      _ ≤ ∏ _r ∈ Finset.range a, (R + 1 + (a : ℝ)) := by
          apply Finset.prod_le_prod (fun _ _ => normSum_nonneg _)
          intro r hr
          have hra : r + 1 ≤ a := Finset.mem_range.mp hr
          have heq : (Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z) =
              X + C (z + ((r + 1 : ℕ) : ℂ)) := by
            simp [Polynomial.add_comp, Polynomial.X_comp, add_assoc]
          rw [heq]
          calc normSum (X + C (z + ((r + 1 : ℕ) : ℂ)))
              ≤ 1 + ‖z + ((r + 1 : ℕ) : ℂ)‖ := normSum_X_add_C _
            _ ≤ 1 + (‖z‖ + ‖((r + 1 : ℕ) : ℂ)‖) := by
                linarith [norm_add_le z ((r + 1 : ℕ) : ℂ)]
            _ ≤ R + 1 + (a : ℝ) := by
                rw [Complex.norm_natCast]
                have hle : ((r + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hra
                linarith
      _ = (R + 1 + (a : ℝ)) ^ a := by simp
  have hstep : ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ *
      normSum (∏ r ∈ Finset.range a,
        (Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) ≤
      (R + 1 + (a : ℝ)) ^ a / (a.factorial : ℝ) := by
    rw [hnorm_smul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  calc ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ *
        normSum (∏ r ∈ Finset.range a,
          (Polynomial.map (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z))
      ≤ (R + 1 + (a : ℝ)) ^ a / (a.factorial : ℝ) := hstep
    _ ≤ (R + 1 + (k : ℝ)) ^ k / (k.factorial : ℝ) :=
          pow_div_factorial_mono (by linarith) hak
    _ ≤ (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k :=
          pow_div_factorial_le_exp_pow (by linarith) hk

lemma norm_eval_hasseDeriv_feldmanPoly_le {k L₀ l₀ m : ℕ} (hk : 0 < k) (hl : l₀ ≤ L₀)
    (z : ℂ) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖((Polynomial.hasseDeriv m (feldmanPoly k l₀)).map (algebraMap ℚ ℂ)).eval z‖ ≤
      (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbase_ge1 : (1 : ℝ) ≤ Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ) := by
    rw [one_le_div hkpos]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith
  rw [← hasseDeriv_map, ← Polynomial.taylor_coeff]
  refine le_trans (norm_coeff_le_normSum _ m) ?_
  unfold feldmanPoly
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.taylor_apply,
    Polynomial.mul_comp, Polynomial.pow_comp]
  have h1 := normSum_taylor_deltaPoly_le hk le_rfl z hR
  have h2 := normSum_taylor_deltaPoly_le hk (le_of_lt (Nat.mod_lt l₀ hk)) z hR
  rw [Polynomial.taylor_apply] at h1 h2
  calc normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z) ^ (l₀ / k) *
          ((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z))
      ≤ normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z) ^ (l₀ / k)) *
        normSum (((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z)) :=
          normSum_mul_le _ _
    _ ≤ (normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z))) ^ (l₀ / k) *
        normSum (((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z)) :=
          mul_le_mul_of_nonneg_right (normSum_pow_le _ _) (normSum_nonneg _)
    _ ≤ ((Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k) ^ (l₀ / k) *
        (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k := by
          exact mul_le_mul (pow_le_pow_left₀ (normSum_nonneg _) h1 _) h2 (normSum_nonneg _)
            (by positivity)
    _ = (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (k * (l₀ / k) + k) := by
          rw [← pow_mul, ← pow_add]
    _ ≤ (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) := by
          apply pow_le_pow_right₀ hbase_ge1
          have hdiv : k * (l₀ / k) ≤ l₀ := Nat.mul_div_le l₀ k
          omega

noncomputable def normSumHalf (P : Polynomial ℂ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m)

lemma normSumHalf_nonneg (P : Polynomial ℂ) : 0 ≤ normSumHalf P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)

lemma normSumHalf_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSumHalf P = ∑ m ∈ Finset.range (N + 1), ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m) := by
  unfold normSumHalf
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro m _ hm
  rw [Finset.mem_range] at hm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

lemma norm_coeff_le_two_pow_mul_normSumHalf (P : Polynomial ℂ) (m : ℕ) :
    ‖P.coeff m‖ ≤ (2 : ℝ) ^ m * normSumHalf P := by
  have hterm : ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m) ≤ normSumHalf P := by
    by_cases hm : m ≤ P.natDegree
    · exact Finset.single_le_sum (fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      exact normSumHalf_nonneg P
  have hmul := mul_le_mul_of_nonneg_left hterm (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity)
  have hcancel : (2 : ℝ) ^ m * (‖P.coeff m‖ * (1 / 2 : ℝ) ^ m) = ‖P.coeff m‖ := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  linarith

lemma normSumHalf_one : normSumHalf 1 = 1 := by
  simp [normSumHalf]

lemma normSumHalf_mul_le (P Q : Polynomial ℂ) :
    normSumHalf (P * Q) ≤ normSumHalf P * normSumHalf Q := by
  set N := P.natDegree + Q.natDegree
  rw [normSumHalf_eq_sum_of_natDegree_le Polynomial.natDegree_mul_le]
  calc ∑ m ∈ Finset.range (N + 1), ‖(P * Q).coeff m‖ * (1 / 2 : ℝ) ^ m
      ≤ ∑ m ∈ Finset.range (N + 1),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
            (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
        apply Finset.sum_le_sum
        intro m _
        rw [Polynomial.coeff_mul]
        calc ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff ij.1 * Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ m
            ≤ (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ‖P.coeff ij.1 * Q.coeff ij.2‖) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
          _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro ij hij
              have hsum : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
              rw [norm_mul, ← hsum, pow_add]; ring
    _ = normSumHalf P * normSumHalf Q := by
        unfold normSumHalf
        rw [Finset.sum_mul_sum]
        set S := (Finset.range (P.natDegree + 1)) ×ˢ (Finset.range (Q.natDegree + 1))
        calc ∑ m ∈ Finset.range (N + 1),
              ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2)
            = ∑ m ∈ Finset.range (N + 1),
              ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (· ∈ S),
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              apply Finset.sum_congr rfl
              intro m _
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro ij hij_mem hij
              have hnotS : ij ∉ S := fun hS => hij (Finset.mem_filter.mpr ⟨hij_mem, hS⟩)
              simp only [S, Finset.mem_product, Finset.mem_range, not_and] at hnotS
              by_cases h1 : ij.1 < P.natDegree + 1
              · have h2 : ¬ (ij.2 < Q.natDegree + 1) := hnotS h1
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), norm_zero, zero_mul, mul_zero]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega), norm_zero, zero_mul, zero_mul]
          _ = ∑ ij ∈ S,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              rw [← Finset.sum_biUnion]
              · congr 1
                ext ij
                simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                  Finset.HasAntidiagonal.mem_antidiagonal, S, Finset.mem_product]
                constructor
                · rintro ⟨_, _, _, hmem⟩; exact hmem
                · intro hmem; exact ⟨ij.1 + ij.2, by omega, rfl, hmem⟩
              · intro m₁ _ m₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro ij h1 h2
                rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
                exact hne (h1.1.symm.trans h2.1)
          _ = ∑ i ∈ Finset.range (P.natDegree + 1),
              ∑ j ∈ Finset.range (Q.natDegree + 1),
                (‖P.coeff i‖ * (1 / 2 : ℝ) ^ i) * (‖Q.coeff j‖ * (1 / 2 : ℝ) ^ j) :=
              Finset.sum_product (Finset.range (P.natDegree + 1)) (Finset.range (Q.natDegree + 1))
                (fun ij => (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2))

lemma normSumHalf_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSumHalf (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSumHalf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normSumHalf_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (normSumHalf_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (normSumHalf_nonneg _))

lemma normSumHalf_pow_le (P : Polynomial ℂ) (q : ℕ) :
    normSumHalf (P ^ q) ≤ (normSumHalf P) ^ q := by
  induction q with
  | zero => simp [normSumHalf_one]
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (normSumHalf_mul_le _ _) (mul_le_mul_of_nonneg_right ih (normSumHalf_nonneg _))

noncomputable def truncPoly (S : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range S, C (P.coeff m) * X ^ m

lemma coeff_truncPoly (S : ℕ) (P : Polynomial ℂ) (m : ℕ) :
    (truncPoly S P).coeff m = if m < S then P.coeff m else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < S
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < S := Finset.mem_range.mp hb
    exact if_neg (by omega)

lemma natDegree_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    (truncPoly S P).natDegree ≤ S := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_truncPoly, if_neg (by omega)]

lemma normSumHalf_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    normSumHalf (truncPoly S P) ≤ normSumHalf P := by
  set N := max S P.natDegree
  rw [normSumHalf_eq_sum_of_natDegree_le (le_trans (natDegree_truncPoly_le S P) (le_max_left _ _)),
    normSumHalf_eq_sum_of_natDegree_le (le_max_right S P.natDegree)]
  apply Finset.sum_le_sum
  intro m _
  rw [coeff_truncPoly]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (by positivity)

lemma coeff_mul_eq_of_coeff_eq_lt {S : ℕ} {A B B' : Polynomial ℂ}
    (hB : ∀ m < S, B.coeff m = B'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A * B').coeff m := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hB ij.2 (by omega)]

lemma coeff_mul_eq_of_coeff_eq_lt_left {S : ℕ} {A A' B : Polynomial ℂ}
    (hA : ∀ m < S, A.coeff m = A'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A' * B).coeff m := by
  rw [mul_comm A B, mul_comm A' B]
  exact coeff_mul_eq_of_coeff_eq_lt hA hm

lemma coeff_pow_eq_one_of_coeff_eq_one {S : ℕ} {P : Polynomial ℂ}
    (hP : ∀ m < S, P.coeff m = (1 : Polynomial ℂ).coeff m) (q : ℕ) :
    ∀ m < S, (P ^ q).coeff m = (1 : Polynomial ℂ).coeff m := by
  induction q with
  | zero => intro m _; simp
  | succ q ih =>
    intro m hm
    rw [pow_succ]
    calc (P ^ q * P).coeff m
        = (1 * P).coeff m := coeff_mul_eq_of_coeff_eq_lt_left ih hm
      _ = P.coeff m := by rw [one_mul]
      _ = (1 : Polynomial ℂ).coeff m := hP m hm

lemma coeff_prod_eq_one_of_coeff_eq_one {ι : Type*} (s : Finset ι) (S : ℕ) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ m < S, (f i).coeff m = (1 : Polynomial ℂ).coeff m) :
    ∀ m < S, (∏ i ∈ s, f i).coeff m = (1 : Polynomial ℂ).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc (f a * ∏ i ∈ s, f i).coeff m
        = (1 * ∏ i ∈ s, f i).coeff m := coeff_mul_eq_of_coeff_eq_lt_left h1 hm
      _ = (∏ i ∈ s, f i).coeff m := by rw [one_mul]
      _ = (1 : Polynomial ℂ).coeff m := h2 m hm

noncomputable def invTrunc (S : ℕ) (c : ℂ) : Polynomial ℂ :=
  ∑ a ∈ Finset.range S, C (c⁻¹ * (-c⁻¹) ^ a) * X ^ a

lemma coeff_invTrunc (S : ℕ) (c : ℂ) (m : ℕ) :
    (invTrunc S c).coeff m = if m < S then c⁻¹ * (-c⁻¹) ^ m else 0 := by
  unfold invTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < S
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < S := Finset.mem_range.mp hb
    exact if_neg (by omega)

lemma mul_invTrunc_coeff {S : ℕ} {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : m < S) :
    ((C c + X) * invTrunc S c).coeff m = (1 : Polynomial ℂ).coeff m := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_invTrunc, if_pos hm]
  cases m with
  | zero =>
    simp [mul_inv_cancel₀ hc]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_invTrunc, if_pos (by omega)]
    rw [pow_succ, Polynomial.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : c * (c⁻¹ * ((-c⁻¹) ^ m * (-c⁻¹))) = (-c⁻¹) ^ m * (-c⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [h1]
    ring

lemma normSumHalf_invTrunc_le {S : ℕ} {c : ℂ} (hc : 1 ≤ ‖c‖) :
    normSumHalf (invTrunc S c) ≤ 2 / ‖c‖ := by
  have hcpos : 0 < ‖c‖ := lt_of_lt_of_le zero_lt_one hc
  have hdeg : (invTrunc S c).natDegree ≤ S := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [coeff_invTrunc, if_neg (by omega)]
  rw [normSumHalf_eq_sum_of_natDegree_le hdeg]
  calc ∑ m ∈ Finset.range (S + 1), ‖(invTrunc S c).coeff m‖ * (1 / 2 : ℝ) ^ m
      ≤ ∑ m ∈ Finset.range (S + 1), ‖c‖⁻¹ * (1 / 2 : ℝ) ^ m := by
        apply Finset.sum_le_sum
        intro m _
        rw [coeff_invTrunc]
        split_ifs
        · rw [norm_mul, norm_inv, norm_pow, norm_neg, norm_inv]
          have hpow : (‖c‖⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc)
          have hmul : ‖c‖⁻¹ * (‖c‖⁻¹) ^ m ≤ ‖c‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          rw [mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
        · rw [norm_zero, zero_mul]; positivity
    _ = ‖c‖⁻¹ * ∑ m ∈ Finset.range (S + 1), (1 / 2 : ℝ) ^ m := by rw [← Finset.mul_sum]
    _ ≤ ‖c‖⁻¹ * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (by norm_num)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S + 1) := by positivity
        have hrew : ((1 / 2 : ℝ) ^ (S + 1) - 1) / ((1 / 2 : ℝ) - 1) =
            2 * (1 - (1 / 2 : ℝ) ^ (S + 1)) := by ring
        rw [hrew]; linarith
    _ = 2 / ‖c‖ := by ring

lemma derivative_hasseDeriv_eq (m : ℕ) (P : Polynomial ℂ) :
    Polynomial.derivative (Polynomial.hasseDeriv m P) =
      ((m + 1 : ℕ) : ℂ) • Polynomial.hasseDeriv (m + 1) P := by
  have h := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := ℂ) 1 m) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Polynomial.hasseDeriv_one] at h
  rw [h, add_comm 1 m, Nat.choose_one_right, nsmul_eq_mul, Polynomial.smul_eq_C_mul]
  simp

lemma hasDerivAt_eval_poly (P : Polynomial ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => P.eval w) (P.derivative.eval z) z := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
    Polynomial.hasDerivAt_aeval P z

lemma iteratedDeriv_eval_poly (s : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) z =
      (s.factorial : ℂ) * (Polynomial.hasseDeriv s P).eval z := by
  induction s generalizing P z with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun w : ℂ => P.eval w) = fun w : ℂ => P.derivative.eval w := by
      funext w; exact (hasDerivAt_eval_poly P w).deriv
    rw [hd, ih P.derivative z, ← Polynomial.hasseDeriv_one]
    have hcomp := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := ℂ) s 1) P
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    rw [hcomp, Polynomial.eval_smul, nsmul_eq_mul, Nat.choose_succ_self_right,
      Nat.factorial_succ]
    push_cast; ring

lemma iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff (s : ℕ) (P : Polynomial ℂ) (a : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) a =
      (s.factorial : ℂ) * (Polynomial.taylor a P).coeff s := by
  rw [iteratedDeriv_eval_poly, Polynomial.taylor_coeff]

lemma iteratedDeriv_mul_linear (a : ℂ) {q : ℂ → ℂ} (hq : Differentiable ℂ q) (s : ℕ) :
    iteratedDeriv (s + 1) (fun z => (z - a) * q z) a =
      ((s + 1 : ℕ) : ℂ) * iteratedDeriv s q a := by
  have h1 : ContDiffAt ℂ (s + 1 : ℕ) (fun z : ℂ => z - a) a :=
    (differentiable_id.sub (differentiable_const a)).contDiff.contDiffAt
  have h2 : ContDiffAt ℂ (s + 1 : ℕ) q a := hq.contDiff.contDiffAt
  change iteratedDeriv (s + 1) ((fun z : ℂ => z - a) * q) a = _
  rw [iteratedDeriv_mul h1 h2]
  rw [Finset.sum_eq_single 1]
  · have hd1 : iteratedDeriv 1 (fun z : ℂ => z - a) a = 1 := by
      rw [iteratedDeriv_one]
      exact ((hasDerivAt_id a).sub_const a).deriv
    simp [hd1]
  · intro i hi hne
    have hle : i ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases i with _ | i'
    · simp
    · rcases i' with _ | i''
      · exact False.elim (hne rfl)
      · have hzero : iteratedDeriv (i'' + 2) (fun z : ℂ => z - a) a = 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd1 : deriv (fun z : ℂ => z - a) = fun _ => (1 : ℂ) := by
            funext w; exact ((hasDerivAt_id w).sub_const a).deriv
          rw [hd1]
          have hd2 : deriv (fun _ : ℂ => (1 : ℂ)) = (0 : ℂ → ℂ) := by
            funext w; exact deriv_const w (1 : ℂ)
          rw [hd2]; simp
        rw [hzero, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

lemma exists_entire_mul_sub_pow_eq (a : ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (z - a) ^ S * q z := by
  induction S generalizing g with
  | zero => exact ⟨g, hg, fun z => by simp⟩
  | succ S ih =>
    have hga : g a = 0 := by simpa using hvan 0 (Nat.succ_pos S)
    have hq1_diff : Differentiable ℂ (dslope g a) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn
    have hfac : ∀ z, g z = (z - a) * dslope g a z := by
      intro z
      have h := sub_smul_dslope g a z
      rw [smul_eq_mul, hga, sub_zero] at h
      exact h.symm
    have hvan1 : ∀ s < S, iteratedDeriv s (dslope g a) a = 0 := by
      intro s hs
      have h0 : iteratedDeriv (s + 1) g a = 0 := hvan (s + 1) (Nat.succ_lt_succ hs)
      have heq : g = fun z => (z - a) * dslope g a z := funext hfac
      rw [heq, iteratedDeriv_mul_linear a hq1_diff s] at h0
      have hne : ((s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨q, hq_diff, hq_eq⟩ := ih hq1_diff hvan1
    refine ⟨q, hq_diff, fun z => ?_⟩
    rw [hfac z, hq_eq z, pow_succ', mul_assoc]

lemma iteratedDeriv_mul_eq_zero_of_left_ne_zero {a : ℂ} {S : ℕ} {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) (hua : u a ≠ 0)
    (hvan : ∀ s < S, iteratedDeriv s (fun z => u z * v z) a = 0) :
    ∀ s < S, iteratedDeriv s v a = 0 := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have h0 : iteratedDeriv s (u * v) a = 0 := hvan s hs
    rw [iteratedDeriv_mul hu.contDiff.contDiffAt hv.contDiff.contDiffAt] at h0
    rw [Finset.sum_eq_single 0] at h0
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hua
    · intro i hi hne
      have hle : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hlt : s - i < s := by omega
      rw [ih (s - i) hlt (lt_trans hlt hs), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos s)))

lemma exists_entire_mul_prod_pow_eq (I : Finset ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ a ∈ I, ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (∏ a ∈ I, (z - a) ^ S) * q z := by
  classical
  induction I using Finset.induction_on generalizing g with
  | empty => exact ⟨g, hg, fun z => by simp⟩
  | insert a I ha ih =>
    obtain ⟨q₁, hq₁_diff, hq₁_eq⟩ := exists_entire_mul_sub_pow_eq a S hg
      (hvan a (Finset.mem_insert_self a I))
    have hvan₁ : ∀ b ∈ I, ∀ s < S, iteratedDeriv s q₁ b = 0 := by
      intro b hb
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (fun hba => ha (hba ▸ hb))
      have hpow_diff : Differentiable ℂ (fun z : ℂ => (z - a) ^ S) :=
        (differentiable_id.sub (differentiable_const a)).pow S
      have hvan_b : ∀ s < S, iteratedDeriv s (fun z => (z - a) ^ S * q₁ z) b = 0 := by
        intro s hs
        have heq : (fun z => (z - a) ^ S * q₁ z) = g := funext fun z => (hq₁_eq z).symm
        rw [heq]
        exact hvan b (Finset.mem_insert_of_mem hb) s hs
      exact iteratedDeriv_mul_eq_zero_of_left_ne_zero hpow_diff hq₁_diff (pow_ne_zero S hne) hvan_b
    obtain ⟨q, hq_diff, hq_eq⟩ := ih hq₁_diff hvan₁
    refine ⟨q, hq_diff, fun z => ?_⟩
    rw [Finset.prod_insert ha, mul_assoc, ← hq_eq z, ← hq₁_eq z]

lemma prod_Icc_sub_eq_descFactorial {h l' : ℕ} (hl' : h < l') :
    ∏ u ∈ Finset.Icc 1 h, (l' - u) = (l' - 1).descFactorial h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hIcc : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih (by omega), Nat.descFactorial_succ]
    have hsub : l' - 1 - h = l' - (h + 1) := by omega
    rw [hsub]

lemma prod_Icc_erase_abs_sub_eq {h l : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) :
    (∏ u ∈ (Finset.Icc 1 h).erase l, |(l : ℤ) - (u : ℤ)|) =
      (((l - 1).factorial * (h - l).factorial : ℕ) : ℤ) := by
  have hpart : (Finset.Icc 1 h).erase l = Finset.Ico 1 l ∪ Finset.Ioc l h := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 1 l) (Finset.Ioc l h) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  rw [hpart, Finset.prod_union hdisj, Nat.cast_mul]
  congr 1
  · have hleft : ∏ u ∈ Finset.Ico 1 l, |(l : ℤ) - (u : ℤ)| =
        ((∏ u ∈ Finset.Ico 1 l, (l - u) : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro u hu
      have hul : u < l := (Finset.mem_Ico.mp hu).2
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) - (u : ℤ)), Int.ofNat_sub hul.le]
    rw [hleft]
    congr 1
    clear hpart hdisj hleft hlh
    induction l with
    | zero => omega
    | succ l' ih =>
      rcases Nat.eq_zero_or_pos l' with rfl | hl'pos
      · simp
      · have hIco : Finset.Ico 1 (l' + 1) = insert 1 (Finset.Ico 2 (l' + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hbij : ∏ u ∈ Finset.Ico 2 (l' + 1), (l' + 1 - u) =
            ∏ u ∈ Finset.Ico 1 l', (l' - u) := by
          refine Finset.prod_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
          · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
          · intro b hb; refine ⟨b + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hb ⊢; omega
          · intro u hu; simp only [Finset.mem_Ico] at hu; omega
        rw [hIco, Finset.prod_insert (by simp), hbij, ih hl'pos]
        have hsub : l' + 1 - 1 = l' := by omega
        rw [hsub]
        cases l' with
        | zero => omega
        | succ m => rw [Nat.factorial_succ]; simp
  · have hright : ∏ u ∈ Finset.Ioc l h, |(l : ℤ) - (u : ℤ)| =
        ((∏ u ∈ Finset.Ioc l h, (u - l) : ℕ) : ℤ) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro u hu
      have hlu : l < u := (Finset.mem_Ioc.mp hu).1
      rw [abs_of_nonpos (by omega : (l : ℤ) - (u : ℤ) ≤ 0), neg_sub, Int.ofNat_sub hlu.le]
    rw [hright]
    congr 1
    have hbij : ∏ u ∈ Finset.Ioc l h, (u - l) = ∏ r ∈ Finset.Icc 1 (h - l), r := by
      refine Finset.prod_bij (fun u _ => u - l) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ioc] at hu₁ hu₂; omega
      · intro b hb; refine ⟨b + l, ?_, by omega⟩; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hb ⊢; omega
      · intro u _; rfl
    rw [hbij]
    set m := h - l
    clear hpart hdisj hright hbij hl1 hlh
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

lemma factorial_ratio_le {h l l' : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) (hl'lo : h < l')
    (hl'hi : l' ≤ 2 * h) :
    ((l' - 1).descFactorial h : ℝ) / (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ≤
      (h : ℝ) * (2 : ℝ) ^ (3 * h) := by
  have h1 : (l' - 1).descFactorial h = h.factorial * (l' - 1).choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : h.factorial = h * (h - 1).factorial := by
    cases h with
    | zero => omega
    | succ h' => simp [Nat.factorial_succ]
  have h3 : (h - 1).factorial = (h - 1).choose (l - 1) * ((l - 1).factorial * (h - l).factorial) := by
    have hsub : h - 1 - (l - 1) = h - l := by omega
    have hmul := Nat.choose_mul_factorial_mul_factorial (show l - 1 ≤ h - 1 by omega)
    rw [hsub] at hmul
    rw [← hmul, mul_assoc]
  have hden_pos : (0 : ℝ) < (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) := by positivity
  have hnum_eq : ((l' - 1).descFactorial h : ℝ) =
      ((h * (h - 1).choose (l - 1) * (l' - 1).choose h : ℕ) : ℝ) *
      (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) := by
    have hnat : (l' - 1).descFactorial h =
        h * (h - 1).choose (l - 1) * (l' - 1).choose h * ((l - 1).factorial * (h - l).factorial) := by
      rw [h1, h2, h3]; ring
    rw [← Nat.cast_mul, hnat]
  rw [hnum_eq, mul_div_cancel_right₀ _ hden_pos.ne']
  have hc1 : (h - 1).choose (l - 1) ≤ 2 ^ h :=
    le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc2 : (l' - 1).choose h ≤ 2 ^ (2 * h) :=
    le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hprod : h * (h - 1).choose (l - 1) * (l' - 1).choose h ≤ h * 2 ^ (3 * h) := by
    calc h * (h - 1).choose (l - 1) * (l' - 1).choose h
        ≤ h * 2 ^ h * 2 ^ (2 * h) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left h hc1) hc2
      _ = h * 2 ^ (3 * h) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  exact_mod_cast hprod

theorem hermite_schwarz_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {h S l' : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) (hl'lo : h < l') (hl'hi : l' ≤ 2 * h)
    {Mf eps : ℝ} (_hMf : 0 ≤ Mf) (heps : 0 ≤ eps)
    (hcircle : ∀ w : ℂ, ‖w‖ = 32 * (h : ℝ) → ‖f w‖ ≤ Mf)
    (hderiv : ∀ l ∈ Finset.Icc 1 h, ∀ s < S,
      ‖iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ)‖ ≤ eps) :
    ‖f (l' : ℂ)‖ ≤
      ((2 / 31 : ℝ) ^ (h * S)) * Mf +
      4 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
  classical
  set R : ℝ := 32 * (h : ℝ)
  have hRpos : 0 < R := by positivity
  
  let E : Polynomial ℂ := ∏ u ∈ Finset.Icc 1 h, (X - C (u : ℂ)) ^ S
  let El : ℕ → Polynomial ℂ := fun l => ∏ u ∈ (Finset.Icc 1 h).erase l, (X - C (u : ℂ)) ^ S
  have hE_split : ∀ l ∈ Finset.Icc 1 h, E = (X - C (l : ℂ)) ^ S * El l := by
    intro l hl
    dsimp only [E, El]
    exact (Finset.mul_prod_erase (Finset.Icc 1 h) (fun u => (X - C (u : ℂ)) ^ S) hl).symm
  
  let Hl : ℕ → Polynomial ℂ := fun l =>
    truncPoly S (∏ u ∈ (Finset.Icc 1 h).erase l, invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)
  
  let Tl : ℕ → Polynomial ℂ := fun l =>
    ∑ s ∈ Finset.range S, C (iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ)) * X ^ s
  
  let Gl : ℕ → Polynomial ℂ := fun l => truncPoly S (Tl l * Hl l)
  
  let Q : Polynomial ℂ := ∑ l ∈ Finset.Icc 1 h, El l * (Gl l).comp (X - C (l : ℂ))
  
  have hHl_bound : ∀ l ∈ Finset.Icc 1 h,
      normSumHalf (Hl l) ≤
        ((2 : ℝ) ^ ((h - 1) * S)) / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlh : l ≤ h := (Finset.mem_Icc.mp hl).2
    refine le_trans (normSumHalf_truncPoly_le S _) ?_
    refine le_trans (normSumHalf_prod_le _ _) ?_
    calc ∏ u ∈ (Finset.Icc 1 h).erase l, normSumHalf (invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)
        ≤ ∏ u ∈ (Finset.Icc 1 h).erase l, (2 / ‖(l : ℂ) - (u : ℂ)‖) ^ S := by
          apply Finset.prod_le_prod (fun _ _ => normSumHalf_nonneg _)
          intro u hu
          have hne : u ≠ l := Finset.ne_of_mem_erase hu
          have hge1 : (1 : ℝ) ≤ ‖(l : ℂ) - (u : ℂ)‖ := by
            have hcast : ((l : ℂ) - (u : ℂ)) = (((l : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
            rw [hcast, Complex.norm_intCast]
            have h1 : (1 : ℤ) ≤ |(l : ℤ) - (u : ℤ)| := by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · rw [abs_of_pos (by omega : (0 : ℤ) < (l : ℤ) - (u : ℤ))]; omega
              · rw [abs_of_neg (by omega : (l : ℤ) - (u : ℤ) < 0)]; omega
            exact_mod_cast h1
          exact le_trans (normSumHalf_pow_le _ S)
            (pow_le_pow_left₀ (normSumHalf_nonneg _) (normSumHalf_invTrunc_le hge1) S)
      _ = ((2 : ℝ) ^ ((h - 1) * S)) / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
          simp only [div_pow, Finset.prod_div_distrib]
          rw [Finset.prod_const, Finset.card_erase_of_mem hl, Nat.card_Icc,
            show h + 1 - 1 = h by omega, ← pow_mul, mul_comm S (h - 1)]
          congr 1
          rw [Finset.prod_pow]
          congr 1
          have hprod := prod_Icc_erase_abs_sub_eq hl1 hlh
          have hcast : ∏ u ∈ (Finset.Icc 1 h).erase l, ‖(l : ℂ) - (u : ℂ)‖ =
              ((∏ u ∈ (Finset.Icc 1 h).erase l, |(l : ℤ) - (u : ℤ)| : ℤ) : ℝ) := by
            rw [Int.cast_prod]
            apply Finset.prod_congr rfl
            intro u _
            have hc : ((l : ℂ) - (u : ℂ)) = (((l : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
            rw [hc, Complex.norm_intCast, Int.cast_abs]
          rw [hcast, hprod, Int.cast_natCast]
  have hTl_bound : ∀ l ∈ Finset.Icc 1 h, normSumHalf (Tl l) ≤ 2 * eps := by
    intro l hl
    have hcoeff : ∀ m, (Tl l).coeff m =
        if m < S then iteratedDeriv m f (l : ℂ) / (m.factorial : ℂ) else 0 := by
      intro m
      dsimp only [Tl]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < S
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro b _ hne; exact if_neg (Ne.symm hne)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
      · rw [if_neg hm]
        apply Finset.sum_eq_zero
        intro b hb
        have hlt : b < S := Finset.mem_range.mp hb
        exact if_neg (by omega)
    have hdeg : (Tl l).natDegree ≤ S := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm; rw [hcoeff m, if_neg (by omega)]
    rw [normSumHalf_eq_sum_of_natDegree_le hdeg]
    calc ∑ m ∈ Finset.range (S + 1), ‖(Tl l).coeff m‖ * (1 / 2 : ℝ) ^ m
        ≤ ∑ m ∈ Finset.range (S + 1), eps * (1 / 2 : ℝ) ^ m := by
          apply Finset.sum_le_sum
          intro m _
          rw [hcoeff m]
          split_ifs with hm
          · exact mul_le_mul_of_nonneg_right (hderiv l hl m hm) (by positivity)
          · rw [norm_zero, zero_mul]; positivity
      _ = eps * ∑ m ∈ Finset.range (S + 1), (1 / 2 : ℝ) ^ m := by rw [← Finset.mul_sum]
      _ ≤ eps * 2 := by
          apply mul_le_mul_of_nonneg_left _ heps
          rw [geom_sum_eq (by norm_num)]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S + 1) := by positivity
          have hrew : ((1 / 2 : ℝ) ^ (S + 1) - 1) / ((1 / 2 : ℝ) - 1) =
              2 * (1 - (1 / 2 : ℝ) ^ (S + 1)) := by ring
          rw [hrew]; linarith
      _ = 2 * eps := by ring
  have hGl_coeff : ∀ l ∈ Finset.Icc 1 h, ∀ k < S,
      ‖(Gl l).coeff k‖ ≤
        ((2 : ℝ) ^ (h * S + 1)) * eps / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
    intro l hl k hk
    have hnh : normSumHalf (Gl l) ≤
        2 * eps * (((2 : ℝ) ^ ((h - 1) * S)) /
          ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
      refine le_trans (normSumHalf_truncPoly_le S _) ?_
      refine le_trans (normSumHalf_mul_le _ _) ?_
      exact mul_le_mul (hTl_bound l hl) (hHl_bound l hl) (normSumHalf_nonneg _) (by positivity)
    refine le_trans (norm_coeff_le_two_pow_mul_normSumHalf (Gl l) k) ?_
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ S :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hk)
    calc (2 : ℝ) ^ k * normSumHalf (Gl l)
        ≤ (2 : ℝ) ^ S * (2 * eps * (((2 : ℝ) ^ ((h - 1) * S)) /
            ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
          mul_le_mul h2k hnh (normSumHalf_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ (h * S + 1)) * eps / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
          have hexp : S + 1 + (h - 1) * S = h * S + 1 := by
            have : (h - 1) * S + S = h * S := by
              cases h with
              | zero => omega
              | succ h' => simp [Nat.add_mul]
            omega
          have hpow : (2 : ℝ) ^ S * 2 * (2 : ℝ) ^ ((h - 1) * S) = (2 : ℝ) ^ (h * S + 1) := by
            rw [← hexp, pow_add, pow_add, pow_one]
          calc (2 : ℝ) ^ S * (2 * eps * ((2 : ℝ) ^ ((h - 1) * S) /
                ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)))
              = ((2 : ℝ) ^ S * 2 * (2 : ℝ) ^ ((h - 1) * S)) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by ring
            _ = (2 : ℝ) ^ (h * S + 1) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by rw [hpow]
  
  have hQ_van : ∀ l ∈ Finset.Icc 1 h, ∀ s < S,
      iteratedDeriv s (fun z => f z - Q.eval z) (l : ℂ) = 0 := by
    intro l hl s hs
    have hQdiff : Differentiable ℂ (fun z : ℂ => Q.eval z) :=
      fun z => (hasDerivAt_eval_poly Q z).differentiableAt
    have hsub_deriv : iteratedDeriv s (fun z => f z - Q.eval z) (l : ℂ) =
        iteratedDeriv s f (l : ℂ) - iteratedDeriv s (fun z => Q.eval z) (l : ℂ) := by
      have h1 : ContDiffAt ℂ (s : ℕ) f (l : ℂ) := hf.contDiff.contDiffAt
      have h2 : ContDiffAt ℂ (s : ℕ) (fun z : ℂ => Q.eval z) (l : ℂ) := hQdiff.contDiff.contDiffAt
      exact iteratedDeriv_fun_sub h1 h2
    rw [hsub_deriv, sub_eq_zero, iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff]
    
    have htaylor_Q : (Polynomial.taylor (l : ℂ) Q).coeff s =
        iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ) := by
      rw [Polynomial.taylor_apply]
      dsimp only [Q]
      rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single l]
      · rw [Polynomial.mul_comp, Polynomial.comp_assoc]
        have hcompX : (X - C (l : ℂ)).comp (X + C (l : ℂ)) = X := by
          simp [Polynomial.sub_comp, Polynomial.X_comp]
        rw [hcompX, Polynomial.comp_X]
        
        have hEl_Hl : ∀ m < S,
            (((El l).comp (X + C (l : ℂ))) * Hl l).coeff m = (1 : Polynomial ℂ).coeff m := by
          intro m hm
          have h1 : (((El l).comp (X + C (l : ℂ))) * Hl l).coeff m =
              (((El l).comp (X + C (l : ℂ))) *
                (∏ u ∈ (Finset.Icc 1 h).erase l, invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)).coeff m := by
            apply coeff_mul_eq_of_coeff_eq_lt _ hm
            intro k hk; exact (coeff_truncPoly S _ k).trans (if_pos hk)
          rw [h1]
          dsimp only [El]
          rw [Polynomial.prod_comp, ← Finset.prod_mul_distrib]
          apply coeff_prod_eq_one_of_coeff_eq_one _ S _ _ m hm
          intro u hu k hk
          rw [Polynomial.pow_comp, ← mul_pow]
          apply coeff_pow_eq_one_of_coeff_eq_one _ S k hk
          intro j hj
          have hlin : (X - C (u : ℂ)).comp (X + C (l : ℂ)) = C ((l : ℂ) - (u : ℂ)) + X := by
            simp [Polynomial.sub_comp, Polynomial.X_comp]; ring
          rw [hlin]
          have hne : (l : ℂ) - (u : ℂ) ≠ 0 := by
            have hu_ne : u ≠ l := Finset.ne_of_mem_erase hu
            exact sub_ne_zero.mpr (by exact_mod_cast hu_ne.symm)
          exact mul_invTrunc_coeff hne hj
        have hstep1 : (((El l).comp (X + C (l : ℂ))) * Gl l).coeff s =
            (((El l).comp (X + C (l : ℂ))) * (Tl l * Hl l)).coeff s := by
          apply coeff_mul_eq_of_coeff_eq_lt _ hs
          intro k hk; exact (coeff_truncPoly S _ k).trans (if_pos hk)
        rw [hstep1]
        have hrearr : ((El l).comp (X + C (l : ℂ))) * (Tl l * Hl l) =
            Tl l * (((El l).comp (X + C (l : ℂ))) * Hl l) := by ring
        rw [hrearr]
        calc (Tl l * (((El l).comp (X + C (l : ℂ))) * Hl l)).coeff s
            = (Tl l * 1).coeff s := coeff_mul_eq_of_coeff_eq_lt hEl_Hl hs
          _ = (Tl l).coeff s := by rw [mul_one]
          _ = iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ) := by
              dsimp only [Tl]
              rw [Polynomial.finsetSum_coeff]
              simp only [Polynomial.coeff_C_mul_X_pow]
              rw [Finset.sum_eq_single s]
              · simp
              · intro b _ hne; exact if_neg (Ne.symm hne)
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hs))
      · intro u hu hul
        
        have hl_mem : l ∈ (Finset.Icc 1 h).erase u := Finset.mem_erase.mpr ⟨hul.symm, hl⟩
        have hEl_u : El u = (X - C (l : ℂ)) ^ S *
            ∏ v ∈ ((Finset.Icc 1 h).erase u).erase l, (X - C (v : ℂ)) ^ S :=
          (Finset.mul_prod_erase ((Finset.Icc 1 h).erase u)
            (fun v : ℕ => (X - C (v : ℂ)) ^ S) hl_mem).symm
        rw [hEl_u, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp]
        have hsub : (X - C (l : ℂ)).comp (X + C (l : ℂ)) = X := by
          simp [Polynomial.sub_comp, Polynomial.X_comp]
        rw [hsub, mul_assoc, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      · intro hnot; exact False.elim (hnot hl)
    rw [htaylor_Q]
    have hfac_ne : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
    field_simp [hfac_ne]
  
  have hdiff_sub : Differentiable ℂ (fun z => f z - Q.eval z) :=
    hf.sub (fun z => (hasDerivAt_eval_poly Q z).differentiableAt)
  let I : Finset ℂ := (Finset.Icc 1 h).image (fun u : ℕ => (u : ℂ))
  have hE_eq_prod : ∀ z : ℂ, E.eval z = ∏ a ∈ I, (z - a) ^ S := by
    intro z
    dsimp only [E, I]
    rw [Polynomial.eval_prod, Finset.prod_image (fun x _ y _ hxy => Nat.cast_injective hxy)]
    simp [Polynomial.eval_pow, Polynomial.eval_sub]
  have hvan_I : ∀ a ∈ I, ∀ s < S, iteratedDeriv s (fun z => f z - Q.eval z) a = 0 := by
    intro a ha s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
    exact hQ_van l hl s hs
  obtain ⟨q, hq_diff, hq_eq⟩ := exists_entire_mul_prod_pow_eq I S hdiff_sub hvan_I
  have hq_E : ∀ z, f z - Q.eval z = E.eval z * q z := fun z => by
    rw [hE_eq_prod z]; exact hq_eq z
  
  have hEl'_norm : ‖E.eval (l' : ℂ)‖ = (((l' - 1).descFactorial h : ℕ) : ℝ) ^ S := by
    dsimp only [E]
    rw [Polynomial.eval_prod, norm_prod]
    have h1 : ∏ u ∈ Finset.Icc 1 h, ‖((X - C (u : ℂ)) ^ S).eval (l' : ℂ)‖ =
        (∏ u ∈ Finset.Icc 1 h, ((l' - u : ℕ) : ℝ)) ^ S := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro u hu
      have hul' : u ≤ l' := le_trans (Finset.mem_Icc.mp hu).2 (le_of_lt hl'lo)
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        norm_pow]
      congr 1
      rw [← Nat.cast_sub hul', Complex.norm_natCast]
    rw [h1, ← Nat.cast_prod, prod_Icc_sub_eq_descFactorial hl'lo]
  have hEl'_upper : ‖E.eval (l' : ℂ)‖ ≤ (2 * (h : ℝ)) ^ (h * S) := by
    dsimp only [E]
    rw [Polynomial.eval_prod, norm_prod]
    calc ∏ u ∈ Finset.Icc 1 h, ‖((X - C (u : ℂ)) ^ S).eval (l' : ℂ)‖
        ≤ ∏ _u ∈ Finset.Icc 1 h, (2 * (h : ℝ)) ^ S := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro u hu
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          have hul' : u ≤ l' := le_trans (Finset.mem_Icc.mp hu).2 (le_of_lt hl'lo)
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            norm_pow]
          apply pow_le_pow_left₀ (norm_nonneg _)
          rw [← Nat.cast_sub hul', Complex.norm_natCast]
          have hle : l' - u ≤ 2 * h := by omega
          exact_mod_cast hle
      _ = (2 * (h : ℝ)) ^ (h * S) := by
          rw [Finset.prod_const, Nat.card_Icc, show h + 1 - 1 = h by omega, ← pow_mul, mul_comm S h]
  have hEw_lower : ∀ w : ℂ, ‖w‖ = R → (31 * (h : ℝ)) ^ (h * S) ≤ ‖E.eval w‖ := by
    intro w hw
    dsimp only [E]
    rw [Polynomial.eval_prod, norm_prod]
    have hconst : (31 * (h : ℝ)) ^ (h * S) = ∏ _u ∈ Finset.Icc 1 h, (31 * (h : ℝ)) ^ S := by
      rw [Finset.prod_const, Nat.card_Icc, show h + 1 - 1 = h by omega, ← pow_mul, mul_comm h S]
    rw [hconst]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    have huh : u ≤ h := (Finset.mem_Icc.mp hu).2
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      norm_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hrev := norm_sub_norm_le w (u : ℂ)
    rw [hw, Complex.norm_natCast] at hrev
    have huR : (u : ℝ) ≤ (h : ℝ) := by exact_mod_cast huh
    dsimp only [R] at hrev
    linarith
  have hQ_eval_l' : ‖Q.eval (l' : ℂ)‖ ≤
      2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ l ∈ Finset.Icc 1 h, ‖(El l * (Gl l).comp (X - C (l : ℂ))).eval (l' : ℂ)‖
        ≤ ∑ _l ∈ Finset.Icc 1 h,
            2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
          apply Finset.sum_le_sum
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlh : l ≤ h := (Finset.mem_Icc.mp hl).2
          rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, norm_mul]
          
          have hEl_le : ‖(El l).eval (l' : ℂ)‖ ≤ ‖E.eval (l' : ℂ)‖ := by
            rw [hE_split l hl, Polynomial.eval_mul, norm_mul]
            have hge1 : (1 : ℝ) ≤ ‖((X - C (l : ℂ)) ^ S).eval (l' : ℂ)‖ := by
              simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, norm_pow]
              apply one_le_pow₀
              rw [← Nat.cast_sub (le_of_lt (lt_of_le_of_lt hlh hl'lo)), Complex.norm_natCast]
              have : 1 ≤ l' - l := by omega
              exact_mod_cast this
            have h1mul := mul_le_mul_of_nonneg_right hge1 (norm_nonneg ((El l).eval (l' : ℂ)))
            rwa [one_mul] at h1mul
          
          have hGl_val : ‖(Gl l).eval ((l' : ℂ) - (l : ℂ))‖ ≤
              (S : ℝ) * ((2 * (h : ℝ)) ^ S) *
              (((2 : ℝ) ^ (h * S + 1)) * eps /
                ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
            dsimp only [Gl, truncPoly]
            rw [Polynomial.eval_finsetSum]
            refine le_trans (norm_sum_le _ _) ?_
            calc ∑ k ∈ Finset.range S, ‖(C ((Tl l * Hl l).coeff k) * X ^ k).eval ((l' : ℂ) - (l : ℂ))‖
                ≤ ∑ _k ∈ Finset.range S, ((2 * (h : ℝ)) ^ S) *
                    (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  have hkS : k < S := Finset.mem_range.mp hk
                  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                    Polynomial.eval_X, norm_mul, norm_pow]
                  have hc : ‖(Tl l * Hl l).coeff k‖ ≤
                      ((2 : ℝ) ^ (h * S + 1)) * eps /
                        ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
                    have heq : (Tl l * Hl l).coeff k = (Gl l).coeff k := by
                      rw [coeff_truncPoly, if_pos hkS]
                    rw [heq]; exact hGl_coeff l hl k hkS
                  have hpow : ‖(l' : ℂ) - (l : ℂ)‖ ^ k ≤ (2 * (h : ℝ)) ^ S := by
                    have hnorm : ‖(l' : ℂ) - (l : ℂ)‖ ≤ 2 * (h : ℝ) := by
                      rw [← Nat.cast_sub (le_of_lt (lt_of_le_of_lt hlh hl'lo)), Complex.norm_natCast]
                      have : l' - l ≤ 2 * h := by omega
                      exact_mod_cast this
                    have h2h1 : (1 : ℝ) ≤ 2 * (h : ℝ) := by
                      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                      linarith
                    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm k)
                      (pow_le_pow_right₀ h2h1 (le_of_lt hkS))
                  rw [mul_comm]
                  exact mul_le_mul hpow hc (norm_nonneg _) (by positivity)
              _ = (S : ℝ) * ((2 * (h : ℝ)) ^ S) *
                    (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          calc ‖(El l).eval (l' : ℂ)‖ * ‖(Gl l).eval ((l' : ℂ) - (l : ℂ))‖
              ≤ ‖E.eval (l' : ℂ)‖ * ((S : ℝ) * ((2 * (h : ℝ)) ^ S) *
                  (((2 : ℝ) ^ (h * S + 1)) * eps /
                    ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
                mul_le_mul hEl_le hGl_val (norm_nonneg _) (norm_nonneg _)
            _ = (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                  (((l' - 1).descFactorial h : ℝ) /
                    (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ)) ^ S * eps := by
                rw [hEl'_norm, div_pow]; ring
            _ ≤ (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                  ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                have hrat := factorial_ratio_le hl1 hlh hl'lo hl'hi
                have hpow := pow_le_pow_left₀ (by positivity) hrat S
                gcongr
            _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                have hsplit : ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S =
                    (h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S) := by rw [mul_pow, ← pow_mul]
                have h16 : (2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S) = (16 : ℝ) ^ (h * S) := by
                  rw [← pow_add, show h * S + 3 * h * S = 4 * (h * S) by ring, pow_mul]
                  norm_num
                have h2h : (2 * (h : ℝ)) ^ S * (h : ℝ) ^ S = (2 * (h : ℝ) ^ 2) ^ S := by
                  rw [← mul_pow]; congr 1; ring
                rw [hsplit, pow_succ]
                calc (S : ℝ) * (2 * (h : ℝ)) ^ S * ((2 : ℝ) ^ (h * S) * 2) *
                      ((h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S)) * eps
                    = 2 * (S : ℝ) * ((2 * (h : ℝ)) ^ S * (h : ℝ) ^ S) *
                        ((2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S)) * eps := by ring
                  _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                        rw [h2h, h16]
      _ = 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
          rw [Finset.sum_const, Nat.card_Icc, show h + 1 - 1 = h by omega, nsmul_eq_mul]; ring
  
  have hq_circle : ∀ w : ℂ, ‖w‖ = R →
      ‖E.eval (l' : ℂ)‖ * ‖q w‖ ≤
        ((2 / 31 : ℝ) ^ (h * S)) * Mf +
        2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
    intro w hw
    have hEw_pos : 0 < ‖E.eval w‖ := lt_of_lt_of_le (by positivity) (hEw_lower w hw)
    have hEw_ne : E.eval w ≠ 0 := norm_pos_iff.mp hEw_pos
    have hqw : q w = f w / E.eval w - Q.eval w / E.eval w := by
      have h := hq_E w
      rw [← sub_div]
      exact eq_div_of_mul_eq hEw_ne (by rw [mul_comm]; exact h.symm)
    rw [hqw]
    have htri : ‖f w / E.eval w - Q.eval w / E.eval w‖ ≤
        ‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖ := by
      calc ‖f w / E.eval w - Q.eval w / E.eval w‖
          ≤ ‖f w / E.eval w‖ + ‖Q.eval w / E.eval w‖ := norm_sub_le _ _
        _ = ‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖ := by rw [norm_div]
    have hterm1 : ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖) ≤ ((2 / 31 : ℝ) ^ (h * S)) * Mf := by
      have hrat : ‖E.eval (l' : ℂ)‖ / ‖E.eval w‖ ≤ (2 / 31 : ℝ) ^ (h * S) := by
        rw [div_le_iff₀ hEw_pos]
        calc ‖E.eval (l' : ℂ)‖
            ≤ (2 * (h : ℝ)) ^ (h * S) := hEl'_upper
          _ = (2 / 31 : ℝ) ^ (h * S) * (31 * (h : ℝ)) ^ (h * S) := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (2 / 31 : ℝ) ^ (h * S) * ‖E.eval w‖ :=
              mul_le_mul_of_nonneg_left (hEw_lower w hw) (by positivity)
      calc ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖)
          = (‖E.eval (l' : ℂ)‖ / ‖E.eval w‖) * ‖f w‖ := by ring
        _ ≤ ((2 / 31 : ℝ) ^ (h * S)) * Mf :=
            mul_le_mul hrat (hcircle w hw) (norm_nonneg _) (by positivity)
    have hterm2 : ‖E.eval (l' : ℂ)‖ * ‖Q.eval w / E.eval w‖ ≤
        2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
      have hQdiv : Q.eval w / E.eval w =
          ∑ l ∈ Finset.Icc 1 h, (Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S := by
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, hE_split l hl, Polynomial.eval_mul]
        have hEl_ne : (El l).eval w ≠ 0 := by
          intro h0; rw [hE_split l hl, Polynomial.eval_mul, h0, mul_zero] at hEw_ne; exact hEw_ne rfl
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_comm ((El l).eval w), mul_div_mul_right _ _ hEl_ne]
      rw [hQdiv]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
      rw [Finset.mul_sum]
      calc ∑ l ∈ Finset.Icc 1 h, ‖E.eval (l' : ℂ)‖ * ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖
          ≤ ∑ _l ∈ Finset.Icc 1 h,
              2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
            apply Finset.sum_le_sum
            intro l hl
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            have hlh : l ≤ h := (Finset.mem_Icc.mp hl).2
            have hwl : (1 : ℝ) ≤ ‖w - (l : ℂ)‖ := by
              have hrev := norm_sub_norm_le w (l : ℂ)
              rw [hw, Complex.norm_natCast] at hrev
              have hlR : (l : ℝ) ≤ (h : ℝ) := by exact_mod_cast hlh
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              dsimp only [R] at hrev; linarith
            have hGl_div : ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖ ≤
                (S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
              rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hwl) S)]
              dsimp only [Gl, truncPoly]
              rw [Polynomial.eval_finsetSum]
              refine le_trans (norm_sum_le _ _) ?_
              calc ∑ k ∈ Finset.range S, ‖(C ((Tl l * Hl l).coeff k) * X ^ k).eval (w - (l : ℂ))‖
                  ≤ ∑ _k ∈ Finset.range S,
                      (((2 : ℝ) ^ (h * S + 1)) * eps /
                        ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) *
                      ‖w - (l : ℂ)‖ ^ S := by
                    apply Finset.sum_le_sum
                    intro k hk
                    have hkS : k < S := Finset.mem_range.mp hk
                    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                      Polynomial.eval_X, norm_mul, norm_pow]
                    have hc : ‖(Tl l * Hl l).coeff k‖ ≤
                        ((2 : ℝ) ^ (h * S + 1)) * eps /
                          ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
                      have heq : (Tl l * Hl l).coeff k = (Gl l).coeff k := by
                        rw [coeff_truncPoly, if_pos hkS]
                      rw [heq]; exact hGl_coeff l hl k hkS
                    exact mul_le_mul hc (pow_le_pow_right₀ hwl (le_of_lt hkS))
                      (pow_nonneg (norm_nonneg _) k) (by positivity)
                _ = (S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) *
                    ‖w - (l : ℂ)‖ ^ S := by
                    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            have h2hS : (1 : ℝ) ≤ (2 * (h : ℝ)) ^ S := by
              apply one_le_pow₀
              have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              linarith
            calc ‖E.eval (l' : ℂ)‖ * ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖
                ≤ ‖E.eval (l' : ℂ)‖ * ((S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                    ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
                  mul_le_mul_of_nonneg_left hGl_div (norm_nonneg _)
              _ = (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                    (((l' - 1).descFactorial h : ℝ) /
                      (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ)) ^ S * eps := by
                  rw [hEl'_norm, div_pow]; ring
              _ ≤ (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                    ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                  have hrat := factorial_ratio_le hl1 hlh hl'lo hl'hi
                  have hpow := pow_le_pow_left₀ (by positivity) hrat S
                  gcongr
              _ ≤ (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                    ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                  have hnn : 0 ≤ (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                      ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by positivity
                  calc (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) * ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps
                      = 1 * ((S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                          ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps) := (one_mul _).symm
                    _ ≤ (2 * (h : ℝ)) ^ S * ((S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                          ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps) :=
                        mul_le_mul_of_nonneg_right h2hS hnn
                    _ = _ := by ring
              _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                  have hsplit : ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S =
                      (h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S) := by rw [mul_pow, ← pow_mul]
                  have h16 : (2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S) = (16 : ℝ) ^ (h * S) := by
                    rw [← pow_add, show h * S + 3 * h * S = 4 * (h * S) by ring, pow_mul]
                    norm_num
                  have h2h : (2 * (h : ℝ)) ^ S * (h : ℝ) ^ S = (2 * (h : ℝ) ^ 2) ^ S := by
                    rw [← mul_pow]; congr 1; ring
                  rw [hsplit, pow_succ]
                  calc (S : ℝ) * (2 * (h : ℝ)) ^ S * ((2 : ℝ) ^ (h * S) * 2) *
                        ((h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S)) * eps
                      = 2 * (S : ℝ) * ((2 * (h : ℝ)) ^ S * (h : ℝ) ^ S) *
                          ((2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S)) * eps := by ring
                    _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                          rw [h2h, h16]
        _ = 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
            rw [Finset.sum_const, Nat.card_Icc, show h + 1 - 1 = h by omega, nsmul_eq_mul]; ring
    calc ‖E.eval (l' : ℂ)‖ * ‖f w / E.eval w - Q.eval w / E.eval w‖
        ≤ ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖) + ‖E.eval (l' : ℂ)‖ * ‖Q.eval w / E.eval w‖ :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  
  set Bnd : ℝ := ((2 / 31 : ℝ) ^ (h * S)) * Mf +
      2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps
  have hmax : ‖E.eval (l' : ℂ) * q (l' : ℂ)‖ ≤ Bnd := by
    have hdiff_mul : DiffContOnCl ℂ (fun w => E.eval (l' : ℂ) * q w) (Metric.ball (0 : ℂ) R) :=
      ((differentiable_const _).mul hq_diff).diffContOnCl
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖E.eval (l' : ℂ) * q w‖ ≤ Bnd := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hRpos.ne', Metric.mem_sphere, dist_zero_right] at hw
      rw [norm_mul]
      exact hq_circle w hw
    have hmem : (l' : ℂ) ∈ closure (Metric.ball (0 : ℂ) R) := by
      rw [closure_ball (0 : ℂ) hRpos.ne', Metric.mem_closedBall, dist_zero_right,
        Complex.norm_natCast]
      have : (l' : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hl'hi
      dsimp only [R]; linarith
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_mul hfront hmem
  have hfl' : f (l' : ℂ) = Q.eval (l' : ℂ) + E.eval (l' : ℂ) * q (l' : ℂ) := by
    have h := hq_E (l' : ℂ); linear_combination h
  rw [hfl']
  calc ‖Q.eval (l' : ℂ) + E.eval (l' : ℂ) * q (l' : ℂ)‖
      ≤ ‖Q.eval (l' : ℂ)‖ + ‖E.eval (l' : ℂ) * q (l' : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps + Bnd :=
        add_le_add hQ_eval_l' hmax
    _ = ((2 / 31 : ℝ) ^ (h * S)) * Mf +
        4 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
        dsimp only [Bnd]; ring

def shiftAction (P : Polynomial ℚ) (u : ℕ → ℚ) (s : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u (s + j)

lemma shiftAction_eq_sum_of_natDegree_le {P : Polynomial ℚ} {N : ℕ} (hN : P.natDegree ≤ N)
    (u : ℕ → ℚ) (s : ℕ) :
    shiftAction P u s = ∑ j ∈ Finset.range (N + 1), P.coeff j * u (s + j) := by
  unfold shiftAction
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma shiftAction_zero_seq (P : Polynomial ℚ) : shiftAction P (fun _ => 0) = fun _ => 0 := by
  funext s; simp [shiftAction]

lemma shiftAction_sum {ι : Type*} (I : Finset ι) (P : Polynomial ℚ) (f : ι → ℕ → ℚ) (s : ℕ) :
    shiftAction P (fun t => ∑ i ∈ I, f i t) s = ∑ i ∈ I, shiftAction P (f i) s := by
  unfold shiftAction
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma shiftAction_X_sub_C (a : ℚ) (u : ℕ → ℚ) (s : ℕ) :
    shiftAction (X - C a) u s = u (s + 1) - a * u s := by
  rw [shiftAction_eq_sum_of_natDegree_le (show (X - C a).natDegree ≤ 1 by
    rw [Polynomial.natDegree_X_sub_C])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, add_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, one_mul]
  ring

lemma shiftAction_mul (P R : Polynomial ℚ) (u : ℕ → ℚ) :
    shiftAction (P * R) u = shiftAction P (shiftAction R u) := by
  induction R using Polynomial.induction_on' with
  | add R₁ R₂ ih₁ ih₂ =>
    funext s
    have hdeg1 : (P * (R₁ + R₂)).natDegree ≤ P.natDegree + max R₁.natDegree R₂.natDegree :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left (Polynomial.natDegree_add_le _ _) _)
    have hadd_act : ∀ v, shiftAction (R₁ + R₂) v = fun t => shiftAction R₁ v t + shiftAction R₂ v t := by
      intro v; funext t
      set M := max R₁.natDegree R₂.natDegree
      rw [shiftAction_eq_sum_of_natDegree_le (le_trans (Polynomial.natDegree_add_le _ _) le_rfl),
        shiftAction_eq_sum_of_natDegree_le (le_max_left R₁.natDegree R₂.natDegree),
        shiftAction_eq_sum_of_natDegree_le (le_max_right R₁.natDegree R₂.natDegree)]
      simp_rw [Polynomial.coeff_add, add_mul]
      exact Finset.sum_add_distrib
    rw [mul_add, hadd_act]
    have hP_add : shiftAction (P * R₁ + P * R₂) u s =
        shiftAction (P * R₁) u s + shiftAction (P * R₂) u s := by
      set M := max (P * R₁).natDegree (P * R₂).natDegree
      rw [shiftAction_eq_sum_of_natDegree_le (le_trans (Polynomial.natDegree_add_le _ _) le_rfl),
        shiftAction_eq_sum_of_natDegree_le (le_max_left _ _),
        shiftAction_eq_sum_of_natDegree_le (le_max_right _ _)]
      simp_rw [Polynomial.coeff_add, add_mul]
      exact Finset.sum_add_distrib
    rw [hP_add, ih₁, ih₂]
    unfold shiftAction
    simp_rw [mul_add]
    exact (Finset.sum_add_distrib).symm
  | monomial n a =>
    funext s
    have hR : shiftAction (Polynomial.monomial n a) u = fun t => a * u (t + n) := by
      funext t
      rw [shiftAction_eq_sum_of_natDegree_le (Polynomial.natDegree_monomial_le a)]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_monomial, if_neg hne.symm, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    rw [hR]
    have hdeg : (P * Polynomial.monomial n a).natDegree ≤ P.natDegree + n :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left (Polynomial.natDegree_monomial_le a) _)
    rw [shiftAction_eq_sum_of_natDegree_le hdeg]
    have hmul_mon : ∀ j, (P * Polynomial.monomial n a).coeff j =
        if n ≤ j then P.coeff (j - n) * a else 0 := by
      intro j
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm P (C a), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      split_ifs <;> ring
    simp_rw [hmul_mon, ite_mul, zero_mul]
    unfold shiftAction
    calc ∑ j ∈ Finset.range (P.natDegree + n + 1), (if n ≤ j then P.coeff (j - n) * a * u (s + j) else 0)
        = ∑ j ∈ Finset.Ico n (P.natDegree + n + 1), P.coeff (j - n) * a * u (s + j) := by
          rw [← Finset.sum_filter]
          have hflt : (Finset.range (P.natDegree + n + 1)).filter (fun j => n ≤ j) =
              Finset.Ico n (P.natDegree + n + 1) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hflt]
      _ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (a * u (s + j + n)) := by
          refine Finset.sum_bij (fun j _ => j - n) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro b hb; refine ⟨b + n, ?_, by omega⟩
            simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            have hadd : s + j = s + (j - n) + n := by omega
            rw [hadd]; ring

lemma natDegree_comp_X_add_one_sub_lt {Q : Polynomial ℚ} (hQ : 0 < Q.natDegree) :
    (Q.comp (X + 1) - Q).natDegree < Q.natDegree := by
  have hdeg_comp : (Q.comp (X + 1)).natDegree = Q.natDegree := by
    rw [Polynomial.natDegree_comp]
    have : (X + 1 : Polynomial ℚ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_add_C (1 : ℚ)
    rw [this, mul_one]
  have hlc_comp : (Q.comp (X + 1)).leadingCoeff = Q.leadingCoeff := by
    have hmon : (X + 1 : Polynomial ℚ).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ℚ)
    rw [Polynomial.leadingCoeff_comp (by
      have : (X + 1 : Polynomial ℚ).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_add_C (1 : ℚ)
      omega)]
    simp [hmon.leadingCoeff]
  have hle : (Q.comp (X + 1) - Q).natDegree ≤ Q.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le (show Q.natDegree ≤ m by omega) with rfl | hgt
    · have h1 : (Q.comp (X + 1)).coeff Q.natDegree = (Q.comp (X + 1)).leadingCoeff := by
        rw [← hdeg_comp, Polynomial.coeff_natDegree]
      rw [h1, hlc_comp, Polynomial.coeff_natDegree, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q.comp (X + 1)).natDegree < m),
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  omega

lemma shiftAction_pow_X_sub_C_eval_mul_pow (ω : ℚ) (d : ℕ) :
    ∀ Q : Polynomial ℚ, Q.natDegree ≤ d →
      shiftAction ((X - C ω) ^ (d + 1)) (fun s : ℕ => Q.eval (s : ℚ) * ω ^ s) = fun _ => 0 := by
  induction d with
  | zero =>
    intro Q hQ
    funext s
    rw [pow_one, shiftAction_X_sub_C]
    have hconst : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    rw [hconst]
    simp [pow_succ]; ring
  | succ d ih =>
    intro Q hQ
    rw [pow_succ, shiftAction_mul]
    have hstep : shiftAction (X - C ω) (fun s : ℕ => Q.eval (s : ℚ) * ω ^ s) =
        fun s : ℕ => (C ω * (Q.comp (X + 1) - Q)).eval (s : ℚ) * ω ^ s := by
      funext s
      rw [shiftAction_X_sub_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep]
    by_cases hQ0 : Q.natDegree = 0
    · have hconst : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
      have hzero : C ω * (Q.comp (X + 1) - Q) = 0 := by rw [hconst]; simp
      rw [hzero]
      simp only [Polynomial.eval_zero, zero_mul]
      exact shiftAction_zero_seq _
    · have hlt : (C ω * (Q.comp (X + 1) - Q)).natDegree ≤ d := by
        refine le_trans (Polynomial.natDegree_C_mul_le ω _) ?_
        have := natDegree_comp_X_add_one_sub_lt (Nat.pos_of_ne_zero hQ0)
        omega
      exact ih _ hlt

lemma exp_poly_zero_of_zero_on_Icc {ι : Type*} [Fintype ι]
    (ω : ι → ℕ) (hω_inj : Function.Injective ω) (hω_pos : ∀ i, 0 < ω i)
    (L₀ : ℕ) (Q : ι → Polynomial ℚ) (hdeg : ∀ i, (Q i).natDegree ≤ L₀)
    (hvan : ∀ s ∈ Finset.Icc 1 ((L₀ + 1) * Fintype.card ι),
      ∑ i : ι, (Q i).eval (s : ℚ) * (ω i : ℚ) ^ s = 0) :
    ∀ i, Q i = 0 := by
  classical
  set u : ℕ → ℚ := fun s => ∑ i : ι, (Q i).eval (s : ℚ) * (ω i : ℚ) ^ s
  set χ : Polynomial ℚ := ∏ i : ι, (X - C (ω i : ℚ)) ^ (L₀ + 1)
  have hχ_monic : χ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _
  set D := (L₀ + 1) * Fintype.card ι
  have hχ_deg : χ.natDegree = D := by
    dsimp only [χ, D]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    ring
  have hχ_kill : ∀ s, shiftAction χ u s = 0 := by
    intro s
    dsimp only [u]
    rw [shiftAction_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hsplit : χ = (∏ j ∈ Finset.univ.erase i, (X - C (ω j : ℚ)) ^ (L₀ + 1)) *
        (X - C (ω i : ℚ)) ^ (L₀ + 1) := by
      dsimp only [χ]
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun j => (X - C (ω j : ℚ)) ^ (L₀ + 1))
        (Finset.mem_univ i)).symm
    rw [hsplit, shiftAction_mul, shiftAction_pow_X_sub_C_eval_mul_pow _ L₀ (Q i) (hdeg i),
      shiftAction_zero_seq]
  
  have hall_zero : ∀ s, 1 ≤ s → u s = 0 := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases hle : s ≤ D
      · exact hvan s (Finset.mem_Icc.mpr ⟨hs, hle⟩)
      · set t := s - D
        have ht1 : 1 ≤ t := by omega
        have htd : t + D = s := by omega
        have hkill := hχ_kill t
        unfold shiftAction at hkill
        rw [hχ_deg, Finset.sum_range_succ, ← hχ_deg, hχ_monic.coeff_natDegree, one_mul,
          hχ_deg, htd] at hkill
        have hsum0 : ∑ j ∈ Finset.range D, χ.coeff j * u (t + j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjD : j < D := Finset.mem_range.mp hj
          rw [ih (t + j) (by omega) (by omega), mul_zero]
        rw [hsum0, zero_add] at hkill
        exact hkill
  
  by_contra hnot
  push Not at hnot
  set S := Finset.univ.filter (fun i : ι => Q i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨imax, himaxS, himax_ge⟩ := Finset.exists_max_image S ω hSne
  have hQmax_ne : Q imax ≠ 0 := (Finset.mem_filter.mp himaxS).2
  have hωmax_pos : (0 : ℝ) < (ω imax : ℝ) := by exact_mod_cast hω_pos imax
  
  have heval_cast : ∀ (P : Polynomial ℚ) (s : ℕ),
      (P.map (algebraMap ℚ ℝ)).eval (s : ℝ) = Rat.cast (P.eval (s : ℚ)) := by
    intro P s
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Rat.cast_sum]
    have hdeg : (P.map (algebraMap ℚ ℝ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective P
    rw [hdeg]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_map, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    rfl
  have hreal_eq : ∀ s : ℕ, 1 ≤ s →
      ((Q imax).map (algebraMap ℚ ℝ)).eval (s : ℝ) +
      ∑ i ∈ S.erase imax,
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s = 0 := by
    intro s hs
    have hu0 : (u s : ℝ) = 0 := by rw [hall_zero s hs, Rat.cast_zero]
    have hdiv0 : (u s : ℝ) / (ω imax : ℝ) ^ s = 0 := by rw [hu0, zero_div]
    rw [← hdiv0]
    dsimp only [u]
    rw [Rat.cast_sum, Finset.sum_div]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.add_sum_erase _ _ himaxS]
      congr 1
      · rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
          heval_cast, mul_div_cancel_right₀ _ (pow_ne_zero s hωmax_pos.ne')]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
          heval_cast, mul_div_assoc, ← div_pow]
    · intro i _ hi
      have hQ0 : Q i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hQ0]
  
  have htail_zero : Tendsto (fun s : ℕ =>
      ∑ i ∈ S.erase imax,
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s)
      atTop (nhds 0) := by
    have hterm : ∀ i ∈ S.erase imax, Tendsto (fun s : ℕ =>
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s)
        atTop (nhds 0) := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hine : i ≠ imax := Finset.ne_of_mem_erase hi
      have hlt_nat : ω i < ω imax :=
        lt_of_le_of_ne (himax_ge i hiS) (fun h => hine (hω_inj h))
      set r : ℝ := (ω i : ℝ) / (ω imax : ℝ)
      have hr0 : 0 < r := div_pos (by exact_mod_cast hω_pos i) hωmax_pos
      have hr1 : r < 1 := (div_lt_one hωmax_pos).mpr (by exact_mod_cast hlt_nat)
      have hlogr : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
      set P : Polynomial ℝ := (Q i).map (algebraMap ℚ ℝ)
      have hpow_lim : ∀ j : ℕ, Tendsto (fun s : ℕ => (s : ℝ) ^ j * r ^ s) atTop (nhds 0) := by
        intro j
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
          (tendsto_id.const_mul_atTop hlogr)
        have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul ((-Real.log r) ^ j)⁻¹
        simp only [mul_zero] at h2
        refine h2.congr (fun s => ?_)
        dsimp only [Function.comp_apply, id_eq]
        have hr_pow : r ^ s = Real.exp (-((-Real.log r) * (s : ℝ))) := by
          rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
        rw [hr_pow]
        have hne : (-Real.log r) ^ j ≠ 0 := pow_ne_zero j hlogr.ne'
        rw [mul_pow]; field_simp [hne]
      have hsum_lim : Tendsto (fun s : ℕ =>
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((s : ℝ) ^ j * r ^ s))
          atTop (nhds 0) := by
        have h := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ =>
          by simpa using (hpow_lim j).const_mul (P.coeff j)
        simpa [Finset.sum_const_zero] using h
      refine hsum_lim.congr (fun s => ?_)
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    simpa [Finset.sum_const_zero] using tendsto_finsetSum (S.erase imax) hterm
  
  set Pmax : Polynomial ℝ := (Q imax).map (algebraMap ℚ ℝ)
  have hPmax_ne : Pmax ≠ 0 := by
    intro h0
    apply hQmax_ne
    exact Polynomial.map_injective (algebraMap ℚ ℝ) Rat.cast_injective
      (by rw [Polynomial.map_zero]; exact h0)
  have hlc_pos : 0 < |Pmax.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPmax_ne)
  have hlead_lim : Tendsto (fun s : ℕ => Pmax.eval (s : ℝ) / (s : ℝ) ^ Pmax.natDegree)
      atTop (nhds Pmax.leadingCoeff) := by
    set d := Pmax.natDegree
    have hrew : ∀ᶠ s : ℕ in atTop,
        Pmax.eval (s : ℝ) / (s : ℝ) ^ d =
          Pmax.leadingCoeff + ∑ j ∈ Finset.range d, Pmax.coeff j * ((s : ℝ) ^ (d - j))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, Finset.sum_div]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero d hs0), add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjd : j < d := Finset.mem_range.mp hj
      rw [mul_div_assoc]
      have hpow : (s : ℝ) ^ d = (s : ℝ) ^ j * (s : ℝ) ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjd.le]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero j hs0), one_div]
    rw [tendsto_congr' hrew]
    have hsum0 : Tendsto (fun s : ℕ =>
        ∑ j ∈ Finset.range d, Pmax.coeff j * ((s : ℝ) ^ (d - j))⁻¹) atTop (nhds 0) := by
      have h := tendsto_finsetSum (Finset.range d) fun j hj => by
        have hjd : 0 < d - j := by have := Finset.mem_range.mp hj; omega
        have h1 : Tendsto (fun s : ℕ => ((s : ℝ) ^ (d - j))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop hjd.ne').comp tendsto_natCast_atTop_atTop)
        simpa using h1.const_mul (Pmax.coeff j)
      simpa [Finset.sum_const_zero] using h
    simpa using hsum0.const_add Pmax.leadingCoeff
  have hev_lead : ∀ᶠ s : ℕ in atTop, |Pmax.leadingCoeff| / 2 < |Pmax.eval (s : ℝ)| := by
    have h1 := ((tendsto_order.mp hlead_lim.abs).1 (|Pmax.leadingCoeff| / 2) (by linarith))
    filter_upwards [h1, eventually_ge_atTop 1] with s hs h1s
    have hpow1 : (1 : ℝ) ≤ (s : ℝ) ^ Pmax.natDegree :=
      one_le_pow₀ (by exact_mod_cast h1s)
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hpow1), lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hpow1)] at hs
    nlinarith
  have hev_tail : ∀ᶠ s : ℕ in atTop,
      |∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
        ((ω i : ℝ) / (ω imax : ℝ)) ^ s| < |Pmax.leadingCoeff| / 2 :=
    (tendsto_order.mp htail_zero.abs).2 (|Pmax.leadingCoeff| / 2) (by linarith)
  have hev_all := hev_lead.and (hev_tail.and (eventually_ge_atTop 1))
  obtain ⟨s, hs_lead, hs_tail, hs1⟩ := hev_all.exists
  have heq := hreal_eq s hs1
  have habs_eq : |Pmax.eval (s : ℝ)| =
      |∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
        ((ω i : ℝ) / (ω imax : ℝ)) ^ s| := by
    have hneg : Pmax.eval (s : ℝ) =
        -(∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
          ((ω i : ℝ) / (ω imax : ℝ)) ^ s) := eq_neg_of_add_eq_zero_left heq
    rw [hneg, abs_neg]
  linarith

abbrev Idx (L₀ L m : ℕ) := Fin (L₀ + 1) × (Fin (m + 1) → Fin (L + 1))

def betaRat {m : ℕ} (b : Fin (m + 1) → ℤ) (r : Fin m) : ℚ :=
  -(b (Fin.castSucc r) : ℚ) / (b (Fin.last m) : ℚ)

def gammaRat {L₀ L m : ℕ} (b : Fin (m + 1) → ℤ) (idx : Idx L₀ L m) (r : Fin m) : ℚ :=
  ((idx.2 (Fin.castSucc r)).val : ℚ) + ((idx.2 (Fin.last m)).val : ℚ) * betaRat b r

def gammaInt {L₀ L m : ℕ} (b : Fin (m + 1) → ℤ) (idx : Idx L₀ L m) (r : Fin m) : ℤ :=
  b (Fin.last m) * ((idx.2 (Fin.castSucc r)).val : ℤ) -
    b (Fin.castSucc r) * ((idx.2 (Fin.last m)).val : ℤ)

lemma bn_mul_gammaRat {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (idx : Idx L₀ L m) (r : Fin m) :
    (b (Fin.last m) : ℚ) * gammaRat b idx r = (gammaInt b idx r : ℚ) := by
  unfold gammaRat betaRat gammaInt
  have hbnQ : (b (Fin.last m) : ℚ) ≠ 0 := by exact_mod_cast hbn
  push_cast
  field_simp [hbnQ]
  ring

lemma abs_betaRat_le_one {m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (r : Fin m) :
    |(betaRat b r : ℝ)| ≤ 1 := by
  unfold betaRat
  push_cast
  have hbnR : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
  rw [abs_div, abs_neg, abs_of_pos hbnR, div_le_one hbnR]
  have h1 := hble (Fin.castSucc r)
  exact_mod_cast h1

lemma abs_gammaRat_le {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (idx : Idx L₀ L m) (r : Fin m) :
    |(gammaRat b idx r : ℝ)| ≤ 2 * (L : ℝ) := by
  unfold gammaRat
  push_cast
  have h1 : ((idx.2 (Fin.castSucc r)).val : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (idx.2 (Fin.castSucc r)).isLt
  have h2 : ((idx.2 (Fin.last m)).val : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (idx.2 (Fin.last m)).isLt
  have hβ := abs_betaRat_le_one hbn hble r
  calc |((idx.2 (Fin.castSucc r)).val : ℝ) + ((idx.2 (Fin.last m)).val : ℝ) * (betaRat b r : ℝ)|
      ≤ |((idx.2 (Fin.castSucc r)).val : ℝ)| + |((idx.2 (Fin.last m)).val : ℝ) * (betaRat b r : ℝ)| :=
        abs_add_le _ _
    _ = ((idx.2 (Fin.castSucc r)).val : ℝ) + ((idx.2 (Fin.last m)).val : ℝ) * |(betaRat b r : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (L : ℝ) + (L : ℝ) * 1 := by
        have : ((idx.2 (Fin.last m)).val : ℝ) * |(betaRat b r : ℝ)| ≤ (L : ℝ) * 1 :=
          mul_le_mul h2 hβ (abs_nonneg _) (Nat.cast_nonneg _)
        linarith
    _ = 2 * (L : ℝ) := by ring

noncomputable def Psi {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ) : ℚ :=
  ∑ idx : Idx L₀ L m, (c idx : ℚ) *
    (Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
    (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
    (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s)

noncomputable def G {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (z : ℂ) : ℂ :=
  ∑ idx : Idx L₀ L m, (c idx : ℂ) *
    ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
    (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
    Complex.exp (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ))

lemma Psi_cleared_int {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ) :
    ∃ z : ℤ, (z : ℚ) =
      ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      Psi k p b c t s := by
  unfold Psi
  rw [Finset.mul_sum]
  have hterm : ∀ idx : Idx L₀ L m, ∃ z : ℤ,
      (z : ℚ) =
        ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
        ((c idx : ℚ) *
          (Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
          (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s)) := by
    intro idx
    obtain ⟨zF, hzF⟩ := lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int hk idx.1.val (t 0) s
    refine ⟨c idx * zF * (∏ r : Fin m, (gammaInt b idx r) ^ (t (Fin.succ r))) *
        (∏ i : Fin (m + 1), ((p i : ℤ) ^ (idx.2 i).val) ^ s), ?_⟩
    have hprod_gamma :
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) =
        ∏ r : Fin m, ((gammaInt b idx r : ℚ) ^ (t (Fin.succ r))) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      rw [← mul_pow, bn_mul_gammaRat hbn idx r]
    push_cast
    rw [hzF, ← hprod_gamma]
    ring
  choose f hf using hterm
  refine ⟨∑ idx : Idx L₀ L m, f idx, ?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun idx _ => hf idx

lemma Psi_lower_of_ne_zero {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ)
    (hne : Psi k p b c t s ≠ 0) :
    (((Nat.lcmUpto k : ℝ) ^ (t 0)) * ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))))⁻¹ ≤
      |(Psi k p b c t s : ℝ)| := by
  obtain ⟨z, hz⟩ := Psi_cleared_int hk p (ne_of_gt hbn) c t s
  have hden_pos : (0 : ℝ) < ((Nat.lcmUpto k : ℝ) ^ (t 0)) *
      ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))) := by
    have h1 : (0 : ℝ) < (Nat.lcmUpto k : ℝ) := by exact_mod_cast Nat.lcmUpto_pos k
    have h2 : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
    positivity
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz
    have hdenQ : ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) ≠ 0 := by
      have h1 : (Nat.lcmUpto k : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcmUpto_pos k).ne'
      have h2 : (b (Fin.last m) : ℚ) ≠ 0 := by exact_mod_cast hbn.ne'
      positivity
    exact hne ((mul_eq_zero.mp hz.symm).resolve_left hdenQ)
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast this
  have hcast : (z : ℝ) =
      (((Nat.lcmUpto k : ℝ) ^ (t 0)) * ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))) *
      (Psi k p b c t s : ℝ) := by
    have := congr_arg (Rat.cast (K := ℝ)) hz
    simpa using this
  rw [hcast, abs_mul, abs_of_pos hden_pos] at hz1
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  exact hz1

lemma G_differentiable {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) :
    Differentiable ℂ (G k p b c t) := by
  unfold G
  refine Differentiable.fun_sum fun idx _ => ?_
  have hpoly : Differentiable ℂ (fun z : ℂ =>
      ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z) :=
    fun z => (hasDerivAt_eval_poly _ z).differentiableAt
  have hexp : Differentiable ℂ (fun z : ℂ =>
      Complex.exp (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ))) :=
    (differentiable_id.mul_const _).cexp
  exact (((differentiable_const _).mul hpoly).mul (differentiable_const _)).mul hexp

lemma hasDerivAt_G {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (z : ℂ) :
    HasDerivAt (G k p b c t)
      (((t 0 + 1 : ℕ) : ℂ) * G k p b c (Function.update t 0 (t 0 + 1)) z +
        ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1)) z) z := by
  have hterm : ∀ idx : Idx L₀ L m,
      HasDerivAt
        (fun w => (c idx : ℂ) *
          ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval w *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          Complex.exp (w * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)))
        (((t 0 + 1 : ℕ) : ℂ) * ((c idx : ℂ) *
            ((Polynomial.hasseDeriv (t 0 + 1) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
            (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
            Complex.exp (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ))) +
          ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) * ((c idx : ℂ) *
            ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
            (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^ (Function.update t (Fin.succ r) (t (Fin.succ r) + 1) (Fin.succ r'))) *
            Complex.exp (z * ∑ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r') : ℝ) : ℂ))))
        z := by
    intro idx
    set P : Polynomial ℂ := (feldmanPoly k idx.1.val).map (algebraMap ℚ ℂ)
    set gam : ℂ := ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)
    set coef : ℂ := (c idx : ℂ) * (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r)))
    have hpoly : HasDerivAt (fun w => (Polynomial.hasseDeriv (t 0) P).eval w)
        (((t 0 + 1 : ℕ) : ℂ) * (Polynomial.hasseDeriv (t 0 + 1) P).eval z) z := by
      have h1 := hasDerivAt_eval_poly (Polynomial.hasseDeriv (t 0) P) z
      rw [derivative_hasseDeriv_eq, Polynomial.eval_smul, smul_eq_mul] at h1
      exact h1
    have hexp : HasDerivAt (fun w => Complex.exp (w * gam)) (gam * Complex.exp (z * gam)) z := by
      have h1 : HasDerivAt (fun w => w * gam) (1 * gam) z := (hasDerivAt_id z).mul_const gam
      rw [one_mul] at h1
      simpa [mul_comm] using h1.cexp
    have hmul := (hpoly.mul hexp).const_mul coef
    simp only [Pi.mul_apply] at hmul
    have hfun_eq : (fun w => coef * ((Polynomial.hasseDeriv (t 0) P).eval w * Complex.exp (w * gam))) =
        (fun w => (c idx : ℂ) *
          ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval w *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          Complex.exp (w * gam)) := by
      funext w; rw [hasseDeriv_map]; dsimp only [coef, P]; ring
    rw [hfun_eq] at hmul
    refine hmul.congr_deriv ?_
    rw [hasseDeriv_map, hasseDeriv_map]
    have hprod_upd : ∀ r : Fin m,
        (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^
          (Function.update t (Fin.succ r) (t (Fin.succ r) + 1) (Fin.succ r'))) =
        ((gammaRat b idx r : ℚ) : ℂ) *
          (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^ (t (Fin.succ r'))) := by
      intro r
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ (fun r' => ((gammaRat b idx r' : ℚ) : ℂ) ^ (t (Fin.succ r')))
          (Finset.mem_univ r)]
      simp only [Function.update_self, pow_succ']
      rw [mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro r' hr'
      have hne : Fin.succ r' ≠ Fin.succ r := Fin.succ_injective _ |>.ne (Finset.ne_of_mem_erase hr')
      rw [Function.update_of_ne hne]
    simp_rw [hprod_upd]
    dsimp only [coef, gam, P]
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun idx _ => hterm idx)
  refine hsum.congr_deriv ?_
  unfold G
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    have hupd0 : Function.update t 0 (t 0 + 1) 0 = t 0 + 1 := Function.update_self 0 _ t
    have hupds : ∀ r : Fin m, Function.update t 0 (t 0 + 1) (Fin.succ r) = t (Fin.succ r) :=
      fun r => Function.update_of_ne (Fin.succ_ne_zero r) _ t
    simp_rw [hupd0, hupds]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro idx _
    have hupd0 : Function.update t (Fin.succ r) (t (Fin.succ r) + 1) 0 = t 0 :=
      Function.update_of_ne (Fin.succ_ne_zero r).symm _ t
    simp_rw [hupd0]

lemma norm_iteratedDeriv_G_le {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ)
    (hp : ∀ i, 1 < p i) (b : Fin (m + 1) → ℤ) (c : Idx L₀ L m → ℤ)
    (s : ℕ) (t : Fin (m + 1) → ℕ) (z : ℂ) {Emax : ℝ} (hEmax : 0 ≤ Emax)
    (hG : ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) = (∑ i, t i) + s → ‖G k p b c u z‖ ≤ Emax) :
    ‖iteratedDeriv s (G k p b c t) z‖ ≤
      (((∑ i, t i) + s + 1 : ℕ) + ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) ^ s * Emax := by
  set αm : ℝ := ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)
  have hαm : 0 ≤ αm := Finset.sum_nonneg fun r _ =>
    Real.log_nonneg (by exact_mod_cast (hp (Fin.castSucc r)).le)
  induction s generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    exact hG t (by omega)
  | succ s ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (G k p b c t) =
        fun w => ((t 0 + 1 : ℕ) : ℂ) * G k p b c (Function.update t 0 (t 0 + 1)) w +
          ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
            G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1)) w := by
      funext w; exact (hasDerivAt_G k p b c t w).deriv
    rw [hderiv_eq]
    have hcd0 : ContDiffAt ℂ (s : ℕ) (fun w => ((t 0 + 1 : ℕ) : ℂ) * G k p b c (Function.update t 0 (t 0 + 1)) w) z :=
      ((differentiable_const _).mul (G_differentiable k p b c _)).contDiff.contDiffAt
    have hcd_r : ∀ r : Fin m, ContDiffAt ℂ (s : ℕ)
        (fun w => (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1)) w) z := fun r =>
      ((differentiable_const _).mul (G_differentiable k p b c _)).contDiff.contDiffAt
    have hcd_sum : ContDiffAt ℂ (s : ℕ)
        (fun w => ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1)) w) z :=
      ContDiffAt.sum fun r _ => hcd_r r
    rw [iteratedDeriv_fun_add hcd0 hcd_sum, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sum (fun r _ => hcd_r r)]
    simp_rw [iteratedDeriv_const_mul_field]
    have hsum_upd : ∀ j : Fin (m + 1), (∑ i, Function.update t j (t j + 1) i) = (∑ i, t i) + 1 := by
      intro j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ j)]
      simp only [Function.update_self]
      have hrest : ∑ i ∈ Finset.univ.erase j, Function.update t j (t j + 1) i =
          ∑ i ∈ Finset.univ.erase j, t i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ t
      rw [hrest]; omega
    have hbase_eq : ∀ j : Fin (m + 1),
        (((∑ i, Function.update t j (t j + 1) i) + s + 1 : ℕ) : ℝ) + αm =
        (((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm := by
      intro j; rw [hsum_upd j]; push_cast; ring
    have hih_j : ∀ j : Fin (m + 1),
        ‖iteratedDeriv s (G k p b c (Function.update t j (t j + 1))) z‖ ≤
        ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax := by
      intro j
      rw [← hbase_eq j]
      exact ih (Function.update t j (t j + 1)) (fun u hu => hG u (by rw [hu, hsum_upd j]; omega))
    have ht0_le : (t 0 : ℝ) ≤ ∑ i : Fin (m + 1), (t i : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (0 : Fin (m + 1)))
    calc ‖((t 0 + 1 : ℕ) : ℂ) * iteratedDeriv s (G k p b c (Function.update t 0 (t 0 + 1))) z +
            ∑ r : Fin m, (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
              iteratedDeriv s (G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1))) z‖
        ≤ ‖((t 0 + 1 : ℕ) : ℂ) * iteratedDeriv s (G k p b c (Function.update t 0 (t 0 + 1))) z‖ +
            ∑ r : Fin m, ‖(Real.log (p (Fin.castSucc r) : ℝ) : ℂ) *
              iteratedDeriv s (G k p b c (Function.update t (Fin.succ r) (t (Fin.succ r) + 1))) z‖ :=
          le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ((t 0 + 1 : ℕ) : ℝ) * (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) +
            ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) *
              (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          apply add_le_add
          · rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hih_j 0) (Nat.cast_nonneg _)
          · apply Finset.sum_le_sum
            intro r _
            have hlog0 : 0 ≤ Real.log (p (Fin.castSucc r) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (hp (Fin.castSucc r)).le)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog0]
            exact mul_le_mul_of_nonneg_left (hih_j (Fin.succ r)) hlog0
      _ = (((t 0 + 1 : ℕ) : ℝ) + αm) * (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) *
            (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          push_cast; linarith
      _ = ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ (s + 1) * Emax := by
          rw [pow_succ']; ring

lemma norm_G_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, 1 < p i)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀)
    {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖G k p b c t z‖ ≤
      (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
      ((Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  unfold G
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ idx : Idx L₀ L m,
        ‖(c idx : ℂ) *
          ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          Complex.exp (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ))‖
      ≤ ∑ _idx : Idx L₀ L m,
          Cmax * ((Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
          ((2 * (L : ℝ) + 1) ^ T₀) *
          Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R) := by
        apply Finset.sum_le_sum
        intro idx _
        rw [norm_mul, norm_mul, norm_mul]
        have h1 : ‖(c idx : ℂ)‖ ≤ Cmax := by
          rw [Complex.norm_intCast]; exact hCmax idx
        have h2 : ‖((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z‖ ≤
            (Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) :=
          norm_eval_hasseDeriv_feldmanPoly_le hk (Nat.lt_succ_iff.mp idx.1.isLt) z hR
        have h3 : ‖∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖ ≤
            (2 * (L : ℝ) + 1) ^ T₀ := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖
              ≤ ∏ r : Fin m, (2 * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
                apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                intro r _
                rw [norm_pow, Complex.norm_ratCast]
                apply pow_le_pow_left₀ (abs_nonneg _)
                linarith [abs_gammaRat_le hbn hble idx r]
            _ = (2 * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (2 * (L : ℝ) + 1) ^ T₀ := by
                apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
                have hsum_split : ∑ i : Fin (m + 1), t i = t 0 + ∑ r : Fin m, t (Fin.succ r) :=
                  Fin.sum_univ_succ t
                omega
        have h4 : ‖Complex.exp (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ))‖ ≤
            Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R) := by
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          refine le_trans (Complex.re_le_norm _) ?_
          rw [norm_mul]
          have hsum_norm : ‖∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)‖ ≤
              2 * (L : ℝ) * ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) := by
            refine le_trans (norm_sum_le _ _) ?_
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro r _
            have hlog0 : 0 ≤ Real.log (p (Fin.castSucc r) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (hp (Fin.castSucc r)).le)
            rw [norm_mul, Complex.norm_ratCast, Complex.norm_real, Real.norm_of_nonneg hlog0]
            exact mul_le_mul_of_nonneg_right (abs_gammaRat_le hbn hble idx r) hlog0
          calc ‖z‖ * ‖∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)‖
              ≤ R * (2 * (L : ℝ) * ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) :=
                mul_le_mul hR hsum_norm (norm_nonneg _) hR0
            _ = 2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R := by ring
        have h12 := mul_le_mul h1 h2 (norm_nonneg _) hC0
        have h123 := mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
        exact mul_le_mul h123 h4 (norm_nonneg _) (by positivity)
    _ = (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
        ((Real.exp 1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
        ((2 * (L : ℝ) + 1) ^ T₀) *
        Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * R) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma norm_G_sub_Psi_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, 1 < p i)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀) (s : ℕ)
    (hsmall : (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ)) ≤ 1) :
    ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ ≤
      2 * (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ)) *
      (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
      ((Real.exp 1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (s : ℝ)) := by
  set Λ : ℝ := ∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)
  set Λ' : ℝ := Λ / (b (Fin.last m) : ℝ)
  have hbnR : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
  have hΛ'abs : |Λ'| = |Λ| / (b (Fin.last m) : ℝ) := by
    rw [abs_div, abs_of_pos hbnR]
  have hlin : ∑ r : Fin m, (betaRat b r : ℝ) * Real.log (p (Fin.castSucc r) : ℝ) =
      Real.log (p (Fin.last m) : ℝ) - Λ' := by
    have hsplit : Λ = (∑ r : Fin m, (b (Fin.castSucc r) : ℝ) * Real.log (p (Fin.castSucc r) : ℝ)) +
        (b (Fin.last m) : ℝ) * Real.log (p (Fin.last m) : ℝ) := Fin.sum_univ_castSucc _
    have h1 : Λ' = (∑ r : Fin m, (b (Fin.castSucc r) : ℝ) / (b (Fin.last m) : ℝ) *
          Real.log (p (Fin.castSucc r) : ℝ)) + Real.log (p (Fin.last m) : ℝ) := by
      dsimp only [Λ']
      rw [hsplit, add_div, Finset.sum_div, mul_div_cancel_left₀ _ hbnR.ne']
      congr 1; apply Finset.sum_congr rfl; intro r _; ring
    have h2 : ∑ r : Fin m, (betaRat b r : ℝ) * Real.log (p (Fin.castSucc r) : ℝ) =
        -(∑ r : Fin m, (b (Fin.castSucc r) : ℝ) / (b (Fin.last m) : ℝ) *
          Real.log (p (Fin.castSucc r) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _; unfold betaRat; push_cast; ring
    linarith
  have heval_C : ∀ (P : Polynomial ℚ),
      (P.map (algebraMap ℚ ℂ)).eval (s : ℂ) = ((P.eval (s : ℚ) : ℚ) : ℂ) := by
    intro P
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Rat.cast_sum]
    have hdeg : (P.map (algebraMap ℚ ℂ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective P
    rw [hdeg]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_map, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    rfl
  unfold G Psi
  rw [Rat.cast_sum, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ idx : Idx L₀ L m,
        ‖(c idx : ℂ) *
            ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ) *
            (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
            Complex.exp ((s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)) -
          (((c idx : ℚ) *
            (Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
            (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
            (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s) : ℚ) : ℂ)‖
      ≤ ∑ _idx : Idx L₀ L m,
          2 * (s : ℝ) * (L : ℝ) * |Λ'| * Cmax *
          ((Real.exp 1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
          ((2 * (L : ℝ) + 1) ^ T₀) *
          Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (s : ℝ)) := by
        apply Finset.sum_le_sum
        intro idx _
        have hcast_term :
            (((c idx : ℚ) *
              (Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
              (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
              (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s) : ℚ) : ℂ) =
            (c idx : ℂ) *
              ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ) *
              (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
              (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) := by
          rw [heval_C]
          push_cast
          rfl
        rw [hcast_term, ← mul_sub]
        have hexp_split :
            Complex.exp ((s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ)) =
            (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              Complex.exp (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) := by
          have hsum_real :
              (s : ℝ) * (∑ r : Fin m, (gammaRat b idx r : ℝ) * Real.log (p (Fin.castSucc r) : ℝ)) =
              (∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * Real.log (p i : ℝ))) +
                (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ')) := by
            have h1 : ∑ r : Fin m, (gammaRat b idx r : ℝ) * Real.log (p (Fin.castSucc r) : ℝ) =
                (∑ r : Fin m, ((idx.2 (Fin.castSucc r)).val : ℝ) * Real.log (p (Fin.castSucc r) : ℝ)) +
                ((idx.2 (Fin.last m)).val : ℝ) * (Real.log (p (Fin.last m) : ℝ) - Λ') := by
              rw [← hlin, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro r _; unfold gammaRat; push_cast; ring
            rw [h1, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
            have h2 : ∑ r : Fin m, (s : ℝ) * (((idx.2 (Fin.castSucc r)).val : ℝ) * Real.log (p (Fin.castSucc r) : ℝ)) =
                ∑ r : Fin m, (s : ℝ) * ((idx.2 (Fin.castSucc r)).val : ℝ) * Real.log (p (Fin.castSucc r) : ℝ) :=
              Finset.sum_congr rfl fun r _ => by ring
            rw [h2]; ring
          have hsum_C :
              (s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (Real.log (p (Fin.castSucc r) : ℝ) : ℂ) =
              ((∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * Real.log (p i : ℝ)) : ℝ) : ℂ) +
                ((-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ') : ℝ) : ℂ) := by
            have hcast1 : ((s : ℝ) * (∑ r : Fin m, (gammaRat b idx r : ℝ) * Real.log (p (Fin.castSucc r) : ℝ)) : ℝ) =
                (∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * Real.log (p i : ℝ))) +
                  (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ')) := hsum_real
            have hcastC := congr_arg (Complex.ofReal) hcast1
            simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
              Complex.ofReal_natCast, Complex.ofReal_ratCast] using hcastC
          rw [hsum_C, Complex.exp_add]
          congr 1
          · rw [Complex.ofReal_sum, Complex.exp_sum]
            apply Finset.prod_congr rfl
            intro i _
            have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (zero_lt_one.trans (hp i))
            have hreal_pow : Real.exp ((s : ℝ) * ((idx.2 i).val : ℝ) * Real.log (p i : ℝ)) =
                ((p i : ℝ) ^ (idx.2 i).val) ^ s := by
              rw [← pow_mul, mul_comm (idx.2 i).val s, ← Nat.cast_mul,
                Real.exp_nat_mul, Real.exp_log hpi]
            have hC := congr_arg Complex.ofReal hreal_pow
            simpa [Complex.ofReal_exp] using hC
          · rw [Complex.ofReal_neg]
        rw [hexp_split, show (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              Complex.exp (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) -
              (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) =
            (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              (Complex.exp (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) - 1) by ring]
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have h1 : ‖(c idx : ℂ)‖ ≤ Cmax := by rw [Complex.norm_intCast]; exact hCmax idx
        have h2 : ‖((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ)‖ ≤
            (Real.exp 1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) :=
          norm_eval_hasseDeriv_feldmanPoly_le hk (Nat.lt_succ_iff.mp idx.1.isLt) (s : ℂ)
            (by rw [Complex.norm_natCast])
        have h3 : ‖∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖ ≤
            (2 * (L : ℝ) + 1) ^ T₀ := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖
              ≤ ∏ r : Fin m, (2 * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
                apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                intro r _
                rw [norm_pow, Complex.norm_ratCast]
                apply pow_le_pow_left₀ (abs_nonneg _)
                linarith [abs_gammaRat_le hbn hble idx r]
            _ = (2 * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (2 * (L : ℝ) + 1) ^ T₀ := by
                apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
                have hsum_split : ∑ i : Fin (m + 1), t i = t 0 + ∑ r : Fin m, t (Fin.succ r) :=
                  Fin.sum_univ_succ t
                omega
        have h4 : ‖∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s‖ ≤
            Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (s : ℝ)) := by
          rw [norm_prod, Finset.mul_sum, Finset.sum_mul, Real.exp_sum]
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro i _
          have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (zero_lt_one.trans (hp i))
          have hlog0 : 0 ≤ Real.log (p i : ℝ) := Real.log_nonneg (by exact_mod_cast (hp i).le)
          have hli : ((idx.2 i).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (idx.2 i).isLt
          rw [norm_pow, norm_pow, Complex.norm_natCast]
          calc ((p i : ℝ) ^ (idx.2 i).val) ^ s
              = Real.exp (((idx.2 i).val : ℝ) * Real.log (p i : ℝ) * (s : ℝ)) := by
                rw [← pow_mul, mul_comm (idx.2 i).val s, mul_comm _ (s : ℝ), ← mul_assoc,
                  ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log hpi]
            _ ≤ Real.exp ((L : ℝ) * Real.log (p i : ℝ) * (s : ℝ)) := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hli hlog0) (Nat.cast_nonneg _)
        have h5 : ‖Complex.exp (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) - 1‖ ≤
            2 * (s : ℝ) * (L : ℝ) * |Λ'| := by
          have hln : ((idx.2 (Fin.last m)).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (idx.2 (Fin.last m)).isLt
          have hnorm_arg : ‖(-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ) : ℂ)‖ ≤
              (s : ℝ) * (L : ℝ) * |Λ'| := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg _)) (abs_nonneg _)
          have hle1 : ‖(-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ) : ℂ)‖ ≤ 1 := by
            refine le_trans hnorm_arg ?_
            rw [hΛ'abs]; exact hsmall
          have hexp_err := Complex.norm_exp_sub_one_le hle1
          have h2mul := mul_le_mul_of_nonneg_left hnorm_arg (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have ha := mul_le_mul h1 h2 (norm_nonneg _) hC0
        have hb := mul_le_mul ha h3 (norm_nonneg _) (by positivity)
        have hc := mul_le_mul hb h4 (norm_nonneg _) (by positivity)
        have hd := mul_le_mul hc h5 (norm_nonneg _) (by positivity)
        linarith
    _ = 2 * (s : ℝ) * (L : ℝ) * (|Λ| / (b (Fin.last m) : ℝ)) *
        (Fintype.card (Idx L₀ L m) : ℝ) * Cmax *
        ((Real.exp 1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
        ((2 * (L : ℝ) + 1) ^ T₀) *
        Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (s : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hΛ'abs]; ring

lemma real_log_thirty_one_div_two_ge_two : (2 : ℝ) ≤ Real.log (31 / 2 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [hexp2]
  nlinarith

lemma real_log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx
  linarith

lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
  rw [hlog, Real.log_pow]
  push_cast
  linarith [real_log_le_self_of_pos hs_pos]

lemma baker_matrix_entry_bound {m L₀ L k T₀ c_h c₀ : ℕ}
    (hk_pos : 0 < k) (hL₀_eq : L₀ = c₀ * k)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, 1 < p i)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    {α : ℝ} (hα_ge : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α)
    (hlog2L : Real.log (2 * (L : ℝ) + 1) + 1 ≤ (0.5 : ℝ) * (k : ℝ))
    (hD_lt_k1 : Real.log (b (Fin.last m) : ℝ) < (k : ℝ) + 1)
    {s : ℕ} (hs_le : s ≤ c_h * k)
    {t : Fin (m + 1) → ℕ} (ht_sum : ∑ i : Fin (m + 1), t i ≤ T₀)
    (idx : Idx L₀ L m) (z : ℤ)
    (hz : (z : ℚ) =
      ((Nat.lcmUpto k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
        (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
        (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s))) :
    |(z : ℝ)| ≤ Real.exp ((7.5 * (T₀ : ℝ) +
      ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) +
      α * (L : ℝ) * (c_h : ℝ)) * (k : ℝ)) := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hbnR_pos : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  have hbnR_ge1 : (1 : ℝ) ≤ (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  have hcast := congr_arg (Rat.cast (K := ℝ)) hz
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_prod] at hcast
  rw [hcast, abs_mul, abs_mul, abs_mul, abs_mul]
  have ht_split : t 0 + ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by
    rwa [Fin.sum_univ_succ] at ht_sum
  have ht0_le : t 0 ≤ T₀ := by omega
  have htr_le : ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by omega
  have hb1 : |((Nat.lcmUpto k : ℝ) ^ (t 0))| ≤ Real.exp (6 * (T₀ : ℝ) * (k : ℝ)) := by
    rw [abs_of_nonneg (by positivity)]
    calc (Nat.lcmUpto k : ℝ) ^ (t 0)
        ≤ (Real.exp (6 * (k : ℝ))) ^ (t 0) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (lcmUpto_le_exp k) _
      _ = Real.exp ((t 0 : ℝ) * (6 * (k : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (6 * (T₀ : ℝ) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (t 0 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast ht0_le
          nlinarith
  have hb2 : |Rat.cast ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| ≤
      Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) * (k : ℝ)) := by
    set P := Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)
    have heval_C : (P.map (algebraMap ℚ ℂ)).eval (s : ℂ) = ((P.eval (s : ℚ) : ℚ) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Rat.cast_sum]
      have hdeg : (P.map (algebraMap ℚ ℂ)).natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Rat.cast_injective P
      rw [hdeg]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.coeff_map, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]; rfl
    have hnorm_eq : |Rat.cast (P.eval (s : ℚ))| = ‖(P.map (algebraMap ℚ ℂ)).eval (s : ℂ)‖ := by
      rw [heval_C, Complex.norm_ratCast]
    rw [hnorm_eq]
    have hsR : ‖(s : ℂ)‖ ≤ ((c_h * k : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]; exact_mod_cast hs_le
    refine le_trans (norm_eval_hasseDeriv_feldmanPoly_le hk_pos (Nat.lt_succ_iff.mp idx.1.isLt) _ hsR) ?_
    have hbase_le : Real.exp 1 * (((c_h * k : ℕ) : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
        Real.exp 1 * ((c_h : ℝ) + 2) := by
      rw [div_le_iff₀ hkR_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      push_cast; nlinarith
    have hpos_b : 0 < Real.exp 1 * ((c_h : ℝ) + 2) := by positivity
    calc (Real.exp 1 * (((c_h * k : ℕ) : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
        ≤ (Real.exp 1 * ((c_h : ℝ) + 2)) ^ (L₀ + k) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = Real.exp (((L₀ + k : ℕ) : ℝ) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2))) := by
          rw [Real.exp_nat_mul, Real.exp_log hpos_b]
      _ = Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) * (k : ℝ)) := by
          rw [hL₀_eq]; push_cast; ring_nf
  have hb3 : |((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
      |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))| ≤
      Real.exp ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
    rw [← abs_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Finset.abs_prod]
    calc ∏ r : Fin m, |(b (Fin.last m) : ℝ) ^ (t (Fin.succ r)) *
            (gammaRat b idx r : ℝ) ^ (t (Fin.succ r))|
        ≤ ∏ r : Fin m, (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
          apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          intro r _
          rw [← mul_pow, abs_pow, abs_mul, abs_of_pos hbnR_pos]
          apply pow_le_pow_left₀ (by positivity)
          have := abs_gammaRat_le hbn_pos hb_le idx r
          nlinarith
      _ = (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ T₀ := by
          apply pow_le_pow_right₀ _ htr_le
          have : 0 ≤ 2 * (b (Fin.last m) : ℝ) * (L : ℝ) := by positivity
          linarith
      _ ≤ ((b (Fin.last m) : ℝ) * (2 * (L : ℝ) + 1)) ^ T₀ := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
      _ = Real.exp ((T₀ : ℝ) * (Real.log (b (Fin.last m) : ℝ) + Real.log (2 * (L : ℝ) + 1))) := by
          rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hbnR_pos,
            Real.exp_log (by positivity : (0 : ℝ) < 2 * (L : ℝ) + 1)]
      _ ≤ Real.exp ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hsum : Real.log (b (Fin.last m) : ℝ) + Real.log (2 * (L : ℝ) + 1) ≤ (1.5 : ℝ) * (k : ℝ) := by
            linarith
          have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg T₀)
          linarith
  have hb4 : |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)| ≤
      Real.exp (α * (L : ℝ) * (c_h : ℝ) * (k : ℝ)) := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    have hs_leR : (s : ℝ) ≤ (c_h : ℝ) * (k : ℝ) := by exact_mod_cast hs_le
    calc ∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)
        ≤ ∏ i : Fin (m + 1), Real.exp ((L : ℝ) * Real.log (p i : ℝ) * ((c_h : ℝ) * (k : ℝ))) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro i _
          have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (zero_lt_one.trans (hp_pr i))
          have hlog0 : 0 ≤ Real.log (p i : ℝ) := Real.log_nonneg (by exact_mod_cast (hp_pr i).le)
          have hli : ((idx.2 i).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (idx.2 i).isLt
          rw [← pow_mul, ← Real.exp_log (pow_pos hpi _), Real.log_pow, Nat.cast_mul]
          apply Real.exp_le_exp.mpr
          have h1 : ((idx.2 i).val : ℝ) * (s : ℝ) ≤ (L : ℝ) * ((c_h : ℝ) * (k : ℝ)) :=
            mul_le_mul hli hs_leR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1 hlog0
          linarith
      _ = Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * ((c_h : ℝ) * (k : ℝ))) := by
          rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_mul]
      _ ≤ Real.exp (α * (L : ℝ) * (c_h : ℝ) * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ (L : ℝ) * ((c_h : ℝ) * (k : ℝ)) := by positivity
          nlinarith
  have hrearr :
      |((Nat.lcmUpto k : ℝ) ^ (t 0))| *
        |((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
        (|Rat.cast ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| *
          |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))| *
          |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)|) =
      |((Nat.lcmUpto k : ℝ) ^ (t 0))| *
        (|((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
          |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))|) *
        |Rat.cast ((Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| *
        |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)| := by ring
  rw [hrearr]
  have h13 := mul_le_mul hb1 hb3 (by positivity) (by positivity)
  have h132 := mul_le_mul h13 hb2 (abs_nonneg _) (by positivity)
  have h1324 := mul_le_mul h132 hb4 (abs_nonneg _) (by positivity)
  refine le_trans h1324 ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf; linarith

set_option maxHeartbeats 800000 in
lemma baker_extrap_step {m L₀ L k K S T₀ c_h c₀ j : ℕ}
    (hk_pos : 0 < k) (hL1 : 1 ≤ L) (hS1 : 1 ≤ S) (hc_h1 : 1 ≤ c_h) (hjK : j + 1 ≤ K)
    (hL₀_eq : L₀ = c₀ * k) (hT₀_eq : T₀ = K * S) (hc_h_eq : c_h = 32 * K)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, 1 < p i)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    (hD_le_15k : Real.log (b (Fin.last m) : ℝ) ≤ (1.5 : ℝ) * (k : ℝ))
    {α M₀ C_tot Cmax : ℝ} (hα_ge1 : 1 ≤ α)
    (hα_sum : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α)
    (hαm_le : ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) ≤ α)
    (h65α : 65 * α * (L : ℝ) ≤ (0.55 : ℝ) * (S : ℝ))
    (hM₀_eq : M₀ = 7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) +
        α * (L : ℝ) * (c_h : ℝ))
    (hC_tot_eq : C_tot = M₀ + 10 * (T₀ : ℝ) +
        2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20)
    (hCtot_pos : 0 < C_tot)
    (hpoly_S_dom :
      2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ))
    (hT0log2L : (T₀ : ℝ) * Real.log (2 * (L : ℝ) + 1) ≤ (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ))
    (hlogErr :
      Real.log (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) ≤ 2 * (k : ℝ))
    (hΛ'_lt : |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ) <
        Real.exp (-(C_tot + 2) * (k : ℝ)))
    (c : Idx L₀ L m → ℤ) (hCmax_nn : 0 ≤ Cmax) (hc_abs : ∀ idx, |(c idx : ℝ)| ≤ Cmax)
    (hUCmax : (Fintype.card (Idx L₀ L m) : ℝ) * Cmax ≤ Real.exp ((M₀ + 1) * (k : ℝ)))
    (hIH : ∀ s ∈ Finset.Icc 1 (2 ^ j * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
        (∑ i, t i) ≤ (K - j) * S → Psi k p b c t s = 0) :
    ∀ s ∈ Finset.Icc 1 (2 ^ (j + 1) * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
      (∑ i, t i) ≤ (K - (j + 1)) * S → Psi k p b c t s = 0 := by
  intro s hs t ht
  have hj_le : j ≤ K := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hbnR_pos : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  set h₀ : ℕ := c_h * k
  have hh₀1 : 1 ≤ h₀ := Nat.mul_pos hc_h1 hk_pos
  set hj : ℕ := 2 ^ j * h₀
  have hhj1 : 1 ≤ hj := Nat.mul_pos (Nat.one_le_pow j 2 (by norm_num)) hh₀1
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs_hi : s ≤ 2 * hj := by
    have hmem : s ≤ 2 ^ (j + 1) * (c_h * k) := (Finset.mem_Icc.mp hs).2
    have hmul : 2 ^ (j + 1) * (c_h * k) = 2 * hj := by
      dsimp only [hj, h₀]; rw [pow_succ']; ring
    exact hmul ▸ hmem
  by_cases hle_hj : s ≤ hj
  · exact hIH s (Finset.mem_Icc.mpr ⟨hs1, hle_hj⟩) t
      (le_trans ht (Nat.mul_le_mul_right S (by omega)))
  · have hs_lo : hj < s := by omega
    by_contra hPsi_ne
    have ht_le_T0 : ∑ i, t i ≤ T₀ := by
      rw [hT₀_eq]; exact le_trans ht (Nat.mul_le_mul_right S (Nat.sub_le K (j + 1)))
    set Λ'abs : ℝ := |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| / (b (Fin.last m) : ℝ)
    have hΛ'abs_nn : 0 ≤ Λ'abs := div_nonneg (abs_nonneg _) hbnR_pos.le
    
    have hliouv : Real.exp (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) ≤ |(Psi k p b c t s : ℝ)| := by
      refine le_trans ?_ (Psi_lower_of_ne_zero hk_pos p hbn_pos c t s hPsi_ne)
      rw [show -(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ) = -((7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) by ring, Real.exp_neg]
      have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto k : ℝ) := by exact_mod_cast Nat.lcmUpto_pos k
      apply inv_anti₀ (by positivity)
      have ht0_le : t 0 ≤ T₀ := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)) ht_le_T0
      have htr_le : ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by
        have := Fin.sum_univ_succ t; omega
      have h1 : (Nat.lcmUpto k : ℝ) ^ (t 0) ≤ Real.exp (6 * (T₀ : ℝ) * (k : ℝ)) := by
        calc (Nat.lcmUpto k : ℝ) ^ (t 0)
            ≤ (Real.exp (6 * (k : ℝ))) ^ (t 0) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (lcmUpto_le_exp k) _
          _ = Real.exp ((t 0 : ℝ) * (6 * (k : ℝ))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (6 * (T₀ : ℝ) * (k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hle : (t 0 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast ht0_le
              nlinarith only [hle, hkR_pos]
      have h2 : (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)) ≤
          Real.exp ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        calc (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))
            = Real.exp (((∑ r : Fin m, t (Fin.succ r) : ℕ) : ℝ) * Real.log (b (Fin.last m) : ℝ)) := by
              rw [Real.exp_nat_mul, Real.exp_log hbnR_pos]
          _ ≤ Real.exp ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have htrR : ((∑ r : Fin m, t (Fin.succ r) : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast htr_le
              have hD0 : 0 ≤ Real.log (b (Fin.last m) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hbn_pos)
              have hT0nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
              nlinarith only [htrR, hD0, hD_le_15k, hT0nn, hkR_pos]
      calc (Nat.lcmUpto k : ℝ) ^ (t 0) * (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))
          ≤ Real.exp (6 * (T₀ : ℝ) * (k : ℝ)) * Real.exp ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.exp ((7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    
    have hsmall_any : ∀ l : ℕ, l ≤ 2 ^ K * h₀ → (l : ℝ) * (L : ℝ) * Λ'abs ≤ 1 := by
      intro l hl
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : l ≤ 2 ^ K * (c_h * k) := hl
        simpa [mul_assoc] using (show (l : ℝ) ≤ ((2 ^ K * (c_h * k) : ℕ) : ℝ) by exact_mod_cast this)
      have hlog_lL : Real.log ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤ 2 * (k : ℝ) := by
        refine le_trans ?_ hlogErr
        apply Real.log_le_log (by positivity)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
          have ha : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
          have hb : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
          have hc : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
        have h2 : (1 : ℝ) ≤ (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S := by
          apply one_le_pow₀
          have hsq : (1 : ℝ) ≤ ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2 := one_le_pow₀ h1
          linarith
        have h3 : (1 : ℝ) ≤ ((T₀ : ℝ) + α + 1) ^ S := by
          apply one_le_pow₀
          have : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
          linarith
        have h4 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
        have hge1 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * 2 := by
          have ha : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) := by linarith
          have hb : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) :=
            one_le_mul_of_one_le_of_one_le ha h4
          have hc : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) :=
            one_le_mul_of_one_le_of_one_le hb h2
          have hd : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) :=
            one_le_mul_of_one_le_of_one_le hc h3
          linarith
        have hnn : 0 ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) := by positivity
        calc (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)
            = 1 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) := (one_mul _).symm
          _ ≤ (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
                ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
                (((T₀ : ℝ) + α + 1) ^ S) * 2) *
              ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hge1 hnn
          _ = _ := by ring
      have hlL_exp : (l : ℝ) * (L : ℝ) ≤ Real.exp (2 * (k : ℝ)) := by
        calc (l : ℝ) * (L : ℝ)
            ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hlR (Nat.cast_nonneg L)
          _ ≤ Real.exp (2 * (k : ℝ)) := by
              rw [← Real.log_le_iff_le_exp (by positivity)]; exact hlog_lL
      calc (l : ℝ) * (L : ℝ) * Λ'abs
          ≤ Real.exp (2 * (k : ℝ)) * Real.exp (-(C_tot + 2) * (k : ℝ)) :=
            mul_le_mul hlL_exp hΛ'_lt.le hΛ'abs_nn (by positivity)
        _ = Real.exp (-C_tot * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith only [hCtot_pos, hkR_pos])
        _ = 1 := Real.exp_zero
    
    set E_diff : ℝ :=
      2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) * Λ'abs *
      Real.exp ((M₀ + 1 + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) * (k : ℝ))
    have hdiff_bound : ∀ l : ℕ, l ≤ 2 ^ K * h₀ → ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) ≤ T₀ →
        ‖G k p b c u (l : ℂ) - ((Psi k p b c u l : ℚ) : ℂ)‖ ≤ E_diff := by
      intro l hl u hu
      refine le_trans (norm_G_sub_Psi_le hk_pos p hp_pr hbn_pos hb_le c hc_abs hCmax_nn hu l (hsmall_any l hl)) ?_
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : l ≤ 2 ^ K * (c_h * k) := hl
        simpa [mul_assoc] using (show (l : ℝ) ≤ ((2 ^ K * (c_h * k) : ℕ) : ℝ) by exact_mod_cast this)
      have hP_le : (Real.exp 1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) ≤
          Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
        have hbase : Real.exp 1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
            Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by
          rw [div_le_iff₀ hkR_pos]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have he0 : 0 < Real.exp 1 := Real.exp_pos 1
          have h2Kc : 0 ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by positivity
          nlinarith only [hlR, hk1, he0, h2Kc]
        calc (Real.exp 1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
            ≤ (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ^ (L₀ + k) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp (((L₀ + k : ℕ) : ℝ) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))) := by
              rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          _ = Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
              rw [hL₀_eq]; push_cast; ring_nf
      have h2L_le : (2 * (L : ℝ) + 1) ^ T₀ ≤ Real.exp ((0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ T₀), Real.log_pow]
        exact Real.exp_le_exp.mpr hT0log2L
      have hexp_le : Real.exp ((L : ℝ) * (∑ i : Fin (m + 1), Real.log (p i : ℝ)) * (l : ℝ)) ≤
          Real.exp (α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), Real.log (p i : ℝ) :=
          Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hp_pr i).le)
        have h1 := mul_le_mul hα_sum hlR (Nat.cast_nonneg l) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
        linarith
      have hfront : 2 * (l : ℝ) * (L : ℝ) * Λ'abs ≤ 2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) * Λ'abs := by
        have hnn : 0 ≤ 2 * (L : ℝ) * Λ'abs := by positivity
        nlinarith only [hlR, hnn]
      have hprod1 := mul_le_mul hUCmax hP_le (by positivity) (by positivity)
      have hprod2 := mul_le_mul hprod1 h2L_le (by positivity) (by positivity)
      have hprod3 := mul_le_mul hprod2 hexp_le (by positivity) (by positivity)
      have hprod4 := mul_le_mul hfront hprod3 (by positivity) (by positivity)
      refine le_trans ?_ (le_trans hprod4 ?_)
      · apply le_of_eq; ring
      · apply le_of_eq
        dsimp only [E_diff]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; congr 1; ring
    
    set Mf : ℝ := Real.exp ((M₀ + 1 + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        (0.5 : ℝ) * (T₀ : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ)) * (k : ℝ))
    have hcircle : ∀ w : ℂ, ‖w‖ = 32 * (hj : ℝ) → ‖G k p b c t w‖ ≤ Mf := by
      intro w hw
      refine le_trans (norm_G_le hk_pos p hp_pr hbn_pos hb_le c hc_abs hCmax_nn ht_le_T0 hw.le) ?_
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj_le
      have hP_le : (Real.exp 1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) ≤
          Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
        have hbase : Real.exp 1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
            Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by
          rw [div_le_iff₀ hkR_pos]
          have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
            dsimp only [hj, h₀]; push_cast; ring
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have he0 : 0 < Real.exp 1 := Real.exp_pos 1
          have hck : 0 ≤ (c_h : ℝ) * (k : ℝ) := by positivity
          have h2j_mul : (2 : ℝ) ^ j * ((c_h : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ K * ((c_h : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h2j_le hck
          rw [hhj_eq]; nlinarith only [h2j_mul, hk1, he0]
        calc (Real.exp 1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
            ≤ (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ^ (L₀ + k) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp (((L₀ + k : ℕ) : ℝ) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))) := by
              rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          _ = Real.exp (((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
              rw [hL₀_eq]; push_cast; ring_nf
      have h2L_le : (2 * (L : ℝ) + 1) ^ T₀ ≤ Real.exp ((0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ T₀), Real.log_pow]
        exact Real.exp_le_exp.mpr hT0log2L
      have hexp_le : Real.exp (2 * (L : ℝ) * (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) * (32 * (hj : ℝ))) ≤
          Real.exp (64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
          dsimp only [hj, h₀]; push_cast; ring
        rw [hhj_eq]
        have hnn : 0 ≤ 2 * (L : ℝ) * (32 * ((2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ))) := by positivity
        nlinarith only [hαm_le, hnn]
      have h1 := mul_le_mul hUCmax hP_le (by positivity) (by positivity)
      have h2 := mul_le_mul h1 h2L_le (by positivity) (by positivity)
      have h3 := mul_le_mul h2 hexp_le (by positivity) (by positivity)
      refine le_trans h3 (le_of_eq ?_)
      dsimp only [Mf]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    
    set eps : ℝ := (((T₀ : ℝ) + α + 1) ^ S) * E_diff
    have heps_nn : 0 ≤ eps := by positivity
    have hderiv : ∀ l ∈ Finset.Icc 1 hj, ∀ s' < S,
        ‖iteratedDeriv s' (G k p b c t) (l : ℂ) / (s'.factorial : ℂ)‖ ≤ eps := by
      intro l hl s' hs'
      have hl_hi : l ≤ 2 ^ K * h₀ :=
        le_trans (Finset.mem_Icc.mp hl).2 (Nat.mul_le_mul_right h₀ (Nat.pow_le_pow_right (by norm_num) hj_le))
      have hfac1 : (1 : ℝ) ≤ (s'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s'
      rw [norm_div, Complex.norm_natCast]
      refine le_trans (div_le_self (norm_nonneg _) hfac1) ?_
      have hG_at_l : ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) = (∑ i, t i) + s' →
          ‖G k p b c u (l : ℂ)‖ ≤ E_diff := by
        intro u hu
        have hu_le : ∑ i, u i ≤ (K - j) * S := by
          have h1 : (K - (j + 1)) * S + S = (K - j) * S := by
            have : K - j = K - (j + 1) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
          omega
        have hPsi0 : Psi k p b c u l = 0 := hIH l hl u hu_le
        have hsub := hdiff_bound l hl_hi u (by rw [hT₀_eq]; exact le_trans hu_le (Nat.mul_le_mul_right S (Nat.sub_le K j)))
        rwa [hPsi0, Rat.cast_zero, sub_zero] at hsub
      refine le_trans (norm_iteratedDeriv_G_le k p hp_pr b c s' t (l : ℂ) (by positivity) hG_at_l) ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hbase1 : (((∑ i, t i) + s' + 1 : ℕ) : ℝ) + ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) ≤
          (T₀ : ℝ) + α + 1 := by
        have hts : ∑ i, t i + s' ≤ T₀ := by
          rw [hT₀_eq]
          have h1 : (K - (j + 1)) * S + S ≤ K * S := by
            have : K - (j + 1) + 1 ≤ K := by omega
            calc (K - (j + 1)) * S + S = (K - (j + 1) + 1) * S := by ring
              _ ≤ K * S := Nat.mul_le_mul_right S this
          omega
        have htsR : ((∑ i, t i + s' : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hts
        push_cast at htsR ⊢; linarith
      have hge1 : (1 : ℝ) ≤ (T₀ : ℝ) + α + 1 := by
        have : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
        linarith
      calc ((((∑ i, t i) + s' + 1 : ℕ) : ℝ) + ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) ^ s'
          ≤ ((T₀ : ℝ) + α + 1) ^ s' := pow_le_pow_left₀ (by positivity) hbase1 s'
        _ ≤ ((T₀ : ℝ) + α + 1) ^ S := pow_le_pow_right₀ hge1 (le_of_lt hs')
    
    have hHS := hermite_schwarz_bound (G_differentiable k p b c t) hhj1 hS1 hs_lo hs_hi
      (by positivity) heps_nn hcircle hderiv
    
    have hterm1_lt : ((2 / 31 : ℝ) ^ (hj * S)) * Mf < (1 / 2 : ℝ) * Real.exp (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have hpow_le : (2 / 31 : ℝ) ^ (hj * S) ≤ Real.exp (-2 * (hj : ℝ) * (S : ℝ)) := by
        have hpos : (0 : ℝ) < 2 / 31 := by norm_num
        rw [← Real.exp_log (pow_pos hpos _), Real.log_pow]
        apply Real.exp_le_exp.mpr
        have hlog : Real.log (2 / 31 : ℝ) ≤ -2 := by
          have hinv : Real.log (2 / 31 : ℝ) = -Real.log (31 / 2 : ℝ) := by
            rw [← Real.log_inv]; norm_num
          linarith [real_log_thirty_one_div_two_ge_two]
        have hnn : (0 : ℝ) ≤ ((hj * S : ℕ) : ℝ) := Nat.cast_nonneg _
        push_cast at hnn ⊢; nlinarith only [hlog, hnn]
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [h12, ← Real.exp_add]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (by positivity)) ?_
      dsimp only [Mf]
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
        dsimp only [hj, h₀]; push_cast; ring
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlog_mono : Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) ≤
          Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
        apply Real.log_le_log (by positivity)
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have he0 : 0 < Real.exp 1 := Real.exp_pos 1
        have hch0 : (0 : ℝ) ≤ (c_h : ℝ) := Nat.cast_nonneg _
        have h32 : (c_h : ℝ) + 2 ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith only [h2K1, hch0]
        exact mul_le_mul_of_nonneg_left h32 he0.le
      have hT0R : (T₀ : ℝ) = (K : ℝ) * (S : ℝ) := by rw [hT₀_eq]; push_cast; rfl
      have hchR : (c_h : ℝ) = 32 * (K : ℝ) := by rw [hc_h_eq]; push_cast; rfl
      have h16T0 : (15.5 : ℝ) * (T₀ : ℝ) ≤ (0.5 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
        rw [hT0R, hchR]
        have hKS : (0 : ℝ) ≤ (K : ℝ) * (S : ℝ) := by positivity
        linarith
      have hch1R : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hS1R : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have hchS_nn : (0 : ℝ) ≤ (c_h : ℝ) * (S : ℝ) := by positivity
      have h2j_mul : (0.5 : ℝ) * (c_h : ℝ) * (S : ℝ) + (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) ≤
          (1.3 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h2j1 hchS_nn
        linarith
      have h65_mul : α * (L : ℝ) * (c_h : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) ≤
          65 * α * (L : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ)) := by
        have hnn : 0 ≤ α * (L : ℝ) * (c_h : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left h2j1 hnn
        linarith
      have h65_bnd : 65 * α * (L : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ)) ≤
          (0.55 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        have hnn : 0 ≤ (2 : ℝ) ^ j * (c_h : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right h65α hnn
        linarith
      have hmain_per_k :
          M₀ + 1 + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
            (0.5 : ℝ) * (T₀ : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) +
            (7.5 : ℝ) * (T₀ : ℝ) + 1 <
          2 * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        rw [hM₀_eq]
        have h2c0 : ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) ≤
            ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        have h015 : (0.15 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) > 0 := by positivity
        linarith
      rw [hhj_eq]
      have hmulk := mul_lt_mul_of_pos_right hmain_per_k hkR_pos
      linarith
    have hterm2_lt :
        4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps <
          (1 / 4 : ℝ) * Real.exp (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj_le
      have hhj_le : (hj : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by dsimp only [hj, h₀]; push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hpoly_part :
          4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤
          (1 / 4 : ℝ) * Real.exp (2 * (k : ℝ)) := by
        have hle :
            16 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
              (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤
            32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
              (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) := by
          have hsq : (hj : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hhj_le 2
          have hpow : (2 * (hj : ℝ) ^ 2) ^ S ≤ (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S :=
            pow_le_pow_left₀ (by positivity) (by linarith) S
          have h16_32 : 16 * (hj : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by linarith
          have h1 := mul_le_mul_of_nonneg_right h16_32 (Nat.cast_nonneg S)
          have h2 := mul_le_mul h1 hpow (by positivity) (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (((T₀ : ℝ) + α + 1) ^ S) *
              (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) by positivity)
          linarith
        have hexp := (Real.log_le_iff_le_exp (by positivity)).mp hlogErr
        linarith
      have h16_le : (16 : ℝ) ^ (hj * S) ≤ Real.exp (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (16 : ℝ) ^ (hj * S)), Real.log_pow]
        apply Real.exp_le_exp.mpr
        have hlog16 : Real.log 16 ≤ 3 := by
          have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [h16, Real.log_pow]; push_cast
          linarith [Real.log_two_lt_d9]
        have hprod_le : ((hj * S : ℕ) : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ) := by
          push_cast
          have := mul_le_mul_of_nonneg_right hhj_le (Nat.cast_nonneg S)
          linarith
        have hnn : (0 : ℝ) ≤ ((hj * S : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlog16, hprod_le, hnn]
      have hrearr :
          4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps =
          (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) *
          ((16 : ℝ) ^ (hj * S)) * Λ'abs *
          Real.exp ((M₀ + 1 + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
            (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) * (k : ℝ)) := by
        dsimp only [eps, E_diff]; ring
      rw [hrearr]
      have h1 := mul_le_mul hpoly_part h16_le (by positivity) (by positivity)
      have h2 : (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) * ((16 : ℝ) ^ (hj * S)) * Λ'abs <
          ((1 / 4 : ℝ) * Real.exp (2 * (k : ℝ)) * Real.exp (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ))) *
            Real.exp (-(C_tot + 2) * (k : ℝ)) := by
        have hpos_lhs : 0 < (1 / 4 : ℝ) * Real.exp (2 * (k : ℝ)) *
            Real.exp (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ)) := by positivity
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hΛ'abs_nn)
          (mul_lt_mul_of_pos_left hΛ'_lt hpos_lhs)
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (Real.exp_pos _)) ?_
      rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hlog0 : 0 ≤ Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
        apply Real.log_nonneg
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
        have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by
          have := one_le_mul_of_one_le_of_one_le h2K1 hch1; linarith
        exact one_le_mul_of_one_le_of_one_le he1 h32
      have hT0nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
      have hc0nn : (0 : ℝ) ≤ (c₀ : ℝ) + 1 := by positivity
      have hexp_per_k :
          2 + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) - (C_tot + 2) +
            (M₀ + 1 + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
              (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) ≤
          -(7.5 : ℝ) * (T₀ : ℝ) := by
        rw [hC_tot_eq]
        have hmul_log : 0 ≤ ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) :=
          mul_nonneg hc0nn hlog0
        linarith
      have hmulk := mul_le_mul_of_nonneg_right hexp_per_k hkR_pos.le
      linarith
    have hterm3_lt : ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ <
        (1 / 4 : ℝ) * Real.exp (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have hs_le_max : s ≤ 2 ^ K * h₀ := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
        exact le_trans (Finset.mem_Icc.mp hs).2 (Nat.mul_le_mul_right h₀ h1)
      refine lt_of_le_of_lt (hdiff_bound s hs_le_max t ht_le_T0) ?_
      refine lt_of_le_of_lt ?_ hterm2_lt
      have hhjR : (1 : ℝ) ≤ (hj : ℝ) := by exact_mod_cast hhj1
      have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have h1 : (1 : ℝ) ≤ (2 * (hj : ℝ) ^ 2) ^ S := by
        apply one_le_pow₀
        have : (1 : ℝ) ≤ (hj : ℝ) ^ 2 := one_le_pow₀ hhjR
        linarith
      have h2 : (1 : ℝ) ≤ (16 : ℝ) ^ (hj * S) := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ ((T₀ : ℝ) + α + 1) ^ S := by
        apply one_le_pow₀
        have : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
        linarith
      have hge1 : (1 : ℝ) ≤ 4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) *
          ((16 : ℝ) ^ (hj * S)) * (((T₀ : ℝ) + α + 1) ^ S) := by
        have ha : (1 : ℝ) ≤ 4 * (hj : ℝ) := by linarith
        have hb := one_le_mul_of_one_le_of_one_le ha hSR
        have hc := one_le_mul_of_one_le_of_one_le hb h1
        have hd := one_le_mul_of_one_le_of_one_le hc h2
        exact one_le_mul_of_one_le_of_one_le hd h3
      have hEd0 : 0 ≤ E_diff := by positivity
      calc E_diff = 1 * E_diff := (one_mul _).symm
        _ ≤ (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) *
              ((16 : ℝ) ^ (hj * S)) * (((T₀ : ℝ) + α + 1) ^ S)) * E_diff :=
            mul_le_mul_of_nonneg_right hge1 hEd0
        _ = 4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps := by
            dsimp only [eps]; ring
    have hPsi_norm : |(Psi k p b c t s : ℝ)| = ‖((Psi k p b c t s : ℚ) : ℂ)‖ := by
      rw [Complex.norm_ratCast]
    have htri : ‖((Psi k p b c t s : ℚ) : ℂ)‖ ≤
        ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ + ‖G k p b c t (s : ℂ)‖ := by
      have heq : ((Psi k p b c t s : ℚ) : ℂ) =
          G k p b c t (s : ℂ) - (G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)) := by ring
      calc ‖((Psi k p b c t s : ℚ) : ℂ)‖
          = ‖G k p b c t (s : ℂ) - (G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ))‖ := by
              congr 1
        _ ≤ ‖G k p b c t (s : ℂ)‖ + ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ :=
            norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith

set_option maxHeartbeats 1200000 in
theorem baker_feldman_core {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, 1 < p i)
    (hp_ind : Function.Injective (fun μ : Fin (m + 1) → ℕ => ∏ i, p i ^ μ i))
    (α : ℝ) (hα_ge1 : 1 ≤ α) (hα_sum : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α)
    (s_ratio u : ℕ) (hs_ratio_pos : 1 ≤ s_ratio) (hs_ratio_ge : 128 * α ≤ (s_ratio : ℝ))
    (hu1 : 1 ≤ u)
    (hu_dom : (max (8 * 2 ^ (m + 1) * (2 * (m + 1) * s_ratio + 1) ^ (m + 1))
        (200000 * (m + 1) * (2 * (m + 1) * s_ratio + 1) ^ (m + 1)) + 100) * u ^ (m + 2) ≤ 2 ^ u) :
    let n := m + 1
    let L := 2 ^ u
    let K := 2 * n * u
    let S := s_ratio * L
    let T₀ := K * S
    let c_h := 32 * K
    let c₀ := 4 * c_h * (K * s_ratio + 1) ^ n
    let M₀ : ℝ :=
      7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) +
        α * (L : ℝ) * (c_h : ℝ)
    let C_tot : ℝ :=
      M₀ + 10 * (T₀ : ℝ) + 2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20
    let A1 := Real.log (2 * (L : ℝ) + 1) + 1
    let A2 := Real.log (20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n))
    let A3 := Real.log (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) *
      ((2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S) *
      (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (L : ℝ)))
    let D_deg := 2 * S + 4
    let k₀ := max 10 (max ((4 * D_deg + 1) ^ 2) (Nat.ceil (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10)))
    ∀ b : Fin (m + 1) → ℤ, 2 ≤ b (Fin.last m) →
        (∀ i, |b i| ≤ b (Fin.last m)) →
        Real.exp (-(C_tot + 2) * ((k₀ : ℝ) + Real.log (b (Fin.last m) : ℝ))) ≤
          |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)| := by
  classical
  let n : ℕ := m + 1
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hαm_le : ∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ) ≤ α := by
    have hsplit : ∑ i : Fin (m + 1), Real.log (p i : ℝ) =
        (∑ r : Fin m, Real.log (p (Fin.castSucc r) : ℝ)) + Real.log (p (Fin.last m) : ℝ) :=
      Fin.sum_univ_castSucc _
    have hlast : 0 ≤ Real.log (p (Fin.last m) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hp_pr (Fin.last m)).le)
    linarith only [hα_sum, hsplit, hlast]
  set C_poly : ℕ :=
    max (8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n)
        (200000 * n * (2 * n * s_ratio + 1) ^ n) + 100
  set L : ℕ := 2 ^ u
  have hL1 : 1 ≤ L := Nat.one_le_pow u 2 (by norm_num)
  set K : ℕ := 2 * n * u
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
  set S : ℕ := s_ratio * L
  have hS1 : 1 ≤ S := Nat.mul_pos hs_ratio_pos hL1
  set T₀ : ℕ := K * S
  have hT₀1 : 1 ≤ T₀ := Nat.mul_pos hK1 hS1
  set c_h : ℕ := 32 * K
  have hc_h1 : 1 ≤ c_h := by omega
  set c₀ : ℕ := 4 * c_h * (K * s_ratio + 1) ^ n
  have hc₀1 : 1 ≤ c₀ := by
    dsimp only [c₀]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hc_h1) (pow_pos (Nat.succ_pos _) _)
  
  have hK_dom : 8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n ≤ 2 ^ K := by
    have hL_le : L + 1 ≤ 2 * 2 ^ u := by dsimp only [L]; omega
    have hKsr : K * s_ratio + 1 ≤ (2 * n * s_ratio + 1) * u := by
      dsimp only [K]; nlinarith
    have hu_n : u ^ n ≤ u ^ (n + 1) := Nat.pow_le_pow_right hu1 (Nat.le_succ n)
    have h1 : 8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n ≤ 2 ^ u := by
      calc 8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n
          ≤ C_poly * u ^ (n + 1) := by
            apply Nat.mul_le_mul _ hu_n
            dsimp only [C_poly]; omega
        _ ≤ 2 ^ u := hu_dom
    have h2 : (2 ^ u) * (2 ^ (n * u)) ≤ 2 ^ K := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      dsimp only [K]; nlinarith
    calc 8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n
        ≤ 8 * ((2 * n * s_ratio + 1) * u) ^ n * (2 * 2 ^ u) ^ n := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hKsr n))
            (Nat.pow_le_pow_left hL_le n)
      _ = (8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n) * 2 ^ (n * u) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm u n]; ring
      _ ≤ 2 ^ u * 2 ^ (n * u) := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ K := h2
  have hpoly_S_dom :
      2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
    have hlog_bnd : Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ≤ 14000 * (n : ℝ) * (u : ℝ) := by
      have harg_le : Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) ≤
          (192 * (c_h : ℝ)) * (2 : ℝ) ^ K := by
        have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
        have h1 : 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 ≤ 64 * (c_h : ℝ) * (2 : ℝ) ^ K := by nlinarith
        nlinarith
      have hpos : 0 < Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by positivity
      calc Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))
          ≤ Real.log ((192 * (c_h : ℝ)) * (2 : ℝ) ^ K) := Real.log_le_log hpos harg_le
        _ = Real.log (192 * (c_h : ℝ)) + (K : ℝ) * Real.log 2 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ 192 * (c_h : ℝ) + (K : ℝ) * 1 := by
            have h1 := real_log_le_self_of_pos (show (0 : ℝ) < 192 * (c_h : ℝ) by positivity)
            have h2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
            nlinarith
        _ ≤ 14000 * (n : ℝ) * (u : ℝ) := by
            have hch_eq : (c_h : ℝ) = 64 * (n : ℝ) * (u : ℝ) := by
              dsimp only [c_h, K]; push_cast; ring
            have hK_eq : (K : ℝ) = 2 * (n : ℝ) * (u : ℝ) := by
              dsimp only [K]; push_cast; ring
            rw [hch_eq, hK_eq]
            have hnu : (0 : ℝ) ≤ (n : ℝ) * (u : ℝ) := by positivity
            nlinarith
    have hc0_le : ((c₀ : ℝ) + 1) ≤ 5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n := by
      have hKsr : (K : ℝ) * (s_ratio : ℝ) + 1 ≤ (2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ) := by
        have hKeq : (K : ℝ) = 2 * (n : ℝ) * (u : ℝ) := by dsimp only [K]; push_cast; ring
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        rw [hKeq]; nlinarith
      have hpow : ((K : ℝ) * (s_ratio : ℝ) + 1) ^ n ≤
          ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hKsr n
      have hc0_eq : (c₀ : ℝ) = 4 * (c_h : ℝ) * ((K : ℝ) * (s_ratio : ℝ) + 1) ^ n := by
        dsimp only [c₀]; push_cast; rfl
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have hpow1 : (1 : ℝ) ≤ ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n := by
        apply one_le_pow₀
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        have hns : (0 : ℝ) ≤ 2 * (n : ℝ) * (s_ratio : ℝ) := by positivity
        nlinarith
      rw [hc0_eq]; nlinarith
    have hlog_pos : 0 ≤ Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
      apply Real.log_nonneg
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith
      nlinarith
    have hu_domR : (C_poly : ℝ) * (u : ℝ) ^ (n + 1) ≤ (L : ℝ) := by
      have : (C_poly * u ^ (n + 1) : ℕ) ≤ 2 ^ u := hu_dom
      dsimp only [L]
      exact_mod_cast this
    have hCpoly_ge : (200000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n + 100 : ℝ) ≤ (C_poly : ℝ) := by
      have hnat : 200000 * n * (2 * n * s_ratio + 1) ^ n + 100 ≤ C_poly := by
        dsimp only [C_poly]; omega
      exact_mod_cast hnat
    have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hch1R : (0 : ℝ) ≤ (c_h : ℝ) := Nat.cast_nonneg _
    have hs1R : (1 : ℝ) ≤ (s_ratio : ℝ) := by exact_mod_cast hs_ratio_pos
    have hS_eq : (S : ℝ) = (s_ratio : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
    have hprod_bound :
        2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n) *
          (14000 * (n : ℝ) * (u : ℝ)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
      rw [mul_pow, hS_eq]
      have h1 : 140000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ (n + 1) + 10 ≤
          (0.8 : ℝ) * (C_poly : ℝ) * (u : ℝ) ^ (n + 1) := by
        have hup : (1 : ℝ) ≤ (u : ℝ) ^ (n + 1) := one_le_pow₀ hu1R
        have hpos_t : 0 ≤ (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ (n + 1) := by positivity
        nlinarith
      have h2 : (0.8 : ℝ) * (C_poly : ℝ) * (u : ℝ) ^ (n + 1) ≤ (0.8 : ℝ) * (s_ratio : ℝ) * (L : ℝ) := by
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        nlinarith
      calc 2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ n)) *
              (14000 * (n : ℝ) * (u : ℝ)) + 10 * (c_h : ℝ)
          = (c_h : ℝ) * (140000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n *
              (u : ℝ) ^ (n + 1) + 10) := by rw [pow_succ]; ring
        _ ≤ (c_h : ℝ) * ((0.8 : ℝ) * (s_ratio : ℝ) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) hch1R
        _ = (0.8 : ℝ) * (c_h : ℝ) * ((s_ratio : ℝ) * (L : ℝ)) := by ring
    have hmul_le : 2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ≤
        2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n) *
          (14000 * (n : ℝ) * (u : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hc0_le (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul h1 hlog_bnd hlog_pos (by positivity)
    linarith
  
  set M₀ : ℝ :=
    7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) + α * (L : ℝ) * (c_h : ℝ)
  have hM₀_nn : 0 ≤ M₀ := by
    have hlog0 : 0 ≤ Real.log (Real.exp 1 * ((c_h : ℝ) + 2)) := by
      apply Real.log_nonneg
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      have hch0 : (0 : ℝ) ≤ (c_h : ℝ) := Nat.cast_nonneg c_h
      nlinarith only [he1, hch0]
    positivity
  set C_tot : ℝ :=
    M₀ + 10 * (T₀ : ℝ) + 2 * ((c₀ : ℝ) + 1) * Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
      α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20
  have hCtot_pos : 0 < C_tot := by
    have hlog0 : 0 ≤ Real.log (Real.exp 1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
      apply Real.log_nonneg
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith only [h2K1, hch1]
      nlinarith only [he1, h32]
    positivity
  
  set A1 : ℝ := Real.log (2 * (L : ℝ) + 1) + 1
  set A2 : ℝ := Real.log (20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n))
  set A3 : ℝ := Real.log (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) *
      ((2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S) *
      (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (L : ℝ)))
  set D_deg : ℕ := 2 * S + 4
  set N₁ : ℕ := (4 * D_deg + 1) ^ 2
  set k₀ : ℕ := max 10 (max N₁ (Nat.ceil (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10)))
  have hk₀10 : 10 ≤ k₀ := le_max_left _ _
  have hk₀_prop : ∀ k : ℕ, k₀ ≤ k →
      (Real.log (2 * (L : ℝ) + 1) + 1 ≤ (0.5 : ℝ) * (k : ℝ)) ∧
      (Real.log (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) ≤ (k : ℝ)) ∧
      ((T₀ : ℝ) * Real.log (2 * (L : ℝ) + 1) ≤ (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) ∧
      (Real.log (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) ≤ 2 * (k : ℝ)) := by
    intro k hk
    have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
    have hkN₁ : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hkA : 2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10 ≤ (k : ℝ) := by
      have h1 : Nat.ceil (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10) ≤ k :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk : (D_deg : ℝ) * Real.log (k : ℝ) ≤ (0.5 : ℝ) * (k : ℝ) := by
      have hsq : 4 * (D_deg : ℝ) ≤ Real.sqrt (k : ℝ) := by
        have h1 : ((4 * D_deg + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) := by
          have : (4 * D_deg + 1) ^ 2 ≤ k := hkN₁
          exact_mod_cast this
        have h2 : ((4 * D_deg + 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
          exact Real.sqrt_le_sqrt h1
        push_cast at h2; linarith
      have hlog_sq := real_log_le_two_sqrt hk_pos
      have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have hsqrt_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hDnn : (0 : ℝ) ≤ (D_deg : ℝ) := Nat.cast_nonneg D_deg
      nlinarith only [hsq, hlog_sq, hsqrt_sq, hsqrt_nn, hDnn]
    have hA1 : A1 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_right (0 : ℝ) A1
      have h2 := le_max_left (0 : ℝ) A2
      have h3 := le_max_left (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hA2 : A2 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_left (0 : ℝ) A1
      have h2 := le_max_right (0 : ℝ) A2
      have h3 := le_max_left (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hA3 : A3 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_left (0 : ℝ) A1
      have h2 := le_max_left (0 : ℝ) A2
      have h3 := le_max_right (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    refine ⟨hA1, ?_, ?_, ?_⟩
    · have hle : 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) ≤
          (20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * (k : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h1 : (c₀ : ℝ) * (k : ℝ) + 1 ≤ ((c₀ : ℝ) + 1) * (k : ℝ) := by
          have : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg c₀
          nlinarith only [hk1, this]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow] at h2
        have h3 : 0 ≤ 20 * ((L : ℝ) + 1) ^ (2 * n) := by positivity
        nlinarith only [h2, h3]
      calc Real.log (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n))
          ≤ Real.log ((20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * (k : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hle
        _ = A2 + 2 * Real.log (k : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
        _ ≤ (0.5 : ℝ) * (k : ℝ) + (D_deg : ℝ) * Real.log (k : ℝ) := by
            have h2D : (2 : ℝ) ≤ (D_deg : ℝ) := by dsimp only [D_deg]; exact_mod_cast (by omega : 2 ≤ 2 * S + 4)
            nlinarith only [hA2, h2D, hlogk_nn]
        _ ≤ (k : ℝ) := by linarith only [hlogk]
    · rw [show (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ) = (T₀ : ℝ) * ((0.5 : ℝ) * (k : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (by dsimp only [A1] at hA1; linarith only [hA1]) (Nat.cast_nonneg T₀)
    · have hfact :
          32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) =
          (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (L : ℝ))) *
            (k : ℝ) ^ (2 * S + 2) := by
        have h1 : (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S =
            (2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S * (k : ℝ) ^ (2 * S) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
          ring
        rw [h1, show 2 * S + 2 = 2 * S + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      rw [hfact, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hdeg_le : ((2 * S + 2 : ℕ) : ℝ) ≤ (D_deg : ℝ) := by
        dsimp only [D_deg]; exact_mod_cast (by omega : 2 * S + 2 ≤ 2 * S + 4)
      have hmul := mul_le_mul_of_nonneg_right hdeg_le hlogk_nn
      dsimp only [A3] at hA3
      linarith only [hA3, hmul, hlogk]
  change ∀ b : Fin (m + 1) → ℤ, 2 ≤ b (Fin.last m) →
    (∀ i, |b i| ≤ b (Fin.last m)) →
    Real.exp (-(C_tot + 2) * ((k₀ : ℝ) + Real.log (b (Fin.last m) : ℝ))) ≤
      |∑ i : Fin (m + 1), (b i : ℝ) * Real.log (p i : ℝ)|
  intro b hb2 hb_le
  set b_n : ℤ := b (Fin.last m)
  have hbnR_ge2 : (2 : ℝ) ≤ (b_n : ℝ) := by exact_mod_cast hb2
  have hbn_pos : 0 < b_n := by omega
  have hbnR_pos : (0 : ℝ) < (b_n : ℝ) := by exact_mod_cast hbn_pos
  set D : ℝ := Real.log (b_n : ℝ)
  have hDnn : 0 ≤ D := Real.log_nonneg (by linarith only [hbnR_ge2])
  set k : ℕ := max k₀ ⌊D⌋₊
  have hk_ge : k₀ ≤ k := le_max_left _ _
  have hk10 : 10 ≤ k := le_trans hk₀10 hk_ge
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_le_D : (k : ℝ) ≤ (k₀ : ℝ) + D := by
    dsimp only [k]
    push_cast
    exact max_le (by linarith only [hDnn])
      ((Nat.floor_le hDnn).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hD_lt_k1 : D < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one D).trans_le (by exact_mod_cast Nat.add_le_add_right (le_max_right k₀ ⌊D⌋₊) 1)
  have hD_le_15k : D ≤ (1.5 : ℝ) * (k : ℝ) := by
    have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    linarith only [hD_lt_k1, this]
  obtain ⟨hlog2L, hlogU2, hT0log2L, hlogErr⟩ := hk₀_prop k hk_ge
  set Λ : ℝ := ∑ i : Fin n, (b i : ℝ) * Real.log (p i : ℝ)
  set Λ' : ℝ := Λ / (b_n : ℝ)
  have hΛ'abs : |Λ'| = |Λ| / (b_n : ℝ) := by rw [abs_div, abs_of_pos hbnR_pos]
  
  by_contra hlt_contra
  push Not at hlt_contra
  change |Λ| < Real.exp (-(C_tot + 2) * ((k₀ : ℝ) + D)) at hlt_contra
  have hΛ'_lt : |Λ'| < Real.exp (-(C_tot + 2) * (k : ℝ)) := by
    have h1 : |Λ'| ≤ |Λ| := by
      rw [hΛ'abs]; exact div_le_self (abs_nonneg _) (by linarith only [hbnR_ge2])
    have h2 : Real.exp (-(C_tot + 2) * ((k₀ : ℝ) + D)) ≤ Real.exp (-(C_tot + 2) * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr; nlinarith only [hCtot_pos, hk_le_D]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt_contra h2)
  
  set h₀ : ℕ := c_h * k
  have hh₀1 : 1 ≤ h₀ := Nat.mul_pos hc_h1 hk_pos
  set L₀ : ℕ := c₀ * k
  have hL₀1 : 1 ≤ L₀ := Nat.mul_pos hc₀1 hk_pos

  let EqIdx := Fin h₀ × {t : Fin n → Fin (T₀ + 1) // ∑ i : Fin n, (t i).val ≤ T₀}
  have hcard_Eq : Fintype.card EqIdx ≤ h₀ * (T₀ + 1) ^ n := by
    dsimp only [EqIdx]
    rw [Fintype.card_prod, Fintype.card_fin]
    apply Nat.mul_le_mul_left h₀
    have hsub := Fintype.card_subtype_le (fun t : Fin n → Fin (T₀ + 1) => ∑ i : Fin n, (t i).val ≤ T₀)
    simpa [Fintype.card_fun, Fintype.card_fin] using hsub
  have hcard_Idx : Fintype.card (Idx L₀ L m) = (L₀ + 1) * (L + 1) ^ n := by
    simp [Idx, Fintype.card_prod, Fintype.card_fin, n]
  have hcard_pos : 0 < Fintype.card (Idx L₀ L m) := by rw [hcard_Idx]; positivity
  have h2card : 2 * Fintype.card EqIdx ≤ Fintype.card (Idx L₀ L m) := by
    have hT0L : T₀ + 1 ≤ (K * s_ratio + 1) * L := by
      have : T₀ = K * s_ratio * L := by dsimp only [T₀, S]; ring
      rw [this, add_mul, one_mul]
      exact Nat.add_le_add_left hL1 _
    have hc0_ge : 2 * c_h * (K * s_ratio + 1) ^ n ≤ c₀ := by
      dsimp only [c₀]
      exact Nat.mul_le_mul_right ((K * s_ratio + 1) ^ n) (Nat.mul_le_mul_right c_h (by norm_num : 2 ≤ 4))
    calc 2 * Fintype.card EqIdx
        ≤ 2 * (h₀ * (T₀ + 1) ^ n) := Nat.mul_le_mul_left 2 hcard_Eq
      _ ≤ 2 * (h₀ * ((K * s_ratio + 1) * L) ^ n) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h₀ (Nat.pow_le_pow_left hT0L n))
      _ = (2 * c_h * (K * s_ratio + 1) ^ n) * (k * L ^ n) := by
          dsimp only [h₀]; rw [mul_pow]; ring
      _ ≤ c₀ * (k * L ^ n) := Nat.mul_le_mul_right _ hc0_ge
      _ = L₀ * L ^ n := by dsimp only [L₀]; ring
      _ ≤ (L₀ + 1) * (L + 1) ^ n :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ L) n)
      _ = Fintype.card (Idx L₀ L m) := hcard_Idx.symm
  
  have hmat_exists : ∀ (eq : EqIdx) (idx : Idx L₀ L m), ∃ z : ℤ,
      (z : ℚ) =
        ((Nat.lcmUpto k : ℚ) ^ (eq.2.1 0).val) *
        ((b_n : ℚ) ^ (∑ r : Fin m, (eq.2.1 (Fin.succ r)).val)) *
        ((Polynomial.hasseDeriv (eq.2.1 0).val (feldmanPoly k idx.1.val)).eval ((eq.1.val + 1 : ℕ) : ℚ) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (eq.2.1 (Fin.succ r)).val) *
          (∏ i : Fin n, ((p i : ℚ) ^ (idx.2 i).val) ^ (eq.1.val + 1))) := by
    intro eq idx
    obtain ⟨zF, hzF⟩ := lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int hk_pos idx.1.val (eq.2.1 0).val (eq.1.val + 1)
    refine ⟨zF * (∏ r : Fin m, (gammaInt b idx r) ^ (eq.2.1 (Fin.succ r)).val) *
        (∏ i : Fin n, ((p i : ℤ) ^ (idx.2 i).val) ^ (eq.1.val + 1)), ?_⟩
    have hpg : ((b_n : ℚ) ^ (∑ r : Fin m, (eq.2.1 (Fin.succ r)).val)) *
        (∏ r : Fin m, (gammaRat b idx r) ^ (eq.2.1 (Fin.succ r)).val) =
        ∏ r : Fin m, ((gammaInt b idx r : ℚ) ^ (eq.2.1 (Fin.succ r)).val) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro r _
      rw [← mul_pow, bn_mul_gammaRat (ne_of_gt hbn_pos) idx r]
    simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
    rw [hzF, ← hpg]
    ring
  choose Amat hAmat using hmat_exists
  
  set Hmat : ℕ := Nat.ceil (Real.exp (M₀ * (k : ℝ)))
  have hAmat_bound : ∀ eq idx, (Amat eq idx).natAbs ≤ Hmat := by
    intro eq idx
    have hreal : |(Amat eq idx : ℝ)| ≤ Real.exp (M₀ * (k : ℝ)) := by
      have hα_sum : ∑ i : Fin (m + 1), Real.log (p i : ℝ) ≤ α := hα_sum
      exact baker_matrix_entry_bound hk_pos rfl p hp_pr hbn_pos hb_le hα_sum hlog2L hD_lt_k1
        (show eq.1.val + 1 ≤ c_h * k from eq.1.isLt) eq.2.2 idx (Amat eq idx) (hAmat eq idx)
    have hnatR : ((Amat eq idx).natAbs : ℝ) ≤ (Hmat : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      exact le_trans hreal (Nat.le_ceil _)
    exact_mod_cast hnatR
  
  obtain ⟨c, hc_ne, hc_bound, hc_zero⟩ := siegel_lemma Amat Hmat hAmat_bound hcard_pos h2card
  set Cmax : ℝ := ((2 * Fintype.card (Idx L₀ L m) * Hmat + 1 : ℕ) : ℝ)
  have hCmax_nn : 0 ≤ Cmax := Nat.cast_nonneg _
  have hc_abs : ∀ idx, |(c idx : ℝ)| ≤ Cmax := by
    intro idx
    have hnat : ((c idx).natAbs : ℝ) ≤ Cmax := by
      dsimp only [Cmax]; exact_mod_cast hc_bound idx
    rwa [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs] at hnat
  have hUCmax : (Fintype.card (Idx L₀ L m) : ℝ) * Cmax ≤ Real.exp ((M₀ + 1) * (k : ℝ)) := by
    have hHmat_le : (Hmat : ℝ) ≤ 2 * Real.exp (M₀ * (k : ℝ)) := by
      have h1 : (Hmat : ℝ) < Real.exp (M₀ * (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ Real.exp (M₀ * (k : ℝ)) := Real.one_le_exp (by positivity)
      linarith only [h1, h2]
    have hcardR : (Fintype.card (Idx L₀ L m) : ℝ) = ((c₀ : ℝ) * (k : ℝ) + 1) * ((L : ℝ) + 1) ^ n := by
      rw [hcard_Idx]; dsimp only [L₀]; push_cast; rfl
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (Idx L₀ L m) : ℝ) := by exact_mod_cast hcard_pos
    have hpoly_le : (Fintype.card (Idx L₀ L m) : ℝ) * Cmax ≤
        (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * Real.exp (M₀ * (k : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (M₀ * (k : ℝ)) := Real.one_le_exp (by positivity)
      have hC : Cmax ≤ 5 * (Fintype.card (Idx L₀ L m) : ℝ) * Real.exp (M₀ * (k : ℝ)) := by
        dsimp only [Cmax]; push_cast
        have h1 : (1 : ℝ) ≤ (Fintype.card (Idx L₀ L m) : ℝ) * Real.exp (M₀ * (k : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hcard_ge1 hexp1
        have h2 := mul_le_mul_of_nonneg_left hHmat_le (show (0 : ℝ) ≤ 2 * (Fintype.card (Idx L₀ L m) : ℝ) by positivity)
        linarith only [h1, h2]
      have hsq : (Fintype.card (Idx L₀ L m) : ℝ) * (Fintype.card (Idx L₀ L m) : ℝ) =
          ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) := by
        rw [hcardR, two_mul, pow_add]; ring
      calc (Fintype.card (Idx L₀ L m) : ℝ) * Cmax
          ≤ (Fintype.card (Idx L₀ L m) : ℝ) * (5 * (Fintype.card (Idx L₀ L m) : ℝ) * Real.exp (M₀ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hC (by positivity)
        _ = 5 * (((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * Real.exp (M₀ * (k : ℝ)) := by
            rw [← hsq]; ring
        _ ≤ 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) * Real.exp (M₀ * (k : ℝ)) := by
            have hnn : 0 ≤ ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) * Real.exp (M₀ * (k : ℝ)) := by
              positivity
            linarith only [hnn]
    have h20 : 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) ≤ Real.exp (k : ℝ) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact hlogU2
    calc (Fintype.card (Idx L₀ L m) : ℝ) * Cmax
        ≤ Real.exp (k : ℝ) * Real.exp (M₀ * (k : ℝ)) :=
          le_trans hpoly_le (mul_le_mul_of_nonneg_right h20 (by positivity))
      _ = Real.exp ((M₀ + 1) * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  
  have hbase : ∀ s ∈ Finset.Icc 1 h₀, ∀ t : Fin n → ℕ, (∑ i, t i) ≤ T₀ →
      Psi k p b c t s = 0 := by
    intro s hs t ht
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsh : s ≤ h₀ := (Finset.mem_Icc.mp hs).2
    let eq : EqIdx :=
      (⟨s - 1, by omega⟩,
       ⟨fun i => ⟨t i, by
          have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega⟩,
        by simpa using ht⟩)
    have hz : ∑ idx : Idx L₀ L m, Amat eq idx * c idx = 0 := hc_zero eq
    have hq : ((Nat.lcmUpto k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
        Psi k p b c t s = 0 := by
      unfold Psi
      rw [Finset.mul_sum]
      have hsum_eq : ∑ idx : Idx L₀ L m,
            ((Nat.lcmUpto k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
            ((c idx : ℚ) *
              (Polynomial.hasseDeriv (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
              (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
              (∏ i : Fin n, ((p i : ℚ) ^ (idx.2 i).val) ^ s)) =
          ∑ idx : Idx L₀ L m, (Amat eq idx : ℚ) * (c idx : ℚ) := by
        apply Finset.sum_congr rfl
        intro idx _
        have hA := hAmat eq idx
        have hs_eq : eq.1.val + 1 = s := by dsimp only [eq]; omega
        have ht_eq : ∀ i, (eq.2.1 i).val = t i := fun _ => rfl
        simp only [hs_eq, ht_eq] at hA
        rw [hA]; ring
      rw [hsum_eq]
      have hzQ : (∑ idx : Idx L₀ L m, (Amat eq idx : ℚ) * (c idx : ℚ)) =
          ((∑ idx : Idx L₀ L m, Amat eq idx * c idx : ℤ) : ℚ) := by push_cast; rfl
      rw [hzQ, hz, Int.cast_zero]
    have hdenQ : ((Nat.lcmUpto k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) ≠ 0 := by
      have h1 : (Nat.lcmUpto k : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcmUpto_pos k).ne'
      have h2 : (b_n : ℚ) ≠ 0 := by exact_mod_cast hbn_pos.ne'
      positivity
    exact (mul_eq_zero.mp hq).resolve_left hdenQ
  
  have h65α : 65 * α * (L : ℝ) ≤ (0.55 : ℝ) * (S : ℝ) := by
    have hS_eq : (S : ℝ) = (s_ratio : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
    rw [hS_eq]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith only [hs_ratio_ge, hL0, hα_ge1]
  have hextrap : ∀ j : ℕ, j ≤ K →
      ∀ s ∈ Finset.Icc 1 (2 ^ j * h₀), ∀ t : Fin n → ℕ, (∑ i, t i) ≤ (K - j) * S →
      Psi k p b c t s = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ s hs t ht
      simp only [pow_zero, one_mul, Nat.sub_zero] at hs ht
      exact hbase s hs t ht
    | succ j ih =>
      intro hjK
      exact baker_extrap_step hk_pos hL1 hS1 hc_h1 hjK rfl rfl rfl p hp_pr hbn_pos hb_le hD_le_15k
        hα_ge1 hα_sum hαm_le h65α rfl rfl hCtot_pos hpoly_S_dom hT0log2L hlogErr
        (by rw [← hΛ'abs]; exact hΛ'_lt) c hCmax_nn hc_abs hUCmax (ih (by omega))
  
  have hvan_K : ∀ s ∈ Finset.Icc 1 ((L₀ + 1) * Fintype.card (Fin n → Fin (L + 1))),
      Psi k p b c (fun _ => 0) s = 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_hi : s ≤ 2 ^ K * h₀ := by
      have h1 := (Finset.mem_Icc.mp hs).2
      simp only [Fintype.card_fun, Fintype.card_fin] at h1
      have hL0_le : L₀ + 1 ≤ 2 * c₀ * k := by
        have h2L : L₀ + 1 ≤ 2 * L₀ := by omega
        calc L₀ + 1 ≤ 2 * L₀ := h2L
          _ = 2 * c₀ * k := by dsimp only [L₀]; ring
      have hdom : (L₀ + 1) * (L + 1) ^ n ≤ 2 ^ K * h₀ := by
        calc (L₀ + 1) * (L + 1) ^ n
            ≤ (2 * c₀ * k) * (L + 1) ^ n := Nat.mul_le_mul_right _ hL0_le
          _ = (8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n) * h₀ := by
              dsimp only [c₀, h₀]; ring
          _ ≤ 2 ^ K * h₀ := Nat.mul_le_mul_right h₀ hK_dom
      exact le_trans h1 hdom
    exact hextrap K le_rfl s (Finset.mem_Icc.mpr ⟨hs1, hs_hi⟩) (fun _ => 0) (by simp)
  
  let ω : (Fin n → Fin (L + 1)) → ℕ := fun μ => ∏ i : Fin n, p i ^ (μ i).val
  have hω_inj : Function.Injective ω := by
    intro μ ν heq
    have h := hp_ind heq
    funext i
    exact Fin.ext (congrFun h i)
  have hω_pos : ∀ μ, 0 < ω μ := fun μ => Finset.prod_pos fun i _ => pow_pos (zero_lt_one.trans (hp_pr i)) _
  let Q : (Fin n → Fin (L + 1)) → Polynomial ℚ :=
    fun μ => ∑ l₀ : Fin (L₀ + 1), C (c (l₀, μ) : ℚ) * feldmanPoly k l₀.val
  have hQ_deg : ∀ μ, (Q μ).natDegree ≤ L₀ := by
    intro μ
    refine le_trans (Polynomial.natDegree_sum_le Finset.univ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le L₀, fun l₀ _ => ?_⟩
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [natDegree_feldmanPoly hk_pos]
    exact Nat.lt_succ_iff.mp l₀.isLt
  have hvan_Q : ∀ s ∈ Finset.Icc 1 ((L₀ + 1) * Fintype.card (Fin n → Fin (L + 1))),
      ∑ μ : Fin n → Fin (L + 1), (Q μ).eval (s : ℚ) * (ω μ : ℚ) ^ s = 0 := by
    intro s hs
    have hPsi0 := hvan_K s hs
    rw [← hPsi0]
    unfold Psi
    simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro μ _
    dsimp only [Q, ω]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l₀ _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_prod, Finset.prod_pow]
    simp only [Nat.cast_pow]; rfl
  have hQ_all_zero := exp_poly_zero_of_zero_on_Icc ω hω_inj hω_pos L₀ Q hQ_deg hvan_Q
  obtain ⟨⟨l₀_ne, μ_ne⟩, hne⟩ := hc_ne
  have hQne : Q μ_ne ≠ 0 :=
    sum_feldmanPoly_ne_zero hk_pos (fun l₀ => (c (l₀, μ_ne) : ℚ)) ⟨l₀_ne, by exact_mod_cast hne⟩
  exact hQne (hQ_all_zero μ_ne)

end A396857.BakerFeldman

namespace A396857

open OMA.S_oeis_a396857

private theorem tower_one (a : ℕ) : tower a 1 = a := by simp [tower]
private theorem tower_two (a : ℕ) : tower a 2 = a ^ a := by simp [tower]

-- adapted from `tet_lt_succ` in proofs/oeis-a376446.lean.
private theorem tower_lt_succ {a : ℕ} (ha : 2 ≤ a) (h : ℕ) :
    tower a h < tower a (h + 1) := by
  induction h with
  | zero => simpa [tower] using (show 1 < a by omega)
  | succ h ih =>
    exact Nat.pow_lt_pow_right (by omega) ih

private theorem tower_mono_height {a : ℕ} (ha : 2 ≤ a) : Monotone (tower a) :=
  (strictMono_nat_of_lt_succ (tower_lt_succ ha)).monotone

private theorem tower_mono_base {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (h : ℕ) :
    tower a h ≤ tower b h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    exact (Nat.pow_le_pow_left hab _).trans (Nat.pow_le_pow_right (by omega) ih)

private theorem smallTowers_realized {x : ℕ} (hx : x ∈ smallTowers) :
    ∃ a h : ℕ, 2 ≤ a ∧ 2 ≤ h ∧ tower a h = x := by
  simp only [smallTowers, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨3, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨4, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨5, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨6, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨2, 4, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨7, 2, by decide, by decide, by norm_num [tower]⟩
  · exact ⟨8, 2, by decide, by decide, by norm_num [tower]⟩

private theorem self_pow_mem {a : ℕ} (ha : 2 ≤ a) (ha8 : a ≤ 8) :
    a ^ a ∈ smallTowers := by
  interval_cases a <;> norm_num [smallTowers]

private theorem self_pow_succ_gap {a : ℕ} (ha : 8 ≤ a) :
    a ^ a + 16777213 ≤ (a + 1) ^ (a + 1) := by
  have h8 : 16777216 ≤ a ^ a := by
    have h := tower_mono_base (a := 8) (by decide) ha 2
    norm_num [tower_two] at h
    exact h
  have hb : 2 * a ^ a ≤ (a + 1) * (a + 1) ^ a :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) a)
  rw [← pow_succ'] at hb
  omega

private theorem self_pow_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a < b) (hd : Nat.dist (a ^ a) (b ^ b) ≤ 16777212) :
    a ^ a ∈ smallTowers ∧ b ^ b ∈ smallTowers := by
  have hb8 : b ≤ 8 := by
    by_contra! hb8
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h0 := tower_mono_base ha (b := c) (by omega) 2
    rw [tower_two, tower_two] at h0
    have h1 := self_pow_succ_gap (a := c) (by omega)
    have hl : a ^ a ≤ (c + 1) ^ (c + 1) := by omega
    rw [Nat.dist_eq_sub_of_le hl] at hd
    omega
  exact ⟨self_pow_mem ha (by omega), self_pow_mem hb hb8⟩

private theorem bounded_tower {a h : ℕ} (ha : 2 ≤ a) (hh : 2 ≤ h)
    (ht : tower a h ≤ 33554428) : tower a h ∈ smallTowers := by
  by_cases h2 : h = 2
  · subst h
    rw [tower_two] at ht ⊢
    apply self_pow_mem ha
    by_contra! ha9
    have h9 := tower_mono_base (a := 9) (by decide) ha9 2
    norm_num [tower_two] at h9
    omega
  · have ha2 : a = 2 := by
      by_contra! ha2
      have h3 := (tower_mono_base (a := 3) (by decide) (b := a) (by omega) 3).trans
        (tower_mono_height ha (show 3 ≤ h by omega))
      norm_num [tower] at h3
      omega
    subst a
    have hh4 : h ≤ 4 := by
      by_contra! hh4
      have h5 := tower_mono_height ha (show 5 ≤ h by omega)
      have hp : 2 ^ 26 ≤ tower 2 5 := by
        have he : 26 ≤ tower 2 4 := by decide
        exact Nat.pow_le_pow_right (by decide) he
      norm_num at hp
      omega
    interval_cases h <;> norm_num [tower, smallTowers]

private theorem small_result (d : ℕ) (hd : d ≤ 16777212) (a b h k : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : 2 ≤ h) (hk : 2 ≤ k)
    (heq : Nat.dist (tower a h) (tower b k) = d)
    (hsmall : min (tower a h) (tower b k) ≤ 16777216) :
    ∃ x ∈ smallTowers, ∃ y ∈ smallTowers, Nat.dist x y = d := by
  have hboth : tower a h ≤ 33554428 ∧ tower b k ≤ 33554428 := by
    rcases le_total (tower a h) (tower b k) with hle | hle
    · rw [min_eq_left hle] at hsmall
      rw [Nat.dist_eq_sub_of_le hle] at heq
      omega
    · rw [min_eq_right hle] at hsmall
      rw [Nat.dist_eq_sub_of_le_right hle] at heq
      omega
  exact ⟨_, bounded_tower ha hh hboth.1, _, bounded_tower hb hk hboth.2, heq⟩

end A396857

namespace A396857

private theorem log_lt_one_two : Real.log 2 < 1 :=
  Real.log_two_lt_d9.trans (by norm_num)

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9

private theorem log_nat_le (n : ℕ) : Real.log (n : ℝ) ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact BakerFeldman.real_log_le_self_of_pos (by positivity)

private theorem power_bound (r : ℕ) (hr : 10 ≤ r) : 987 + 44 * (r - 10) ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

private theorem log_compare {r B : ℕ} (hr : 10 ≤ r) (hB : 2 ^ 2 ^ r ≤ B) :
    4 * 2 ^ (8 * (60 + 5 * r) + 4 * r + 65) ≤ B := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  refine (Nat.pow_le_pow_right (by decide) ?_).trans hB
  have h := power_bound r hr
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem baker_two {r : ℕ} (hr : 10 ≤ r) (p : Fin 2 → ℕ) (hp : ∀ i, 1 < p i)
    (hind : Function.Injective (fun μ : Fin 2 → ℕ => ∏ i, p i ^ μ i))
    (b : Fin 2 → ℤ) (hB2 : 2 ≤ b 1) (hBmax : ∀ i, |b i| ≤ b 1)
    (hα : ∑ i, Real.log (p i : ℝ) ≤ (2 : ℝ) ^ (r + 3))
    (hD : Real.log (b 1 : ℝ) ≤ (2 : ℝ) ^ (r + 1)) :
    Real.exp (-(2 : ℝ) ^ (8 * (60 + 5 * r) + 4 * r + 65)) ≤
      |∑ i, (b i : ℝ) * Real.log (p i : ℝ)| := by
  set u : ℕ := 60 + 5 * r
  set sr : ℕ := 2 ^ (r + 10)
  set α : ℝ := (2 : ℝ) ^ (r + 3)
  have hu : 1 ≤ u := by omega
  have hu_le : u ≤ 2 ^ r := by have := power_bound r hr; omega
  have hsr : 1 ≤ sr := Nat.succ_le_of_lt (show 0 < sr by positivity)
  have hα_one : 1 ≤ α := one_le_pow₀ (by norm_num)
  have hαsr : 128 * α = (sr : ℝ) := by
    dsimp only [sr, α]
    push_cast
    rw [show r + 10 = r + 3 + 7 by omega, pow_add]
    ring
  have hpoly : (max (8 * 2 ^ (1 + 1) * (2 * (1 + 1) * sr + 1) ^ (1 + 1))
        (200000 * (1 + 1) * (2 * (1 + 1) * sr + 1) ^ (1 + 1)) + 100) *
          u ^ (1 + 2) ≤ 2 ^ u := by
    change (max (32 * (4 * sr + 1) ^ 2) (400000 * (4 * sr + 1) ^ 2) + 100) * u ^ 3 ≤ _
    have hq : 1 ≤ (4 * sr + 1) ^ 2 := Nat.succ_le_of_lt (show 0 < (4 * sr + 1) ^ 2 by positivity)
    have h₁ : max (32 * (4 * sr + 1) ^ 2) (400000 * (4 * sr + 1) ^ 2) + 100 ≤
        524288 * (4 * sr + 1) ^ 2 := by
      rw [max_eq_right (Nat.mul_le_mul_right _ (by decide))]
      omega
    have h₂ : (4 * sr + 1) ^ 2 ≤ (8 * sr) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (max (32 * (4 * sr + 1) ^ 2) (400000 * (4 * sr + 1) ^ 2) + 100) * u ^ 3
      _ ≤ (524288 * (8 * sr) ^ 2) * (2 ^ r) ^ 3 :=
        Nat.mul_le_mul (h₁.trans (Nat.mul_le_mul_left _ h₂)) (Nat.pow_le_pow_left hu_le _)
      _ = 2 ^ (45 + 5 * r) := by
        dsimp only [sr]
        rw [show (524288 : ℕ) = 2 ^ 19 by decide, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add,
          ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
  set L : ℕ := 2 ^ u
  set K : ℕ := 4 * u
  set S : ℕ := sr * L
  set T : ℕ := K * S
  set J : ℕ := 32 * K
  set W : ℕ := 4 * J * (K * sr + 1) ^ 2
  set P : ℝ := 2 ^ K
  set s : ℝ := (S : ℝ)
  set j : ℝ := (J : ℝ)
  set w : ℝ := (W : ℝ)
  set Lr : ℝ := (L : ℝ)
  set Tr : ℝ := (T : ℝ)
  have hL : 1 ≤ L := Nat.succ_le_of_lt (show 0 < L by positivity)
  have hS : 1 ≤ S := Nat.succ_le_of_lt (show 0 < S by positivity)
  have hs2 : 2 ≤ s := by
    have h : 2 ≤ L := by
      exact Nat.pow_le_pow_right (hx := (by decide : 0 < 2)) hu
    change (2 : ℝ) ≤ (S : ℝ)
    exact_mod_cast h.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < sr))
  have hJ : 1 ≤ J := by omega
  have hKJ : K ≤ J := by omega
  have hJW : J ≤ W := by
    change J ≤ 4 * J * (K * sr + 1) ^ 2
    rw [mul_comm 4 J, mul_assoc]
    exact Nat.le_mul_of_pos_right J (by positivity)
  have hWL : W ≤ L := by
    have he : K * sr + 1 ≤ (4 * sr + 1) * u := by
      dsimp only [K]
      rw [add_mul, one_mul, mul_right_comm 4 sr]
      exact Nat.add_le_add_left hu _
    change W ≤ 2 ^ u
    refine le_trans ?_ hpoly
    change W ≤ (max (32 * (4 * sr + 1) ^ 2) (400000 * (4 * sr + 1) ^ 2) + 100) * u ^ 3
    calc W ≤ (4 * J) * (((4 * sr + 1) * u) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
      _ = (512 * (4 * sr + 1) ^ 2) * u ^ 3 := by dsimp only [J, K]; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (show 512 ≤ 400000 by decide +kernel)).trans
          ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hLS : L ≤ S := Nat.le_mul_of_pos_left _ (by omega)
  have hj : 1 ≤ j := by change (1 : ℝ) ≤ (J : ℝ); exact_mod_cast hJ
  have hw : w ≤ s := by change (W : ℝ) ≤ (S : ℝ); exact_mod_cast hWL.trans hLS
  have hjS : j ≤ s := by change (J : ℝ) ≤ (S : ℝ); exact_mod_cast hJW.trans (hWL.trans hLS)
  have hKS : (K : ℝ) ≤ s := by change (K : ℝ) ≤ (S : ℝ); exact_mod_cast hKJ.trans (hJW.trans (hWL.trans hLS))
  have hLr : 1 ≤ Lr := by change (1 : ℝ) ≤ (L : ℝ); exact_mod_cast hL
  have hLrS : Lr ≤ s := by change (L : ℝ) ≤ (S : ℝ); exact_mod_cast hLS
  have hTr : Tr = (K : ℝ) * s := by simp [Tr, T, s]
  have hTrS : Tr ≤ s ^ 2 := by rw [hTr]; nlinarith only [hKS, hs2]
  have hαL : α * Lr ≤ s := by
    have hα_le_sr : α ≤ (sr : ℝ) := by linarith only [hαsr, hα_one]
    simpa [Lr, s, S, Nat.cast_mul] using mul_le_mul_of_nonneg_right hα_le_sr (by positivity : 0 ≤ (L : ℝ))
  have hαS : α ≤ s := by nlinarith only [hαL, hLr, hα_one]
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have logP : Real.log P ≤ s := by
    rw [show P = (2 : ℝ) ^ K by rfl, Real.log_pow]
    exact (mul_le_of_le_one_right (by positivity) log_lt_one_two.le).trans hKS
  have logj : Real.log j ≤ s := (log_nat_le J).trans hjS
  have logs : Real.log s ≤ s := log_nat_le S
  have logL : Real.log Lr ≤ s := (log_nat_le L).trans hLrS
  have hlog1 : Real.log (Real.exp 1 * (j + 2)) ≤ 3 * s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have h := BakerFeldman.real_log_le_self_of_pos (show 0 < j + 2 by positivity)
    linarith
  have hlog2 : Real.log (Real.exp 1 * (32 * P * j + 2)) ≤ 64 * s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have hle : 32 * P * j + 2 ≤ 64 * P * j := by nlinarith only [hP, hj]
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
    have h64 : Real.log 64 ≤ 6 := by
      have he : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
      rw [he, Real.log_pow]
      norm_num
      linarith only [log_lt_one_two]
    linarith only [h, h64, logP, logj, hs2]
  set M₀ := 7.5 * Tr + (w + 1) * Real.log (Real.exp 1 * (j + 2)) + α * Lr * j
  set C := M₀ + 10 * Tr + 2 * (w + 1) * Real.log (Real.exp 1 * (32 * P * j + 2)) +
    α * Lr * P * j + 3 * P * j * s + 22
  have hc : C ≤ P * (64 * s) ^ 2 := by
    have hw2 : w + 1 ≤ 2 * s := by linarith only [hw, hs2]
    have h1 : (w + 1) * Real.log (Real.exp 1 * (j + 2)) ≤ 6 * s ^ 2 := by
      calc _ ≤ (w + 1) * (3 * s) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ ≤ _ := by nlinarith only [hw2, hs2]
    have h2 : 2 * (w + 1) * Real.log (Real.exp 1 * (32 * P * j + 2)) ≤ 256 * s ^ 2 := by
      calc _ ≤ 2 * (w + 1) * (64 * s) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ ≤ _ := by nlinarith only [hw2, hs2]
    have h3 : α * Lr * j ≤ s ^ 2 := by
      calc _ ≤ s * j := mul_le_mul_of_nonneg_right hαL (by positivity)
        _ ≤ _ := by nlinarith only [hjS, hs2]
    have h4 : α * Lr * P * j ≤ P * s ^ 2 := by
      calc _ = P * (α * Lr * j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 3 * P * j * s ≤ 3 * P * s ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hjS (show 0 ≤ 3 * P * s by positivity)
      nlinarith only [h]
    have h6 : s ^ 2 ≤ P * s ^ 2 := le_mul_of_one_le_left (by positivity) hP
    have h7 : 1 ≤ s ^ 2 := by nlinarith only [hs2]
    dsimp only [C, M₀]
    nlinarith only [h1, h2, h3, h4, h5, h6, h7, hTrS]
  set A1 := Real.log (2 * Lr + 1) + 1
  set A2 := Real.log (20 * (w + 1) ^ 2 * (Lr + 1) ^ (4 : ℕ))
  set A3 := Real.log (32 * P * j * s * ((2 * (P * j) ^ 2) ^ S) *
          ((Tr + α + 1) ^ S) * (2 * P * j * Lr))
  have hA1 : A1 ≤ 4 * s := by
    have h := BakerFeldman.real_log_le_self_of_pos (show 0 < 2 * Lr + 1 by positivity)
    dsimp only [A1]
    linarith only [h, hLrS, hs2]
  have hA2 : A2 ≤ 32 * s := by
    dsimp only [A2]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have h20 := BakerFeldman.real_log_le_self_of_pos (show (0 : ℝ) < 20 by norm_num)
    have hw1 := BakerFeldman.real_log_le_self_of_pos (show 0 < w + 1 by positivity)
    have hL1 := BakerFeldman.real_log_le_self_of_pos (show 0 < Lr + 1 by positivity)
    norm_num
    linarith only [h20, hw1, hL1, hw, hLrS, hs2]
  have hA3 : A3 ≤ 40 * s ^ 2 := by
    have hsmall : Real.log (Tr + α + 1) ≤ 5 * s := by
      have hle : Tr + α + 1 ≤ 3 * s ^ 2 := by nlinarith only [hTrS, hαS, hs2]
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
      have h3 := BakerFeldman.real_log_le_self_of_pos (show (0 : ℝ) < 3 by norm_num)
      norm_num at h
      linarith only [h, h3, logs, hs2]
    have hbig : Real.log (2 * (P * j) ^ 2) ≤ 5 * s := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)]
      norm_num
      linarith only [log_lt_one_two, logP, logj, hs2]
    have hfirst : Real.log (32 * P * j * s) ≤ 32 + 3 * s := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      have h32 := BakerFeldman.real_log_le_self_of_pos (show (0 : ℝ) < 32 by norm_num)
      linarith only [h32, logP, logj, logs]
    have hlast : Real.log (2 * P * j * Lr) ≤ 1 + 3 * s := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      linarith only [log_lt_one_two, logP, logj, logL]
    dsimp only [A3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    change _ + s * _ + s * _ + _ ≤ _
    nlinarith only [hfirst, hlast, hsmall, hbig, hs2]
  set k0 := max 10 (max ((4 * (2 * S + 4) + 1) ^ 2)
    (Nat.ceil (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10)))
  have hk : (k0 : ℝ) ≤ (64 * s) ^ 2 := by
    simp only [k0, Nat.cast_max, Nat.cast_ofNat, max_le_iff]
    refine ⟨by nlinarith only [hs2], ?_, ?_⟩
    · push_cast
      change (4 * (2 * s + 4) + 1) ^ 2 ≤ (64 * s) ^ 2
      have hle : 4 * (2 * s + 4) + 1 ≤ 64 * s := by linarith only [hs2]
      exact pow_le_pow_left₀ (by positivity) hle 2
    · have hceil : Nat.ceil (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10) ≤ (64 * S) ^ 2 := by
        apply Nat.ceil_le.mpr
        push_cast
        change _ ≤ (64 * s) ^ 2
        have ha1 : max 0 A1 ≤ 4 * s := max_le (by positivity) hA1
        have ha2 : max 0 A2 ≤ 32 * s := max_le (by positivity) hA2
        have ha3 : max 0 A3 ≤ 40 * s ^ 2 := max_le (by positivity) hA3
        have hss : s ≤ s ^ 2 := by nlinarith only [hs2]
        nlinarith only [ha1, ha2, ha3, hss, hs2]
      change (Nat.ceil _ : ℝ) ≤ (64 * (S : ℝ)) ^ 2
      exact_mod_cast hceil
  have hDs : Real.log (b 1 : ℝ) ≤ s := by
    refine hD.trans ?_
    have h : (2 : ℝ) ^ (r + 1) ≤ sr := by
      dsimp only [sr]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (by change (sr : ℝ) ≤ (S : ℝ); exact_mod_cast (Nat.le_mul_of_pos_right sr (by omega : 0 < L)))
  have hDn : 0 ≤ Real.log (b 1 : ℝ) := Real.log_nonneg (by exact_mod_cast (show (1 : ℤ) ≤ b 1 by omega))
  have hsum : (k0 : ℝ) + Real.log (b 1 : ℝ) ≤ 2 * (64 * s) ^ 2 := by nlinarith only [hk, hDs, hs2]
  have hmul := mul_le_mul hc hsum (by positivity : 0 ≤ (k0 : ℝ) + Real.log (b 1 : ℝ))
    (by positivity : 0 ≤ P * (64 * s) ^ 2)
  have hval : P * (64 * s) ^ 2 * (2 * (64 * s) ^ 2) = (2 : ℝ) ^ (8 * u + 4 * r + 65) := by
    dsimp only [P, K, s, S, sr, L]
    push_cast
    have hs : (64 : ℝ) * ((2 : ℝ) ^ (r + 10) * (2 : ℝ) ^ u) = (2 : ℝ) ^ (u + r + 16) := by
      have he : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [he, ← mul_assoc, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hs, ← pow_mul]
    calc _ = (2 : ℝ) ^ (4 * u) * ((2 : ℝ) ^ ((u + r + 16) * 2)) *
        ((2 : ℝ) ^ 1 * (2 : ℝ) ^ ((u + r + 16) * 2)) := by rw [pow_one]
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hcore := BakerFeldman.baker_feldman_core (m := 1) (by decide) p hp hind α
    hα_one hα sr u hsr hαsr.le hu hpoly b hB2 hBmax
  have hcore' : Real.exp (-C * ((k0 : ℝ) + Real.log (b 1 : ℝ))) ≤
      |∑ i, (b i : ℝ) * Real.log (p i : ℝ)| := by
    have he : C = M₀ + 10 * Tr + 2 * (w + 1) * Real.log (Real.exp 1 * (32 * P * j + 2)) +
      α * Lr * P * j + 3 * P * j * s + 20 + 2 := by unfold C; ring
    rw [he]
    exact hcore
  refine le_trans (Real.exp_le_exp.mpr ?_) hcore'
  have hexp : C * ((k0 : ℝ) + Real.log (b 1 : ℝ)) ≤ (2 : ℝ) ^ (8 * u + 4 * r + 65) := hmul.trans_eq hval
  rw [neg_mul]
  exact neg_le_neg hexp

private theorem log_gap {x y M : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : Nat.dist x y ≤ M) :
    |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ (M : ℝ) / (min x y : ℕ) := by
  have aux {x y : ℕ} (hx : 0 < x) (hle : x ≤ y) (hgap : y ≤ x + M) :
      Real.log (y : ℝ) - Real.log (x : ℝ) ≤ (M : ℝ) / x := by
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hy' : (0 : ℝ) < y := by exact_mod_cast hx.trans_le hle
    have hm : (y : ℝ) ≤ (x : ℝ) + M := by exact_mod_cast hgap
    rw [← Real.log_div hy'.ne' hx'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    apply (sub_le_iff_le_add).mpr
    rw [show (M : ℝ) / x + 1 = ((M : ℝ) + x) / x by field_simp]
    exact div_le_div_of_nonneg_right (by linarith only [hm]) hx'.le
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hxy
    rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast h)))]
    exact aux hx h (by omega)
  · rw [Nat.dist_eq_sub_of_le_right h] at hxy
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast h)))]
    exact aux hy h (by omega)

private theorem coprime_log_independent {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) :
    Function.Injective (fun μ : Fin 2 → ℕ => ∏ i, (![a, b] : Fin 2 → ℕ) i ^ μ i) := by
  have le_exp {a b i j k l : ℕ} (ha : 1 < a) (hc : a.Coprime b)
      (h : a ^ i * b ^ j = a ^ k * b ^ l) : i ≤ k := by
    apply (Nat.pow_dvd_pow_iff_le_right ha).mp
    apply (hc.pow i l).dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_right _ _
  intro μ ν h
  simp only [Fin.prod_univ_two] at h
  change a ^ μ 0 * b ^ μ 1 = a ^ ν 0 * b ^ ν 1 at h
  have h0 := le_antisymm (le_exp ha hc h) (le_exp ha hc h.symm)
  rw [mul_comm (a ^ μ 0), mul_comm (a ^ ν 0)] at h
  have h1 := le_antisymm (le_exp hb hc.symm h) (le_exp hb hc.symm h.symm)
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem coprime_of_short_gap {a b e f : ℕ} (he : 24 ≤ e) (hf : 24 ≤ f)
    (hpos : 0 < Nat.dist (a ^ e) (b ^ f)) (hd : Nat.dist (a ^ e) (b ^ f) ≤ 16777212) :
    a.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show a.gcd b ≠ 1 by exact h)
  have hl : p ^ 24 ∣ a ^ e :=
    (pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd (hpd.trans (Nat.gcd_dvd_left a b)) e)
  have hr : p ^ 24 ∣ b ^ f :=
    (pow_dvd_pow p hf).trans (pow_dvd_pow_of_dvd (hpd.trans (Nat.gcd_dvd_right a b)) f)
  have hdist : p ^ 24 ∣ Nat.dist (a ^ e) (b ^ f) := by
    rcases le_total (a ^ e) (b ^ f) with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      exact Nat.dvd_sub hr hl
    · rw [Nat.dist_eq_sub_of_le_right hle]
      exact Nat.dvd_sub hl hr
  have hh := Nat.le_of_dvd hpos hdist
  have hlarge : 16777216 ≤ p ^ 24 :=
    (show 16777216 = (2 : ℕ) ^ 24 by decide) ▸ Nat.pow_le_pow_left hp.two_le 24
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem large_exp_excluded {a b e f : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hae : a ≤ e) (hbf : b ≤ f) (hef : e ≤ f) (hlarge : 2 ^ 1024 ≤ f)
    (hpos : 0 < Nat.dist (a ^ e) (b ^ f)) (hd : Nat.dist (a ^ e) (b ^ f) ≤ 16777212) :
    False := by
  set x := a ^ e
  set y := b ^ f
  set m := min x y
  have h200 : 200 ≤ f := (show 200 ≤ (2 : ℕ) ^ 1024 by decide +kernel).trans hlarge
  have hmax : 2 ^ f ≤ max x y := (Nat.pow_le_pow_left hb _).trans (le_max_right _ _)
  have hmin : 2 ^ (f - 1) ≤ m := by
    have hstep : 2 ^ f = 2 * 2 ^ (f - 1) := by
      rw [← pow_succ', show f - 1 + 1 = f by omega]
    have hmp : 16777212 ≤ 2 ^ (f - 1) :=
      (show 16777212 ≤ (2 : ℕ) ^ 24 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hdist : max x y ≤ m + 16777212 := by
      change Nat.dist x y ≤ 16777212 at hd
      rcases le_total x y with hxy | hyx
      · rw [Nat.dist_eq_sub_of_le hxy] at hd
        dsimp only [m]
        rw [max_eq_right hxy, min_eq_left hxy]
        omega
      · rw [Nat.dist_eq_sub_of_le_right hyx] at hd
        dsimp only [m]
        rw [max_eq_left hyx, min_eq_right hyx]
        omega
    omega
  have he24 : 24 ≤ e := by
    by_contra! he
    have hx : x ≤ 23 ^ 23 := (Nat.pow_le_pow_left (by omega : a ≤ 23) e).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hh : (2 : ℕ) ^ 128 ≤ m := (Nat.pow_le_pow_right (by decide) (by omega)).trans hmin
    have hlt : (23 : ℕ) ^ 23 < 2 ^ 128 := by decide +kernel
    exact (not_lt_of_ge (hh.trans (min_le_left x y))) (hx.trans_lt hlt)
  have hc := coprime_of_short_gap he24 (show 24 ≤ f by omega) hpos hd
  have hmn : 0 < m := (by positivity : 0 < 2 ^ (f - 1)).trans_le hmin
  have hfg : |(f : ℝ) * Real.log b - (e : ℝ) * Real.log a| ≤ (16777212 : ℝ) / (m : ℝ) := by
    have h := log_gap (x := x) (y := y) (M := 16777212) (by positivity) (by positivity) hd
    simpa only [x, y, m, Nat.cast_ofNat, Nat.cast_pow, Real.log_pow, abs_sub_comm] using h
  set r := Nat.log 2 (Nat.log 2 f)
  have hf0 : f ≠ 0 := by omega
  have hflog : 1024 ≤ Nat.log 2 f := Nat.le_log_of_pow_le (by decide) hlarge
  have hr : 10 ≤ r := Nat.le_log_of_pow_le (by decide) (by simpa using hflog)
  have hlo : 2 ^ 2 ^ r ≤ f := by
    have h := Nat.pow_log_le_self 2 (x := Nat.log 2 f) (by omega)
    exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self 2 hf0)
  have hhi : f < 2 ^ 2 ^ (r + 1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 f)
    exact (Nat.lt_pow_succ_log_self (by decide) f).trans_le
      (Nat.pow_le_pow_right (by decide) (by change Nat.log 2 f < 2 ^ (r + 1); exact h))
  have hflog : Real.log (f : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    have h := Real.log_lt_log (show (0 : ℝ) < f by positivity)
      (show (f : ℝ) < ((2 ^ 2 ^ (r + 1) : ℕ) : ℝ) by exact_mod_cast hhi)
    push_cast at h
    rw [Real.log_pow] at h
    push_cast at h
    exact h.le.trans (mul_le_of_le_one_right (by positivity) log_lt_one_two.le)
  have hα : Real.log (a : ℝ) + Real.log (b : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by
    have h1 := (Real.log_le_log (show (0 : ℝ) < a by positivity)
      (show (a : ℝ) ≤ f by exact_mod_cast hae.trans hef)).trans hflog
    have h2 := (Real.log_le_log (show (0 : ℝ) < b by positivity)
      (show (b : ℝ) ≤ f by exact_mod_cast hbf)).trans hflog
    rw [show r + 3 = r + 1 + 2 by omega, pow_add]
    norm_num
    linarith only [h1, h2, (show (0 : ℝ) ≤ 2 ^ (r + 1) by positivity)]
  have hbaker := baker_two hr (![a, b]) (by rw [Fin.forall_fin_two]; exact ⟨ha, hb⟩)
    (coprime_log_independent ha hb hc) (![-(e : ℤ), (f : ℤ)])
    (by change (2 : ℤ) ≤ (f : ℤ); exact_mod_cast (show 2 ≤ f by omega))
    (by
      rw [Fin.forall_fin_two]
      change |-(e : ℤ)| ≤ (f : ℤ) ∧ |(f : ℤ)| ≤ (f : ℤ)
      simp [abs_of_nonneg, hef])
    (by rw [Fin.sum_univ_two]; exact hα) hflog
  set rise := 8 * (60 + 5 * r) + 4 * r + 65
  have hlow : Real.exp (-(2 : ℝ) ^ rise) ≤
      |(f : ℝ) * Real.log b - (e : ℝ) * Real.log a| := by
    rw [Fin.sum_univ_two] at hbaker
    change Real.exp (-(2 : ℝ) ^ rise) ≤ |((- (e : ℤ) : ℤ) : ℝ) * Real.log a +
      ((f : ℤ) : ℝ) * Real.log b| at hbaker
    push_cast at hbaker
    convert hbaker using 2
    ring
  have hquarter : 4 * (2 : ℝ) ^ rise ≤ f := by
    exact_mod_cast (log_compare hr hlo)
  have hlm : (2 : ℝ) ^ rise + Real.log 16777212 < Real.log (m : ℝ) := by
    have h := Real.log_le_log (show (0 : ℝ) < ((2 ^ (f - 1) : ℕ) : ℝ) by positivity)
      (show ((2 ^ (f - 1) : ℕ) : ℝ) ≤ m by exact_mod_cast hmin)
    push_cast [Nat.cast_sub (show 1 ≤ f by omega)] at h
    rw [Real.log_pow, Nat.cast_sub (show 1 ≤ f by omega), Nat.cast_one] at h
    have h1 := mul_le_mul_of_nonneg_left half_lt_log_two.le (show 0 ≤ (f : ℝ) - 1 by
      have : (200 : ℝ) ≤ f := by exact_mod_cast h200
      linarith)
    have h2 : Real.log 16777212 ≤ 24 := by
      have hh := Real.log_le_log (show (0 : ℝ) < 16777212 by norm_num)
        (show (16777212 : ℝ) ≤ 2 ^ (24 : ℕ) by norm_num)
      rw [Real.log_pow] at hh
      norm_num at hh
      linarith only [hh, log_lt_one_two]
    have h3 : (200 : ℝ) ≤ f := by exact_mod_cast h200
    linarith only [h, h1, h2, h3, hquarter]
  have hratio : (16777212 : ℝ) / m < Real.exp (-(2 : ℝ) ^ rise) := by
    rw [← Real.exp_log (show (0 : ℝ) < 16777212 by norm_num),
      ← Real.exp_log (show (0 : ℝ) < m by positivity), ← Real.exp_sub, Real.exp_lt_exp]
    linarith only [hlm]
  exact (not_lt_of_ge (hlow.trans hfg)) hratio

end A396857

namespace A396857

open Finset

/- Bounds for logarithms from the odd power series, with scale $2^{1152}$. -/
private def scale : ℕ := 61172327492847069472032393719205726809135813743440799050195397570919697796091958321786863938157971792315844506873509046544459008355036150650333616890210625686064472971480622053109783197015954399612052812141827922088117778074833698589048132156300022844899841969874763871624802603515651998113045708569927237462546233168834543264678118409417047146496

set_option maxRecDepth 4096 in
private theorem scale_value : scale = 2 ^ 1152 := by decide +kernel
private def terms : ℕ := 600

private def horner (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => scale / (2 * j + 1) + horner a b n (j + 1) * a ^ 2 / b ^ 2

private noncomputable def hornerReal (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j => 1 / (2 * (j : ℝ) + 1) + x ^ 2 * hornerReal x n (j + 1)

private theorem div_bounds (m n : ℕ) (hn : 0 < n) :
    ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n ≤ ((m / n : ℕ) : ℝ) + 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(le_div_iff₀ hnr).mpr ?_, (div_le_iff₀ hnr).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self m n
  · have hh := (Nat.lt_div_mul_add (a := m) hn).le
    exact_mod_cast (show m ≤ (m / n + 1) * n by simpa [add_mul] using hh)

private theorem horner_bounds (a b n j : ℕ) (hb : 0 < b) (hab : a ≤ b) :
    let x := (a : ℝ) / b
    (horner a b n j : ℝ) ≤ (scale : ℝ) * hornerReal x n j ∧
      (scale : ℝ) * hornerReal x n j ≤ (horner a b n j : ℝ) + 2 * n := by
  let x := (a : ℝ) / b
  have hx : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hab)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx, hx1, mul_nonneg hx (sub_nonneg.mpr hx1)]
  induction n generalizing j with
  | zero => simp [horner, hornerReal]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (j + 1)
    change _ ≤ (scale : ℝ) * hornerReal x n (j + 1) at hl
    change (scale : ℝ) * hornerReal x n (j + 1) ≤ _ at hu
    obtain ⟨h1l, h1u⟩ := div_bounds scale (2 * j + 1) (by omega)
    obtain ⟨h2l, h2u⟩ := div_bounds (horner a b n (j + 1) * a ^ 2) (b ^ 2) (by positivity)
    push_cast at h1l h1u h2l h2u
    have heq : ((horner a b n (j + 1) : ℕ) : ℝ) * (a : ℝ) ^ 2 / (b : ℝ) ^ 2 =
        x ^ 2 * (horner a b n (j + 1) : ℝ) := by
      rw [mul_div_assoc, div_pow]
      ring
    rw [heq] at h2l h2u
    have hm1 := mul_le_mul_of_nonneg_left hl (sq_nonneg x)
    have hm2 := mul_le_mul_of_nonneg_left hu (sq_nonneg x)
    have hm3 : x ^ 2 * (2 * (n : ℝ)) ≤ 2 * n :=
      mul_le_of_le_one_left (by positivity) hx2
    simp only [horner, hornerReal, Nat.cast_succ, Nat.cast_add]
    change _ ≤ (scale : ℝ) * (1 / (2 * (j : ℝ) + 1) + x ^ 2 * hornerReal x n (j + 1)) ∧
      (scale : ℝ) * (1 / (2 * (j : ℝ) + 1) + x ^ 2 * hornerReal x n (j + 1)) ≤ _
    simp only [div_eq_mul_inv, one_mul] at h1l h1u ⊢
    constructor <;> nlinarith only [h1l, h1u, h2l, h2u, hm1, hm2, hm3]

private theorem hornerReal_sum (x : ℝ) (n j : ℕ) :
    x ^ (2 * j + 1) * hornerReal x n j =
      ∑ i ∈ range n, x ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1) := by
  induction n generalizing j with
  | zero => simp [hornerReal]
  | succ n ih =>
    rw [hornerReal, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [mul_add, mul_one_div, ← mul_assoc, ← pow_add,
      show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, ih]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show j + 1 + i = j + (i + 1) by omega]

private def ratioLow (a b : ℕ) : ℕ := 2 * horner a b terms 0 * a / b

set_option maxRecDepth 4096 in
private theorem ratio_bounds (a b : ℕ) (hb : 0 < b) (hab : 2 * a ≤ b) :
    let x := (a : ℝ) / b
    (ratioLow a b : ℝ) ≤ (scale : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
      (scale : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ (ratioLow a b : ℝ) + 2048 := by
  let x := (a : ℝ) / b
  have hQ : (0 : ℝ) ≤ scale := Nat.cast_nonneg _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : 0 ≤ x := by positivity
  have hxhalf : x ≤ 1 / 2 := by
    have h : (2 : ℝ) * a ≤ b := by exact_mod_cast hab
    dsimp [x]
    exact (div_le_iff₀ hbR).mpr (by linarith only [h])
  have hxone : x < 1 := by linarith only [hxhalf]
  have hsum := hornerReal_sum x terms 0
  simp at hsum
  have hsum' : x * hornerReal x terms 0 =
      ∑ i ∈ range terms, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := hsum
  have hlo := Real.sum_range_le_log_div hx hxone terms
  have hhi := Real.log_div_le_sum_range_add hx hxone terms
  rw [← hsum'] at hlo hhi
  have htail : (scale : ℝ) * (x ^ (2 * terms + 1) / (1 - x ^ 2)) ≤ 1 := by
    have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx, hxhalf, mul_nonneg hx (sub_nonneg.mpr hxhalf)]
    have hden : 0 < 1 - x ^ 2 := by linarith only [hsq]
    rw [← mul_div_assoc, div_le_iff₀ hden, one_mul]
    have hpow : x ^ (2 * terms + 1) ≤ (2 : ℝ)⁻¹ ^ 1154 := by
      refine (pow_le_pow_left₀ hx (show x ≤ (2 : ℝ)⁻¹ by norm_num; exact hxhalf) _).trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    have hm := mul_le_mul_of_nonneg_left hpow hQ
    have he : (scale : ℝ) * (2 : ℝ)⁻¹ ^ 1154 = 1 / 4 := by
      rw [scale_value]
      push_cast
      rw [inv_pow, show (1154 : ℕ) = 1152 + 2 by rfl, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
      norm_num
    rw [he] at hm
    linarith only [hm, hsq]
  obtain ⟨hl, hu⟩ := horner_bounds a b terms 0 hb (by omega)
  obtain ⟨hdl, hdu⟩ := div_bounds (2 * horner a b terms 0 * a) b hb
  change (ratioLow a b : ℝ) ≤ _ at hdl
  change _ ≤ (ratioLow a b : ℝ) + 1 at hdu
  push_cast at hdl hdu
  have heq : 2 * (horner a b terms 0 : ℝ) * (a : ℝ) / (b : ℝ) =
      (2 * x) * (horner a b terms 0 : ℝ) := by dsimp [x]; ring
  rw [heq] at hdl hdu
  have hxl := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * x)
  have hxu := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * x)
  have hcl := mul_le_mul_of_nonneg_left hlo hQ
  have hcu := mul_le_mul_of_nonneg_left hhi hQ
  have hxt : (2 * x) * (2 * (terms : ℝ)) ≤ 1200 := by
    change (2 * x) * (2 * (600 : ℝ)) ≤ _
    linarith only [hxhalf]
  change (ratioLow a b : ℝ) ≤ (scale : ℝ) * _ ∧ _
  constructor <;> nlinarith only [hdl, hdu, hxl, hxu, hcl, hcu, hxt, htail]

private def logLow (a : ℕ) : ℕ :=
  let e := Nat.log 2 a
  let q := 2 ^ e
  e * ratioLow 1 3 + ratioLow (a - q) (a + q)

private def logErr (a : ℕ) : ℕ := (Nat.log 2 a + 1) * 2048

private theorem log_bounds (a : ℕ) (ha : 0 < a) :
    (logLow a : ℝ) ≤ (scale : ℝ) * Real.log (a : ℝ) ∧
      (scale : ℝ) * Real.log (a : ℝ) ≤ (logLow a : ℝ) + logErr a := by
  set e := Nat.log 2 a
  set q : ℕ := 2 ^ e
  have hq : 0 < q := by positivity
  have hqa : q ≤ a := Nat.pow_log_le_self _ ha.ne'
  have haq : a < 2 * q := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    simpa only [pow_succ', e, q] using h
  obtain ⟨h2l, h2u⟩ := ratio_bounds 1 3 (by decide) (by decide)
  have h2 : ((1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3)) = 2 := by norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, h2] at h2l h2u
  obtain ⟨hl, hu⟩ := ratio_bounds (a - q) (a + q) (by omega) (by omega)
  push_cast [Nat.cast_sub hqa] at hl hu
  have hr : (1 + ((a : ℝ) - q) / (a + q)) / (1 - ((a : ℝ) - q) / (a + q)) = (a : ℝ) / q := by
    have hqR : (0 : ℝ) < q := by positivity
    have hsum : (a : ℝ) + q ≠ 0 := by positivity
    have hd : 1 - ((a : ℝ) - q) / (a + q) ≠ 0 := by
      apply ne_of_gt
      rw [sub_pos, div_lt_one (by positivity)]
      linarith only [hqR]
    field_simp [hqR.ne']
    ring
  rw [hr] at hl hu
  have heq : Real.log (a : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((a : ℝ) / q) := by
    have hqR : (q : ℝ) ≠ 0 := by positivity
    rw [Real.log_div (by positivity) hqR, show (q : ℝ) = (2 : ℝ) ^ e by simp [q], Real.log_pow]
    ring
  have hmul1 := mul_le_mul_of_nonneg_left h2l (Nat.cast_nonneg (α := ℝ) e)
  have hmul2 := mul_le_mul_of_nonneg_left h2u (Nat.cast_nonneg (α := ℝ) e)
  rw [heq]
  change ((e * ratioLow 1 3 + ratioLow (a - q) (a + q) : ℕ) : ℝ) ≤ _ ∧
    _ ≤ ((e * ratioLow 1 3 + ratioLow (a - q) (a + q) : ℕ) : ℝ) + (((e + 1) * 2048 : ℕ) : ℝ)
  push_cast
  constructor <;> nlinarith only [hmul1, hmul2, hl, hu]

end A396857

namespace A396857

/- The larger towers are bracketed between consecutive self-powers. -/
private def validRow (row : (ℕ × ℕ) × ℕ) : Bool :=
  let ((a, e), b) := row
  if e < 1180 then
    decide (b ^ b + 16777213 ≤ a ^ e ∧ a ^ e + 16777213 ≤ (b + 1) ^ (b + 1))
  else
    decide (2 ≤ a ∧ 256 ≤ b ∧
      logLow b * b + logErr b * b + 1 ≤ logLow a * e ∧
      logLow a * e + logErr a * e + 1 ≤ logLow (b + 1) * (b + 1))

private def rows0 : List ((ℕ × ℕ) × ℕ) :=
  [((3, 3 ^ 3), 11),
   ((4, 4 ^ 4), 80),
   ((5, 5 ^ 5), 758),
   ((6, 6 ^ 6), 9163),
   ((7, 7 ^ 7), 135607),
   ((8, 8 ^ 8), 2376341),
   ((9, 9 ^ 9), 48122413),
   ((10, 10 ^ 10), 1105747502)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows0_valid : rows0.all validRow = true := by decide +kernel

private def rows1 : List ((ℕ × ℕ) × ℕ) :=
  [((11, 11 ^ 11), 28422708555),
   ((12, 12 ^ 12), 808072924335),
   ((13, 13 ^ 13), 25176178504163),
   ((14, 14 ^ 14), 852979371086831),
   ((15, 15 ^ 15), 31222775265851433),
   ((16, 16 ^ 16), 1227922129080763866),
   ((17, 17 ^ 17), 51634951117586488100),
   ((18, 18 ^ 18), 2311858904811401044000)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows1_valid : rows1.all validRow = true := by decide +kernel

private def rows2 : List ((ℕ × ℕ) × ℕ) :=
  [((19, 19 ^ 19), 109802262924401000219452),
   ((20, 20 ^ 20), 5513937842943458302153778),
   ((21, 21 ^ 21), 291899236215032147633874977),
   ((22, 22 ^ 22), 16247003301636886586597897624),
   ((23, 23 ^ 23), 948509686914968793125598336250),
   ((24, 24 ^ 24), 57955222967883905466886506003937),
   ((25, 25 ^ 25), 3698813860970920800222010131278553),
   ((26, 26 ^ 26), 246127705592568864217326046025191905)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows2_valid : rows2.all validRow = true := by decide +kernel

private def rows3 : List ((ℕ × ℕ) × ℕ) :=
  [((27, 27 ^ 27), 17047443491971292995804627723298502505),
   ((28, 28 ^ 28), 1227121389530943521393473961607997879077),
   ((29, 29 ^ 29), 91669316834314335338977855636905660499050),
   ((30, 30 ^ 30), 7097279297148265886722427540332987594637626),
   ((31, 31 ^ 31), 568793171616290024899666205710983856536278319),
   ((32, 32 ^ 32), 47131414833475929012745674556826926200790285941),
   ((33, 33 ^ 33), 4033589254872634020357311959505451667106410905478),
   ((34, 34 ^ 34), 356171192983217014852685885519397524979690409703999)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows3_valid : rows3.all validRow = true := by decide +kernel

private def rows4 : List ((ℕ × ℕ) × ℕ) :=
  [((35, 35 ^ 35), 32418980842592362260465279254196338836457865699018138),
   ((36, 36 ^ 36), 3038961653883581039481889280033425445030078846815602167),
   ((37, 37 ^ 37), 293136879608000801209722867145672242187746385464149319511),
   ((38, 38 ^ 38), 29072979215094043011340134125955495435821635901463993915802),
   ((39, 39 ^ 39), 2962481383777237135588902283164681492490207422559932463384621),
   ((40, 40 ^ 40), 309926814462637275052505693766120755582756253976679034173884543),
   ((41, 41 ^ 41), 33266447786504801834903712062892730806979925221741808379152162458),
   ((42, 42 ^ 42), 3661158202408885584391198109422449114224871574936402023375284662830)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows4_valid : rows4.all validRow = true := by decide +kernel

private def rows5 : List ((ℕ × ℕ) × ℕ) :=
  [((43, 43 ^ 43), 412885870318472328172164030767090811846172195368154864813839696883674),
   ((44, 44 ^ 44), 47685718489123751105817252839401454018290586781279791015179149860037850),
   ((45, 45 ^ 45), 5637058255480073417555068495052283850683237512999617291828347090935837958),
   ((46, 46 ^ 46), 681699010757804292252751217310684796739271983597937272932515069446902425118),
   ((47, 47 ^ 47), 84292523143789784195377647117759600677280363817409204275920381086153099989904),
   ((48, 48 ^ 48), 10652009878009130725499949088864486275156712576059793758040060187399946811352629),
   ((49, 49 ^ 49), 1375051631284961655850437512401227056250347940817144317183480436225654216785100916),
   ((50, 50 ^ 50), 181241899464547616184798287862638519020134246121129270200825292026133617515199506800)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows5_valid : rows5.all validRow = true := by decide +kernel

private def rows6 : List ((ℕ × ℕ) × ℕ) :=
  [((51, 51 ^ 51), 24381782555440910242681887403758530955046314230337658726966388497996523293726122276422),
   ((52, 52 ^ 52), 3346278263639589371482177895445974925365961169302524226540138715662884894093203843585650),
   ((53, 53 ^ 53), 468357922383205902876591391436413623892972244205363334885974397374055296548688626530197472),
   ((54, 54 ^ 54), 66826535360975737063216318120724638377321734361667760755934803737622150153647286131297497399),
   ((55, 55 ^ 55), 9716671213820839990761248874542914873863963024317574810729198541490197985336035287175298699776),
   ((56, 56 ^ 56), 1439234753645088273516144958644586164119463482122587344078855552998517030705530075440844575191039),
   ((57, 57 ^ 57), 217092563085907353190127964069273490568236840347522921274577696747081758193924652305564230703915474),
   ((58, 58 ^ 58), 33336214194520743629000396975537812179890013929193034023769736542156150156268990060624161693755602881)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows6_valid : rows6.all validRow = true := by decide +kernel

private def rows7 : List ((ℕ × ℕ) × ℕ) :=
  [((59, 59 ^ 59), 5209660651938651086673481707176955958730403094843505370735143565074652567582637683975898632790288807605),
   ((60, 60 ^ 60), 828310030824700850595148809079496294217511154491935355004620576138398395219474821939659762912838780655912),
   ((61, 61 ^ 61), 133949069084363065552900089299874525588185584672803752191231236481022057572835608200646419767295809729556059),
   ((62, 62 ^ 62), 22025560816988436911369563661177492172361293472482863575142916823200464235496340206461864495864315553429431547),
   ((63, 63 ^ 63), 3681594734788340787933499972056811812751325420649954345436396800073367754045735322088761326138229705750384266382),
   ((64, 64 ^ 64), 625391222922549218028296085195772470548212378331513372265824814739255556489436323299736394453845776904860433818424),
   ((65, 65 ^ 65), 107935199610679343164762720460157533998262837542619658636048070158932262728421510730445881047960405977119826400473713),
   ((66, 66 ^ 66), 18921786202127575777224873423085889935969511942315168427334058238869681452195352461498860844620856280336683365212613545)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows7_valid : rows7.all validRow = true := by decide +kernel

private def rows8 : List ((ℕ × ℕ) × ℕ) :=
  [((67, 67 ^ 67), 3368560848563370370246786957543378644768699470959411425820712548175160119258162348763658762203430608577852616193117186467),
   ((68, 68 ^ 68), 608847578631403111139403973923474051544659694221144912945785562553493473739416160248805648268642573402957602317922273183801),
   ((69, 69 ^ 69), 111700831047462921034631572591793278660476944240944746024040306768055627255571510596834258313838661882733143328093104612952632),
   ((70, 70 ^ 70), 20796606114819786141879532866607303492804689914098271881199496582879193222838948117006773825919986565533719900304472891476799126),
   ((71, 71 ^ 71), 3928476351691529340808645427334439016208818146929477921151113597234216856618394020970067168736776850119037275189778863026363543734),
   ((72, 72 ^ 72), 752768532441604036626798433317046420242835208139490842519165579459325161367347921772709477306906515971259832454733978302119581618569),
   ((73, 73 ^ 73), 146290782731555115318648852867716555935154562267232793348140113267357643141444892374133222346294847954209262865193321600042882415746852),
   ((74, 74 ^ 74), 28827411916120508187574971411150091653498339506708878624338778793262706444633632422297478790586324857702487270084849060559283603340322594)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows8_valid : rows8.all validRow = true := by decide +kernel

private def rows9 : List ((ℕ × ℕ) × ℕ) :=
  [((75, 75 ^ 75), 5758970392616802863780050354414307703522462763114339262852954639171961179025800146246105127951586366490967460429814578166104046047347463802),
   ((76, 76 ^ 76), 1166149135237910834275422507308209166502382745003081071571579342153039032594083799819557515996073240196440319069993484505854878989767957301051),
   ((77, 77 ^ 77), 239306834234354353988798770660140819434963924366666282676762335766000996482664774777434510278878507433468182447145036808930569193534480186944218),
   ((78, 78 ^ 78), 49758998408810934018975093274232602405884506195503124086239216429351461104311864662834810924688666474889922336791971454364809907770941081054750386),
   ((79, 79 ^ 79), 10481644454809735789616591618284456834399964110029046018117896956510851920567731383704937005007520795679799049636755901614982889770306052470589521345),
   ((80, 80 ^ 80), 2236434242974858044517050202935359091092798703804832139061147835430240504056775973863514089508541754440449157079773057338056577363017957981727400499838),
   ((81, 81 ^ 81), 483260434261479622721259372603573806146793497632318889197253107449065419706894700677271258305636138583370819946651989047699773496600885816706406195963302),
   ((82, 82 ^ 82), 105739192503386898962067685493484139417143072256725330911367466291279502649691365314195363180023851001381274377266153082868445899827695151077116766342128554)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows9_valid : rows9.all validRow = true := by decide +kernel

private def rows10 : List ((ℕ × ℕ) × ℕ) :=
  [((83, 83 ^ 83), 23423582941273342282243675158150928597916484755618847139373861633958526638163866970402739746215216630640393861216922987663903905289942004671898716433531847896),
   ((84, 84 ^ 84), 5252521423192981528173653895775558071662646494515694159038505026494852446168438231288095407376999333933345601873824038098269902200896690107012874998336597153008),
   ((85, 85 ^ 85), 1192108169573767529355858948526916579192319334814472298177384711978030622020251677923641378199317164834531651600347002921917302968426680244497398835453523394634429),
   ((86, 86 ^ 86), 273800666428409867767021898121926719142360149524846209679487731418152230841764361932042545667680304296543848207473276930238186657893740077418968453073529966920127499),
   ((87, 87 ^ 87), 63630229264571322244503085064235495122832539352481255318092582290733691797114236769856204418822919989116892048790553840100982826375653404801067572612752278369095963157),
   ((88, 88 ^ 88), 14960399371552423297099204267943891144252981474798767383687792344081651564656149643748473078385497681389732110993597483662628318758368824306487092859901981754698557662576),
   ((89, 89 ^ 89), 3558078513944518184408926930230586486264907213991489321994644788177000643015840330148296541834337255238469501240539348997300139517985077872717332595497248927541419596875815),
   ((90, 90 ^ 90), 855901439146839484423255040874916159976567082645751846488664602072479278942624298100377331392771469359627415149201240043745892853110925937535269522961292582795047967795974394)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows10_valid : rows10.all validRow = true := by decide +kernel

private def rows11 : List ((ℕ × ℕ) × ℕ) :=
  [((91, 91 ^ 91), 208215185608422998880932572083529820525047117614866526115049036848024941188244354069236714341037279582691354848026189471541619768230438527535393730180198877247085276585111672994),
   ((92, 92 ^ 92), 51218542596804159835001071005225821549502452207265976465113231859232646758462170342487144619661334717112298943725137203620527498509738257708757951223690175383652736046636444991219),
   ((93, 93 ^ 93), 12738408032341703349689525962319862693295152703090135158537369925640249502383699693582290812794676903251717373182823716379606914395667229216849986470847138242724294504819239074270452),
   ((94, 94 ^ 94), 3202759460731774791655070752050788961434470900788970945770700505558571760706205287095336378702093668046213602428369094921320312956386723079829852277671941639663639590863599175484590653),
   ((95, 95 ^ 95), 813961639488746863466432204497568341340406625344624319320732200433132876548837359907912372445939050643677893982913675269235726125477131282832554998074865937249761516767241790488604277687),
   ((96, 96 ^ 96), 209076057934100856953444424788810113226987524978622647490154257246314946961054745342512315381602159692392054125945598584446960631889748378980149058393466635222364898550964500709778817718905),
   ((97, 97 ^ 97), 54272117500124828373224914283355826977180619593015972580925496018559290573723078652066457393121097786724356396267659624230138946676118406204760936637487956543653205231946527624937755269763470),
   ((98, 98 ^ 98), 14235531629300536677343384799413346862770687102653307373572388598890328118194532149426083826836074664668827620740953404835442992358888047787408524471494541807556368892168899417784472997651843385)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows11_valid : rows11.all validRow = true := by decide +kernel

private def rows12 : List ((ℕ × ℕ) × ℕ) :=
  [((99, 99 ^ 99), 3772666539382641237011359026176441861179961609779107822177103834610568862705737010669143389836483499186953812010699294044656166226936391947454872198582155043834098162335456632763937764148015631601),
   ((100, 100 ^ 100), 1010078792180027040948480871779675549231184373324316674288610187191286933914721583649730389118977074434239822134894201685502388125488148928666097194332694480499013566918121496433264629851204607791356),
   ((101, 101 ^ 101), 273180319660660985802540754764373855611818993406471290913761238552386126557849802871713184148290403160273412770927946231551787590270856629244148131009196684514083010266847614254102107176585798790250740),
   ((102, 102 ^ 102), 74625457336374701525940735273790191451124162941972631317488469042983853382846683978345960299188056257007028195232984881560800384209228838625117372133916072736678797791795464509754756198553023100008942637),
   ((103, 103 ^ 103), 20588515286260328521612174821066183863811094848692295391101612195086795557071601493404380039066995003996126129661066493440332416640707442458799703948125550171917742068995608638855832051976393025552166068416),
   ((104, 104 ^ 104), 5736160692109831438394002702452382189001686720039903184594358706682028412581370779392005162469908246467777210868981824207608451770759116174271431038168344202545012347268625685536194099082257617383961380162188),
   ((105, 105 ^ 105), 1613743456774739155696697173233319353496844704933761584406278429390054792537976839897476749000695014821761506581822591863617802745761153035155126889994105193539355443284850897531344939203608481223832696310602424),
   ((106, 106 ^ 106), 458378278518492159486696752911341226021687432338551784512186109084350545109459983657997710090037978320807896558377310175574068108024048556252710939237771202695978568435606722994340292506031675664258710572479974608)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows12_valid : rows12.all validRow = true := by decide +kernel

private def rows13 : List ((ℕ × ℕ) × ℕ) :=
  [((107, 107 ^ 107), 131446834177249801360753387182025134703240491360432372900251422889840649913279435407898808228087078641061666462270709145740118387020670135932923926579315111697057550039935631101267626496605203971745047949812722106670),
   ((108, 108 ^ 108), 38051673970451851788843563178017337773344569472085660284215760375121091660854834056136521056785415712543977619894573629553846334356888853696359496850771095970234160556413469118108840462445023656985575013263174488359634),
   ((109, 109 ^ 109), 11118767155301458887832670780021002344770700361452242299655663739732000632483624072957000905799274219766896554622082199472543980609343265608458203064058734272421310531226868841727022514841300114805465140964984612627770314),
   ((110, 110 ^ 110), 3279148944287785654271843988972848337848099949181954237584228798497421850294177534255815924825367962665424287331241616050501638216056238272253786414052736961813760676785243552239752917673228207753954834512053113021003252807),
   ((111, 111 ^ 111), 976001281974724765775814598522282787732613276698126742035651705524762564741462113618200208804647046767302713979039631293116992794772503951758270834353850408734790484097529976851293705312257804473843222124906932153265600358578),
   ((112, 112 ^ 112), 293148811456162887113036706621417676569735433683621202677046342360560593302361508182757969240910105458152255694359022539223430394537636762521181746897430696330513741055584015568925547872692824149668559483651308169769084950512896),
   ((113, 113 ^ 113), 88846191017845788745035325948001483910603370969721700823000678911725692666172245448990730831109390546767784695820472923835182832178821318978195849644130754695117036424487076072305897977386671012886661992516982807864119251721544836),
   ((114, 114 ^ 114), 27168613317383488151065221473047397120884243477534856125014631314451583844871233571184639096371754800124308142481409935838103222420440477476926757688087394774920626355990266434605168371517388486608888075857845398527168070661473683085)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows13_valid : rows13.all validRow = true := by decide +kernel

private def rows14 : List ((ℕ × ℕ) × ℕ) :=
  [((115, 115 ^ 115), 8381848180615840749933010951886855105268231037864739193398742113282585202880166002809406978344416067032534469294580544089710152133249936722703731035289470372351899550830125423075191718911650345626084862640917764201303402824295636405054),
   ((116, 116 ^ 116), 2608687422033117535518244744729060216436140672425824665822979516106852920204465739590519398113810727099557679368201875378987585032338555887171048335376024349498559656525011582852451753358446894639703608331796473444372981430351594865955825),
   ((117, 117 ^ 117), 818994714460945349384015888178798856362355963912104018725734078018457907431169606130918964959966813255156300470827307676656760850838655387049205567885732094617290178629950960476066229041709919186232853104154772534633252904934948455078156454),
   ((118, 118 ^ 118), 259348888086466123877846382759109916669470271701546344039316611583883570332968137251817763928901202093407546369123236541679240785339174730515761660839569169539332486240919231089376757254380128110464097670416355671980742651157887148611989330808),
   ((119, 119 ^ 119), 82832336338148542639647641649881968350823008839644333622221019383948005686864410079615045364089324143290759278633944753769285049917512797103148044480652102577332487664117172105830977466659951043241583503612365390285463635616231122992664446932486),
   ((120, 120 ^ 120), 26680637137270073258210918495896206014099290418776383298512215461640164358889607572620231720659939354269159469043873006417606871901958955869102151573574676422529470384430033076901580522158287522946719342621704646669599383685248761738818414606743659),
   ((121, 121 ^ 121), 8666471446826370656982496063925543772527460648173496265360612082840529189040275269384110829250360452411278981145342002167404954899532260214010660189585712654148696872001398978456347027390226137819123173326459172317327976262884977293134787156710930576),
   ((122, 122 ^ 122), 2838623758573653765075058787108985205307652930304380691484231702942206332451318023544053822135757847764444256456130234608085387922866753028528596766886427050478941136700921153009864581534174211483799599597393867253075390237533368622858145280108304292410)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows14_valid : rows14.all validRow = true := by decide +kernel

private def rows15 : List ((ℕ × ℕ) × ℕ) :=
  [((123, 123 ^ 123), 937481805820304332332661563407545154382223828937509356900808854649182207879304438748887872962332662199139986680210049540003150688679858379196053072926859302987171997284521674683494399002399357720630508297415060506536635744493422864735260678301796516832794),
   ((124, 124 ^ 124), 312160485503740957771334716478620119803769114509355529348261584269446483703286049149671616132623593490991713250172110224366712549670604209878484220530798137854805464703226425368506407927658738753652450513763135433237004349167583350781391604114576640737343434),
   ((125, 125 ^ 125), 104791033644789119978718267727002108943043205569565185591376532385962444787376676877186133229041499218952328827811517359890616899957574137539519587937041764712207074340510097489895295632691341465660163292732343735033689613624308800879300499121860073060984356619),
   ((126, 126 ^ 126), 35462794630861375032493105343979752525175427552411232191645735783939168575363353405399113368802905322170996686058110567313711791189048643104367191407192019289012930191482792981806070870669144385961996041321150230071050371625591978772777952189770518537080894555926),
   ((127, 127 ^ 127), 12097521448133944966887977206144137764824493797397888404143065404033817154369002964125407795988287679263162799276789834720366417551309833005512753456398077383119852514173799542707722451948370392760396883970279744191634296420855020352347133403142272216043610580820733),
   ((128, 128 ^ 128), 4159746597721470918391335639232472757840975877786791217515084388038037716744866196309119686193637191573624916775340494519055304493301734267591773176259496588780022871575305174812724573922901153016655527970480932745963176085645698390676008187253914076798634248538553940),
   ((129, 129 ^ 129), 1441641363377027187544696367011648303261522885989898581799803511483851443665614811330910701374899763296700548029094152089380272811321028305183425318445836542344992937934225175364384518862585338362049293878505917396224403799512706905381787258798952388506500363793916130459),
   ((130, 130 ^ 130), 503547862953976400428032499047279222684441820948732902773438490195962850314650478255045106904754808385597197239838607350032337602125748482696749123131350871594409735870864712649957277242933280727496432626602846283148687494352269784073290076519989504060218133883141194824548)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows15_valid : rows15.all validRow = true := by decide +kernel

private def rows16 : List ((ℕ × ℕ) × ℕ) :=
  [((131, 131 ^ 131), 177251996626175079392674961321433560205169332089644258954231414414721841072492277382939618457559025098367895848696422387236543335050337753138212700083900655711187561884832975999894445742115692114083045765766236148166395837444678415250349874064751565084552670667336954739118783),
   ((132, 132 ^ 132), 62875647195075623081596006256768600533201390627036923850195215651929514408385789856113006483623077050146835528533542771166154319878770932181471368465773999758843669117414330513304933687523488285138734835521609907821525096701052723568962077060939918788965016043181813921887632307),
   ((133, 133 ^ 133), 22474459073808556173295723831118388589327266688498369818923527848472957453406817244126582970628402928406540980767080117757664312775100997942427735543680960959389132173252621964910959738438397219181836455446045464652053779496151510595883077223846023788530734703731188821729374572433),
   ((134, 134 ^ 134), 8094431526914290897738491908384786989034968659310947740555844243100764398103146956822745894102889491007810192864800544271309300558701258653985999854706784583788691990464320771524246467745444436420613511917638697114986264498162086831457132318882777409908290752114039538924345104687970),
   ((135, 135 ^ 135), 2937304992999119759333555416813089437010276208468083611716683332200924551587367908011794602072259894261207881794392427082506575951688806424822133362821451491797774653778092964206729768681639042072515445557342389261792027086257550519581843843198525482182122490921371525209963528984083907),
   ((136, 136 ^ 136), 1073873052350184773257777404591057250392825273922858675404912614844568948002947476322529525298728150107656514421202597267066588333268353668364782694168782608468894390706848384472733719792457249958029355355259018386523558467281820511804336286533931226857928247729106359642980039821315975653),
   ((137, 137 ^ 137), 395525095592066260267801794277785199713600878768496403941360540339534830508078011516998303373927726262765566981545668395141157148449040619243743072301139761245549541463999285149404463686332251635898948600505780615673652363845061113586057177973580754623094602905584198375266945079007517120120),
   ((138, 138 ^ 138), 146753573107489758780650384151581427993315801121555135112850933020933340643456250144670438823771299141672035429017844485670826351902640378768703566548149602343134263437712404063986630938813716183133701891110193726294358066205462205207527370504145335709097635235299118622269276673950827169120431)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows16_valid : rows16.all validRow = true := by decide +kernel

private def rows17 : List ((ℕ × ℕ) × ℕ) :=
  [((139, 139 ^ 139), 54849610871296597069071534957049542766170340115886156283996324405566566035579747265285897875553158891675972899996142221975056129058773473359229837513919845949608080248322691149473734546869884236120041327534485327275895156270310211937534447621776341429430399371757344878135340416381990304671904607),
   ((140, 140 ^ 140), 20649315930096821044918432110938176240066470981482580291023310708049028822077236651153741408362087166663304324782859496024295888961684314070450909840725818766977670247653263026698932252085609247526863550305912977575540455544990765592181156045259941511771723013046232640234119072167699592511467265596),
   ((141, 141 ^ 141), 7830011386903417051269961141021200844527548034467427489189501189557449741030484241804042132732872015470992890244673879211155868332860446614841679641939442709384079125854353435762784886204668011378831637331545917291566952838702294172570480940137626934875947820307507203341936356763950233139060295327871),
   ((142, 142 ^ 142), 2990345739351087878210879524725783550763202073860679123073210826748809952556363783338939879505284109806639172188034018146918714669635558620851313896900584227584070973057175830927739495853743705067454267727170106073151660050737348959149386543257270336651321464154667679337146451788325095750836394680358960),
   ((143, 143 ^ 143), 1150166448403687295952143665207911844115478382583708109752342583874623646638004572931680640370943237729015779993636586163380314167883721526802883254771537294211367279843918849041140004776912441710894121773061097271334541332924380299336439236549823133935930772982733588848263900949283339011783067528901683845),
   ((2, 65536), 5297),
   ((3, 3 ^ 27), 316371496058),
   ((4, 4 ^ 256), 53203195494806872005024498768470124973224977609301675382184989808198882452821084605219270347056709523489331027567446233857583822374755469800808377901493)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows17_valid : rows17.all validRow = true := by decide +kernel

private def rows : List ((ℕ × ℕ) × ℕ) :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17

private theorem rows_valid : rows.all validRow = true := by
  simp only [rows, List.all_append, rows0_valid, rows1_valid, rows2_valid, rows3_valid, rows4_valid, rows5_valid, rows6_valid, rows7_valid, rows8_valid, rows9_valid, rows10_valid, rows11_valid, rows12_valid, rows13_valid, rows14_valid, rows15_valid, rows16_valid, rows17_valid, Bool.and_self]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows_keys :
    rows.map Prod.fst = (List.range' 3 141).map (fun a => (a, a ^ a)) ++
      [(2, 65536), (3, 3 ^ 27), (4, 4 ^ 256)] := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rows_distinct : (rows.map Prod.snd).Nodup := by decide +kernel

end A396857

namespace A396857

open OMA.S_oeis_a396857

set_option maxRecDepth 8192 in
private theorem log_bound_implies_gap {a b e f : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hmin : 2 ^ 1180 ≤ min (a ^ e) (b ^ f))
    (hd : 1 ≤ (scale : ℝ) * ((f : ℝ) * Real.log b - (e : ℝ) * Real.log a)) :
    a ^ e + 16777213 ≤ b ^ f := by
  set x := a ^ e
  set y := b ^ f
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hdn : (scale : ℝ) * (Real.log (y : ℝ) - Real.log (x : ℝ)) ≥ 1 := by
    dsimp only [x, y]
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    exact hd
  have hQ : 0 < scale := by decide +kernel
  have hQr : (0 : ℝ) < scale := by exact_mod_cast hQ
  have hlog : 0 < Real.log (y : ℝ) - Real.log (x : ℝ) := by
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hQr.le h
    linarith only [hm, hdn]
  have hxy : x ≤ y := by
    by_contra! h
    have hl := Real.log_lt_log (show (0 : ℝ) < y by exact_mod_cast hy)
      (show (y : ℝ) < x by exact_mod_cast h)
    linarith only [hl, hlog]
  by_contra! hsmall
  have hdist : Nat.dist x y ≤ 16777212 := by
    change y < x + 16777213 at hsmall
    rw [Nat.dist_eq_sub_of_le hxy]
    omega
  have h := log_gap hx hy hdist
  rw [abs_sub_comm, abs_of_pos hlog] at h
  simp only [Nat.cast_ofNat] at h
  have hprod : (scale : ℝ) * ((16777212 : ℝ) / ↑(min x y)) < 1 := by
    rw [← mul_div_assoc, div_lt_one (show (0 : ℝ) < ↑(min x y) by exact_mod_cast lt_min hx hy)]
    have hf : scale * 16777212 < (2 : ℕ) ^ 1180 := by
      rw [scale_value, show (1180 : ℕ) = 1152 + 28 by rfl, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    have hh : scale * 16777212 < min x y := hf.trans_le hmin
    exact_mod_cast hh
  have hh := mul_le_mul_of_nonneg_left h hQr.le
  linarith only [hh, hprod, hdn]

private theorem pow_ge_of_base {a e : ℕ} (ha : 2 ≤ a) (he : 1180 ≤ e) :
    2 ^ 1180 ≤ a ^ e :=
  (Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_le_pow_left ha e)

private theorem pow_ge_of_self {a : ℕ} (ha : 256 ≤ a) : 2 ^ 1180 ≤ a ^ a := by
  calc (2 : ℕ) ^ 1180 ≤ 2 ^ (8 * 256) := Nat.pow_le_pow_right (by decide) (by decide +kernel)
    _ = (2 ^ 8) ^ 256 := pow_mul 2 8 256
    _ ≤ a ^ 256 := Nat.pow_le_pow_left ha 256
    _ ≤ a ^ a := Nat.pow_le_pow_right (by omega) ha

private theorem row_brackets {a e b : ℕ} (hr : ((a, e), b) ∈ rows) :
    b ^ b + 16777213 ≤ a ^ e ∧ a ^ e + 16777213 ≤ (b + 1) ^ (b + 1) := by
  have h := List.all_eq_true.mp rows_valid _ hr
  by_cases he : e < 1180
  · simpa only [validRow, if_pos he, decide_eq_true_eq] using h
  simp only [validRow, if_neg he, decide_eq_true_eq] at h
  obtain ⟨ha, hb, hl, hu⟩ := h
  have ⟨hal, hau⟩ := log_bounds a (by omega)
  have ⟨hbl, hbu⟩ := log_bounds b (by omega)
  have ⟨hcl, _⟩ := log_bounds (b + 1) (by omega)
  have he' : 1180 ≤ e := by omega
  have hL : (logLow b : ℝ) * b + (logErr b : ℝ) * b + 1 ≤ (logLow a : ℝ) * e := by exact_mod_cast hl
  have hU : (logLow a : ℝ) * e + (logErr a : ℝ) * e + 1 ≤ (logLow (b + 1) : ℝ) * ((b : ℝ) + 1) := by
    exact_mod_cast hu
  constructor
  · apply log_bound_implies_gap (by omega) (by omega)
      (le_min (pow_ge_of_self hb) (pow_ge_of_base ha he'))
    have hl1 := mul_le_mul_of_nonneg_right hal (Nat.cast_nonneg (α := ℝ) e)
    have hl2 := mul_le_mul_of_nonneg_right hbu (Nat.cast_nonneg (α := ℝ) b)
    nlinarith only [hl1, hl2, hL]
  · apply log_bound_implies_gap (by omega) (by omega)
      (le_min (pow_ge_of_base ha he') (pow_ge_of_self (by omega)))
    have hu1 := mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg (α := ℝ) e)
    have hu2 := mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg (α := ℝ) (b + 1))
    push_cast at hu2 ⊢
    nlinarith only [hu1, hu2, hU]

private theorem self_pow_mono : Monotone (fun a : ℕ => a ^ a) := by
  intro a b hab
  by_cases hb : b = 0
  · have ha : a = 0 := by omega
    simp [ha, hb]
  exact (Nat.pow_le_pow_left hab a).trans (Nat.pow_le_pow_right (by omega) hab)

private theorem not_near_self {A b c : ℕ} (hl : b ^ b + 16777213 ≤ A)
    (hu : A + 16777213 ≤ (b + 1) ^ (b + 1)) :
    16777212 < Nat.dist A (c ^ c) := by
  by_cases hc : c ≤ b
  · have h : c ^ c ≤ b ^ b := self_pow_mono hc
    rw [Nat.dist_eq_sub_of_le_right (show c ^ c ≤ A by omega)]
    omega
  · have h : (b + 1) ^ (b + 1) ≤ c ^ c := self_pow_mono (show b + 1 ≤ c by omega)
    rw [Nat.dist_eq_sub_of_le (show A ≤ c ^ c by omega)]
    omega

set_option maxRecDepth 8192 in
private theorem tall_key {a i : ℕ} (ha : 2 ≤ a) (hi : 2 ≤ i)
    (hmore : 16777216 < tower a (i + 1)) (hbound : tower a i < 2 ^ 1024) :
    (a, tower a i) ∈ rows.map Prod.fst := by
  rw [rows_keys, List.mem_append]
  have hi4 : i ≤ 4 := by
    by_contra! h
    have ht : (2 : ℕ) ^ 1024 ≤ tower 2 5 := by
      change (2 : ℕ) ^ 1024 ≤ 2 ^ tower 2 4
      exact Nat.pow_le_pow_right (by decide) (by decide +kernel)
    have hb := tower_mono_base (a := 2) (by decide) ha 5
    have hh := tower_mono_height ha (show 5 ≤ i by omega)
    exact (not_lt_of_ge (ht.trans (hb.trans hh))) hbound
  rcases (show i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl
  · left
    have ha3 : 3 ≤ a := by
      by_contra! h
      have he : a = 2 := by omega
      rw [he, show tower 2 3 = 16 by decide] at hmore
      omega
    have ha143 : a ≤ 143 := by
      by_contra! h
      have hh := tower_mono_base (a := 144) (by decide) h 2
      have ht : (2 : ℕ) ^ 1024 ≤ tower 144 2 := by decide +kernel
      exact (not_lt_of_ge (ht.trans hh)) hbound
    rw [tower_two]
    apply List.mem_map.mpr
    refine ⟨a, ?_, rfl⟩
    exact List.mem_range'.mpr ⟨a - 3, by omega, by simp; omega⟩
  · right
    have ha3 : 3 ≤ a := by
      by_contra! h
      have he : a = 2 := by omega
      rw [he, show tower 2 4 = 65536 by decide] at hmore
      omega
    have ha4 : a ≤ 4 := by
      by_contra! h
      have hh := tower_mono_base (a := 5) (by decide) h 3
      have ht : (2 : ℕ) ^ 1024 ≤ tower 5 3 := by decide +kernel
      exact (not_lt_of_ge (ht.trans hh)) hbound
    clear hmore hbound
    rcases (show a = 3 ∨ a = 4 by omega) with rfl | rfl
    · change (3, 3 ^ 27) ∈ [(2, 65536), (3, 3 ^ 27), (4, 4 ^ 256)]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · change (4, 4 ^ 256) ∈ [(2, 65536), (3, 3 ^ 27), (4, 4 ^ 256)]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · right
    have ha2 : a = 2 := by
      by_contra! h
      have hh : 1024 ≤ tower a 3 := (show 1024 ≤ tower 3 3 by decide +kernel).trans
        (tower_mono_base (a := 3) (by decide) (b := a) (by omega) 3)
      have ht : (2 : ℕ) ^ 1024 ≤ a ^ tower a 3 :=
        (Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_le_pow_left ha _)
      exact (not_lt_of_ge ht) hbound
    clear hmore hbound
    subst a
    change (2, 65536) ∈ [(2, 65536), (3, 3 ^ 27), (4, 4 ^ 256)]
    exact List.mem_cons_self

private theorem tall_bracket {a i : ℕ} (ha : 2 ≤ a) (hi : 2 ≤ i)
    (hmore : 16777216 < tower a (i + 1)) (hbound : tower a i < 2 ^ 1024) :
    ∃ c, ((a, tower a i), c) ∈ rows ∧
      c ^ c + 16777213 ≤ tower a (i + 1) ∧
      tower a (i + 1) + 16777213 ≤ (c + 1) ^ (c + 1) := by
  obtain ⟨⟨⟨a', e⟩, c⟩, hr, he⟩ := List.mem_map.mp (tall_key ha hi hmore hbound)
  change (a', e) = (a, tower a i) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨c, hr, row_brackets hr⟩

private theorem two_tall_excluded {a b i j : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hmorea : 16777216 < tower a (i + 1)) (hmoreb : 16777216 < tower b (j + 1))
    (hba : tower a i < 2 ^ 1024) (hbb : tower b j < 2 ^ 1024)
    (hpos : 0 < Nat.dist (tower a (i + 1)) (tower b (j + 1)))
    (hd : Nat.dist (tower a (i + 1)) (tower b (j + 1)) ≤ 16777212) :
    False := by
  obtain ⟨x, hx, hxl, hxu⟩ := tall_bracket ha hi hmorea hba
  obtain ⟨y, hy, hyl, hyu⟩ := tall_bracket hb hj hmoreb hbb
  clear hba hbb hmorea hmoreb
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hm : (x + 1) ^ (x + 1) ≤ y ^ y := self_pow_mono (show x + 1 ≤ y by omega)
    rw [Nat.dist_eq_sub_of_le (show tower a (i+1) ≤ tower b (j+1) by omega)] at hd
    omega
  · have he := List.inj_on_of_nodup_map rows_distinct hx hy hxy
    have he' := congrArg (fun row : (ℕ × ℕ) × ℕ => row.1.1 ^ row.1.2) he
    change tower a (i+1) = tower b (j+1) at he'
    rw [he', Nat.dist_self] at hpos
    omega
  · have hm : (y + 1) ^ (y + 1) ≤ x ^ x := self_pow_mono (show y + 1 ≤ x by omega)
    rw [Nat.dist_eq_sub_of_le_right (show tower b (j+1) ≤ tower a (i+1) by omega)] at hd
    omega

end A396857

open OMA.S_oeis_a396857 A396857

set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396857.main := by
  intro d hd
  constructor
  · rintro ⟨a, b, h, k, ha, hb, hh, hk, heq⟩
    by_cases hzero : d = 0
    · rw [hzero]
      exact ⟨4, by simp [smallTowers], 4, by simp [smallTowers], Nat.dist_self _⟩
    by_cases hs : min (tower a h) (tower b k) ≤ 16777216
    · exact small_result d hd a b h k ha hb hh hk heq hs
    by_cases htwo : h = 2 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := htwo
      rw [tower_two, tower_two] at heq
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hm := self_pow_pair ha hb hab (by omega)
        exact ⟨_, hm.1, _, hm.2, heq⟩
      · simp [Nat.dist_self] at heq
        omega
      · have hm := self_pow_pair hb ha hab (by rw [Nat.dist_comm]; omega)
        exact ⟨_, hm.2, _, hm.1, heq⟩
    exfalso
    obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hi : 1 ≤ i := by omega
    have hj : 1 ≤ j := by omega
    have hmorea := (lt_of_not_ge hs).trans_le (min_le_left (tower a (i+1)) (tower b (j+1)))
    have hmoreb := (lt_of_not_ge hs).trans_le (min_le_right (tower a (i+1)) (tower b (j+1)))
    have hae : a ≤ tower a i := by simpa only [tower_one] using tower_mono_height ha hi
    have hbf : b ≤ tower b j := by simpa only [tower_one] using tower_mono_height hb hj
    have hpos : 0 < Nat.dist (tower a (i+1)) (tower b (j+1)) := by omega
    have hdist : Nat.dist (tower a (i+1)) (tower b (j+1)) ≤ 16777212 := by omega
    have hbnd : tower a i < 2 ^ 1024 ∧ tower b j < 2 ^ 1024 := by
      change 0 < Nat.dist (a ^ tower a i) (b ^ tower b j) at hpos
      change Nat.dist (a ^ tower a i) (b ^ tower b j) ≤ 16777212 at hdist
      rcases le_total (tower a i) (tower b j) with hle | hle
      · have hlt : tower b j < 2 ^ 1024 := by
          by_contra! h
          exact large_exp_excluded ha hb hae hbf hle h hpos hdist
        exact ⟨hle.trans_lt hlt, hlt⟩
      · have hlt : tower a i < 2 ^ 1024 := by
          by_contra! h
          rw [Nat.dist_comm] at hpos hdist
          exact large_exp_excluded hb ha hbf hae hle h hpos hdist
        exact ⟨hlt, hle.trans_lt hlt⟩
    by_cases hi1 : i = 1
    · subst i
      have hj2 : 2 ≤ j := by omega
      obtain ⟨c, _, hcl, hcu⟩ := tall_bracket hb hj2 hmoreb hbnd.2
      rw [tower_two, Nat.dist_comm] at hdist
      exact (not_lt_of_ge hdist) (not_near_self (c := a) hcl hcu)
    by_cases hj1 : j = 1
    · subst j
      have hi2 : 2 ≤ i := by omega
      obtain ⟨c, _, hcl, hcu⟩ := tall_bracket ha hi2 hmorea hbnd.1
      rw [tower_two] at hdist
      exact (not_lt_of_ge hdist) (not_near_self (c := b) hcl hcu)
    exact two_tall_excluded ha hb (by omega) (by omega) hmorea hmoreb hbnd.1 hbnd.2 hpos hdist
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨a, h, ha, hh, rfl⟩ := smallTowers_realized hx
    obtain ⟨b, k, hb, hk, rfl⟩ := smallTowers_realized hy
    exact ⟨a, b, h, k, ha, hb, hh, hk, hxy⟩
