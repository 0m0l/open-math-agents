import OMAReductions.R_arxiv_2210_00027_R1

-- Proof of H1 of arxiv-2210.00027.R1: exact l^2(Z) isometry and operator norm 1 of the
-- Riesz-Titchmarsh discrete Hilbert transform, proved directly via the Basel identity
-- and partial-fraction telescoping without Fourier analysis.
-- Credit: @dynamicwebpaige

private lemma hilbertNorm_two : OMA.S_arxiv_2210_00027.hilbertNorm 2 = 1 := by
  unfold OMA.S_arxiv_2210_00027.hilbertNorm
  simp only [le_refl, ↓reduceIte]
  have h : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
  rw [h, Real.tan_pi_div_four]

private lemma int_add_half_ne_zero (m : ℤ) : (m : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * m = -1 := Int.cast_injective h2
  omega

private lemma hasSum_inv_add_half_sq_nat :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) (Real.pi ^ 2 / 2) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    have hmul := hz.mul_left (1 / 4 : ℝ)
    have hfun : (fun k : ℕ => (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2)) =
        (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) := by
      ext k
      push_cast
      rw [mul_pow, one_div_mul_one_div]
      norm_num
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rwa [hfun, hval] at hmul
  have hodd_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hz.summable
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hshift
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      nlinarith
    exact one_div_le_one_div_of_le hk1 hle
  have hodd_tsum : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by
    have htot := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      heven.summable hodd_sum
    rw [heven.tsum_eq, hz.tsum_eq] at htot
    linarith
  have hodd : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
    rw [← hodd_tsum]
    exact hodd_sum.hasSum
  have h4 := hodd.mul_left (4 : ℝ)
  have hfun : (fun k : ℕ => (4 : ℝ) * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)) =
      (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) := by
    ext k
    have h2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1 / 2) := by
      push_cast
      ring
    rw [h2, mul_pow]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← div_div]
    ring
  have hval : (4 : ℝ) * (Real.pi ^ 2 / 8) = Real.pi ^ 2 / 2 := by ring
  rwa [hfun, hval] at h4

private lemma hasSum_diag (i : ℤ) :
    HasSum (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (i : ℝ) + 1 / 2)))
      (Real.pi ^ 2) := by
  have h0 : HasSum (fun m : ℤ => (1 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2) (Real.pi ^ 2) := by
    let f : ℤ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2
    let fpos : ℤ → ℝ := fun m => if 0 ≤ m then f m else 0
    let fneg : ℤ → ℝ := fun m => if m < 0 then f m else 0
    have hpos : HasSum fpos (Real.pi ^ 2 / 2) := by
      refine (Function.Injective.hasSum_iff (g := fun k : ℕ => (k : ℤ))
        Nat.cast_injective ?_).mp ?_
      · intro m hm
        have hlt : m < 0 := by
          by_contra hge
          push Not at hge
          exact hm ⟨m.toNat, Int.toNat_of_nonneg hge⟩
        simp [fpos, not_le.mpr hlt]
      · have hfun : fpos ∘ (fun k : ℕ => (k : ℤ)) =
            (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) := by
          ext k
          simp [fpos, f]
        rw [hfun]
        exact hasSum_inv_add_half_sq_nat
    have hneg : HasSum fneg (Real.pi ^ 2 / 2) := by
      refine (Function.Injective.hasSum_iff (g := Int.negSucc)
        (fun _ _ h => Int.negSucc.inj h) ?_).mp ?_
      · intro m hm
        have hge : 0 ≤ m := by
          cases m with
          | ofNat k => exact Int.natCast_nonneg k
          | negSucc k => exact absurd ⟨k, rfl⟩ hm
        simp [fneg, not_lt.mpr hge]
      · have hfun : fneg ∘ Int.negSucc =
            (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) := by
          ext k
          have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
          simp only [Function.comp_apply, fneg, hlt, ↓reduceIte, f, Int.cast_negSucc]
          have heq : (-((k + 1 : ℕ) : ℝ)) + 1 / 2 = -((k : ℝ) + 1 / 2) := by
            push_cast
            ring
          rw [heq, neg_sq]
        rw [hfun]
        exact hasSum_inv_add_half_sq_nat
    have hadd := hpos.add hneg
    have hfun : (fun m : ℤ => fpos m + fneg m) = (fun m : ℤ => (1 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2) := by
      ext m
      by_cases hm : 0 ≤ m
      · simp [fpos, fneg, hm, not_lt.mpr hm, f]
      · have hlt : m < 0 := lt_of_not_ge hm
        simp [fpos, fneg, hm, hlt, f]
    have hval : Real.pi ^ 2 / 2 + Real.pi ^ 2 / 2 = Real.pi ^ 2 := by ring
    rwa [hfun, hval] at hadd
  have hshift := (Equiv.subRight i).hasSum_iff.mpr h0
  have hfun : ((fun m : ℤ => (1 : ℝ) / ((m : ℝ) + 1 / 2) ^ 2) ∘ ⇑(Equiv.subRight i)) =
      (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (i : ℝ) + 1 / 2))) := by
    ext n
    simp [Equiv.subRight_apply, Int.cast_sub, sq]
  rwa [hfun] at hshift

private lemma hasSum_offdiag_lt (i j : ℤ) (hij : i < j) :
    HasSum (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)))
      0 := by
  let f : ℤ → ℝ := fun n =>
    (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2))
  have hf_abs : Summable (fun n : ℤ => |f n|) := by
    have hdom : Summable (fun n : ℤ =>
        (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (i : ℝ) + 1 / 2)) +
        (1 : ℝ) / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2))) :=
      (hasSum_diag i).summable.add (hasSum_diag j).summable
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdom
    let a : ℝ := |((n : ℝ) - (i : ℝ) + 1 / 2)⁻¹|
    let b : ℝ := |((n : ℝ) - (j : ℝ) + 1 / 2)⁻¹|
    have hfn : |f n| = a * b := by
      simp only [f, a, b, one_div, abs_inv, mul_inv, abs_mul]
    have ha2 : a ^ 2 = (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (i : ℝ) + 1 / 2)) := by
      dsimp only [a]
      rw [sq_abs, sq, ← mul_inv, ← one_div]
    have hb2 : b ^ 2 = (1 : ℝ) / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)) := by
      dsimp only [b]
      rw [sq_abs, sq, ← mul_inv, ← one_div]
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    rw [hfn, ← ha2, ← hb2]
    nlinarith [sq_nonneg (a - b), mul_nonneg ha0 hb0]
  have hf : Summable f := Summable.of_abs hf_abs
  let d : ℕ := (j - i).toNat
  have hd_eq : (d : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  have hd_pos : 0 < d := by omega
  have hd_real : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hd_eq
    simpa [Int.cast_sub] using h
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let g : ℤ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) + 1 / 2)
  have hpf : ∀ n : ℤ, f n = (1 / (d : ℝ)) * (g (n - j) - g (n - i)) := by
    intro n
    let u : ℝ := (n : ℝ) - (i : ℝ) + 1 / 2
    let v : ℝ := (n : ℝ) - (j : ℝ) + 1 / 2
    have hu : u ≠ 0 := by simpa [u, Int.cast_sub] using int_add_half_ne_zero (n - i)
    have hv : v ≠ 0 := by simpa [v, Int.cast_sub] using int_add_half_ne_zero (n - j)
    have hd_ne : (d : ℝ) ≠ 0 := hd_rpos.ne'
    have huv : u - v = (d : ℝ) := by
      dsimp only [u, v]
      linarith [hd_real]
    have hsub : 1 / v - 1 / u = (d : ℝ) / (u * v) := by
      rw [div_sub_div _ _ hv hu, one_mul, mul_one, huv, mul_comm v u]
    have hlhs : f n = 1 / (u * v) := rfl
    have hrhs : (1 / (d : ℝ)) * (g (n - j) - g (n - i)) = (1 / (d : ℝ)) * (1 / v - 1 / u) := by
      simp only [g, u, v, Int.cast_sub]
    rw [hlhs, hrhs, hsub, ← mul_div_assoc, one_div_mul_cancel hd_ne]
  let F : ℕ → Finset ℤ := fun N => Finset.Ico (i - (N : ℤ)) (i + (N : ℤ))
  have hF_top : Filter.Tendsto F Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro G
    rw [Filter.eventually_atTop]
    refine ⟨G.sup (fun x => (x - i).natAbs) + 1, fun N hN => ?_⟩
    intro x hx
    have hle : (x - i).natAbs ≤ G.sup (fun y => (y - i).natAbs) :=
      Finset.le_sup (f := fun y => (y - i).natAbs) hx
    have hlt : (x - i).natAbs < N := lt_of_le_of_lt hle (Nat.lt_of_succ_le hN)
    simp only [F, Finset.mem_Ico]
    omega
  have hsum_F : ∀ N : ℕ, 2 * d ≤ N →
      ∑ n ∈ F N, f n =
        (1 / (d : ℝ)) *
          ((∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k) -
           (∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k)) := by
    intro N hN
    have hstep1 : ∑ n ∈ F N, f n =
        (1 / (d : ℝ)) * ∑ n ∈ F N, (g (n - j) - g (n - i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => hpf n
    rw [hstep1]
    congr 1
    have hF_map : F N = (Finset.Ico (-(N : ℤ)) (N : ℤ)).map
        ⟨fun m => m + i, add_left_injective i⟩ := by
      ext n
      simp only [F, Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨n - i, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hF_map, Finset.sum_map]
    have hreidx : ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (g (m + i - j) - g (m + i - i)) =
        (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), g (m - (d : ℤ))) -
        (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), g m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : m + i - j = m - (d : ℤ) := by omega
      have h2 : m + i - i = m := by omega
      rw [h1, h2]
    change ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (g (m + i - j) - g (m + i - i)) = _
    rw [hreidx]
    let emb : ℤ ↪ ℤ := ⟨fun m => m - (d : ℤ), fun _ _ h => by dsimp only at h; omega⟩
    have hemb : ∀ m : ℤ, emb m = m - (d : ℤ) := fun _ => rfl
    have hshift_map : Finset.Ico (-(N : ℤ) - (d : ℤ)) ((N : ℤ) - (d : ℤ)) =
        (Finset.Ico (-(N : ℤ)) (N : ℤ)).map emb := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, hemb]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨k + (d : ℤ), ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    have hshift_sum : ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), g (m - (d : ℤ)) =
        ∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) ((N : ℤ) - (d : ℤ)), g k := by
      rw [hshift_map, Finset.sum_map]
      rfl
    rw [hshift_sum]
    have hu1 : Finset.Ico (-(N : ℤ) - (d : ℤ)) ((N : ℤ) - (d : ℤ)) =
        Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)) ∪
          Finset.Ico (-(N : ℤ)) ((N : ℤ) - (d : ℤ)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hd1 : Disjoint (Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)))
        (Finset.Ico (-(N : ℤ)) ((N : ℤ) - (d : ℤ))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2
      omega
    have hu2 : Finset.Ico (-(N : ℤ)) (N : ℤ) =
        Finset.Ico (-(N : ℤ)) ((N : ℤ) - (d : ℤ)) ∪
          Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have hd2 : Disjoint (Finset.Ico (-(N : ℤ)) ((N : ℤ) - (d : ℤ)))
        (Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2
      omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_union hd2]
    ring
  have hbound : ∀ᶠ N : ℕ in Filter.atTop, ‖∑ n ∈ F N, f n‖ ≤ 4 / (N : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨2 * d, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    rw [Real.norm_eq_abs, hsum_F N hN, abs_mul, abs_of_nonneg (by positivity)]
    have hleft : |∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k| ≤
        (d : ℝ) * (2 / (N : ℝ)) := by
      have hcard : (Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ))).card = d := by
        rw [Int.card_Ico]
        omega
      calc |∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k|
          ≤ ∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), |g k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), (2 / (N : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            have hk_le : (k : ℝ) ≤ -(N : ℝ) - 1 := by
              have : k ≤ -(N : ℤ) - 1 := by omega
              exact_mod_cast this
            have habs : (N : ℝ) / 2 ≤ |(k : ℝ) + 1 / 2| := by
              rw [abs_of_neg (by linarith)]
              linarith
            dsimp only [g]
            rw [one_div, abs_inv]
            calc |(k : ℝ) + 1 / 2|⁻¹ ≤ ((N : ℝ) / 2)⁻¹ :=
                  inv_anti₀ (by positivity) habs
              _ = 2 / (N : ℝ) := by field_simp
        _ = (d : ℝ) * (2 / (N : ℝ)) := by simp [hcard]
    have hright : |∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k| ≤
        (d : ℝ) * (2 / (N : ℝ)) := by
      have hcard : (Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ)).card = d := by
        rw [Int.card_Ico]
        omega
      calc |∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k|
          ≤ ∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), |g k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), (2 / (N : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            have hNd : (2 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have hk_ge : (N : ℝ) - (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have habs : (N : ℝ) / 2 ≤ |(k : ℝ) + 1 / 2| := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            dsimp only [g]
            rw [one_div, abs_inv]
            calc |(k : ℝ) + 1 / 2|⁻¹ ≤ ((N : ℝ) / 2)⁻¹ :=
                  inv_anti₀ (by positivity) habs
              _ = 2 / (N : ℝ) := by field_simp
        _ = (d : ℝ) * (2 / (N : ℝ)) := by simp [hcard]
    have hdiff : |(∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k) -
        (∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k)| ≤
        (d : ℝ) * (4 / (N : ℝ)) := by
      calc |(∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k) -
            (∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k)|
          ≤ |∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k| +
            |∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k| := abs_sub _ _
        _ ≤ (d : ℝ) * (2 / (N : ℝ)) + (d : ℝ) * (2 / (N : ℝ)) := add_le_add hleft hright
        _ = (d : ℝ) * (4 / (N : ℝ)) := by ring
    calc 1 / (d : ℝ) * |(∑ k ∈ Finset.Ico (-(N : ℤ) - (d : ℤ)) (-(N : ℤ)), g k) -
          (∑ k ∈ Finset.Ico ((N : ℤ) - (d : ℤ)) (N : ℤ), g k)|
        ≤ 1 / (d : ℝ) * ((d : ℝ) * (4 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 4 / (N : ℝ) := by field_simp [hd_rpos.ne']
  have htend_zero : Filter.Tendsto (fun N : ℕ => ∑ n ∈ F N, f n) Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound (tendsto_const_div_atTop_nhds_zero_nat 4)
  have htend_tsum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ F N, f n) Filter.atTop (nhds (∑' n : ℤ, f n)) :=
    hf.hasSum.comp hF_top
  have htsum_zero : ∑' n : ℤ, f n = 0 := tendsto_nhds_unique htend_tsum htend_zero
  have hres := hf.hasSum
  rw [htsum_zero] at hres
  exact hres

private lemma hasSum_offdiag (i j : ℤ) (hij : i ≠ j) :
    HasSum (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)))
      0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hasSum_offdiag_lt i j hlt
  · have h := hasSum_offdiag_lt j i hgt
    have hfun : (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (j : ℝ) + 1 / 2) * ((n : ℝ) - (i : ℝ) + 1 / 2))) =
        (fun n : ℤ => (1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2))) := by
      ext n
      rw [mul_comm]
    rwa [hfun] at h

private lemma hasSum_R_sq (a : ℤ →₀ ℝ) :
    HasSum (fun n : ℤ => |OMA.S_arxiv_2210_00027.R a n| ^ (2 : ℝ))
      (a.sum (fun _ x => |x| ^ (2 : ℝ))) := by
  have hterm : ∀ i ∈ a.support, ∀ j ∈ a.support,
      HasSum (fun n : ℤ =>
        (1 / Real.pi ^ 2) * (a i * a j) *
          ((1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2))))
        (if i = j then |a i| ^ (2 : ℝ) else 0) := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      have hmul := (hasSum_diag i).mul_left ((1 / Real.pi ^ 2) * (a i * a i))
      have hval : (1 / Real.pi ^ 2) * (a i * a i) * Real.pi ^ 2 = |a i| ^ (2 : ℝ) := by
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        rw [Real.rpow_two, sq_abs, mul_assoc, mul_comm (a i * a i), ← mul_assoc,
          one_div_mul_cancel hpi, one_mul, ← sq]
      rw [if_pos rfl, ← hval]
      exact hmul
    · have hmul := (hasSum_offdiag i j hij).mul_left ((1 / Real.pi ^ 2) * (a i * a j))
      simpa [hij] using hmul
  have hdouble : HasSum
      (fun n : ℤ =>
        ∑ i ∈ a.support, ∑ j ∈ a.support,
          (1 / Real.pi ^ 2) * (a i * a j) *
            ((1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2))))
      (∑ i ∈ a.support, ∑ j ∈ a.support, if i = j then |a i| ^ (2 : ℝ) else 0) :=
    hasSum_sum fun i hi => hasSum_sum fun j hj => hterm i hi j hj
  have hfun : (fun n : ℤ =>
        ∑ i ∈ a.support, ∑ j ∈ a.support,
          (1 / Real.pi ^ 2) * (a i * a j) *
            ((1 : ℝ) / (((n : ℝ) - (i : ℝ) + 1 / 2) * ((n : ℝ) - (j : ℝ) + 1 / 2)))) =
      (fun n : ℤ => |OMA.S_arxiv_2210_00027.R a n| ^ (2 : ℝ)) := by
    ext n
    symm
    rw [Real.rpow_two, sq_abs]
    unfold OMA.S_arxiv_2210_00027.R
    rw [Finsupp.sum, mul_pow, sq (∑ j ∈ a.support, a j / (((n : ℝ) - (j : ℝ)) + 1 / 2)),
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_pow, div_mul_div_comm, ← mul_one_div (a i * a j), ← mul_assoc]
  have hval : (∑ i ∈ a.support, ∑ j ∈ a.support, if i = j then |a i| ^ (2 : ℝ) else 0) =
      a.sum (fun _ x => |x| ^ (2 : ℝ)) := by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  rwa [hfun, hval] at hdouble

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1.H1 := by
  unfold OMA.R_arxiv_2210_00027_R1.H1
  rw [hilbertNorm_two]
  constructor
  · refine ⟨by norm_num, fun a => ?_⟩
    have h := hasSum_R_sq a
    refine ⟨h.summable, ?_⟩
    rw [h.tsum_eq, Real.one_rpow, one_mul]
  · intro C hC
    rcases hC with ⟨hC0, hC_bound⟩
    let a : ℤ →₀ ℝ := Finsupp.single (0 : ℤ) (1 : ℝ)
    have hbound := (hC_bound a).2
    have hsq := (hasSum_R_sq a).tsum_eq
    have ha_norm : a.sum (fun _ x => |x| ^ (2 : ℝ)) = 1 := by
      dsimp only [a]
      rw [Finsupp.sum_single_index (by norm_num)]
      norm_num
    rw [hsq, ha_norm, mul_one, Real.rpow_two] at hbound
    nlinarith
