import FormalConjectures.ErdosProblems.«30»

/-! Shorter proof of Lindström's Sidon set bound (Erdős Problem 30). -/

open Finset

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.lindstrom := by
  intro N
  dsimp [Erdos30.h, Finset.maxSidonSubsetCard]
  refine (Nat.cast_le (α := ℝ).mpr (Finset.sup_le fun A hA => ?_)).trans (Nat.floor_le (by positivity))
  rw [mem_filter, mem_powerset] at hA
  refine Nat.le_floor ?_
  by_cases h0 : N = 0
  · subst h0; simp [subset_empty.mp (by simpa using hA.1)]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r := ⌊u⌋₊ + 1
  have hr1 : u < r := by exact_mod_cast Nat.lt_floor_add_one u
  have hr2 : (r : ℝ) ≤ u + 1 := by have := Nat.floor_le (by positivity : 0 ≤ u); push_cast [r]; linarith
  by_cases hkr : k ≤ r
  · have : (k : ℝ) ≤ r := Nat.cast_le.mpr hkr; linarith [Real.sqrt_nonneg N]
  let e := A.orderEmbOfFin rfl
  let a i := if h : i < k then e ⟨i, h⟩ else 0
  have hlt {i j} (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos (hij.trans hj), dif_pos hj]; exact e.strictMono hij
  have hmem {i} (hi : i < k) : a i ∈ A := by simp only [a, dif_pos hi]; exact A.orderEmbOfFin_mem rfl _
  have ha_inj {i j} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j := by
    simp only [a, dif_pos hi, dif_pos hj] at h; exact congrArg Fin.val (e.injective h)
  let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 r).sigma fun d => range (k - d)
  let df (p : Σ _ : ℕ, ℕ) := a (p.2 + p.1) - a p.2
  have hp {p} (h : p ∈ P) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    simp only [P, mem_sigma, mem_Icc, mem_range] at h; omega
  have hinj : Set.InjOn df (P : Set _) := by
    rintro ⟨d1, j1⟩ h1 ⟨d2, j2⟩ h2 heq
    have m1 := hp (mem_coe.mp h1); have m2 := hp (mem_coe.mp h2); dsimp [df] at m1 m2 heq
    have h := Finset.IsSidon.eq_of_tsub hA.2 (hmem m1.2.2) (hmem (by omega))
      (hmem m2.2.2) (hmem (by omega)) (hlt (by omega) m1.2.2) (hlt (by omega) m2.2.2) heq
    have := ha_inj m1.2.2 m2.2.2 h.1; have := ha_inj (by omega) (by omega) h.2
    congr 1; omega
  have h2S : 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  set S := ∑ d ∈ Icc 1 r, d
  have hP : P.card + S = r * k := by
    rw [card_sigma]; simp only [card_range, S, ← sum_add_distrib]
    exact (sum_congr rfl fun d hd => Nat.sub_add_cancel (by have := (mem_Icc.mp hd).2; omega)).trans
      (by simp [Nat.card_Icc])
  have hup : ∑ p ∈ P, df p ≤ S * N := by
    rw [sum_sigma, sum_mul]
    refine sum_le_sum fun d hd => ?_
    have ⟨hd1, hdr⟩ := mem_Icc.mp hd
    have hadd : ∑ j ∈ range (k - d), df ⟨d, j⟩ + ∑ j ∈ range (k - d), a j = ∑ j ∈ range (k - d), a (d + j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => by
        dsimp only [df]; rw [add_comm d j]
        exact Nat.sub_add_cancel (hlt (by omega) (by rw [mem_range] at hj; omega)).le
    have h1 := sum_range_add a d (k - d)
    have h2 := sum_range_add a (k - d) d
    rw [show d + (k - d) = k - d + d by omega] at h1
    have htail : ∑ j ∈ range d, a (k - d + j) ≤ d * N :=
      (sum_le_sum fun j _ => by by_cases h : k - d + j < k; exact (mem_Icc.mp (hA.1 (hmem h))).2; simp [a, h]).trans_eq (by simp)
    omega
  have hlo : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, df p := by
    have tri (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) : D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
      induction hn : D.card generalizing D with
      | zero => simp
      | succ m ih =>
        have hne : D.Nonempty := card_pos.mp (by omega)
        have hM := max'_mem D hne
        have : D.card ≤ D.max' hne :=
          (card_le_card (t := Icc 1 (D.max' hne)) fun x hx => mem_Icc.mpr ⟨hD x hx, le_max' D x hx⟩).trans (by simp)
        have := ih (D.erase (D.max' hne)) (fun x hx => hD x (mem_of_mem_erase hx)) (by rw [card_erase_of_mem hM, hn]; omega)
        rw [← add_sum_erase _ _ hM]; nlinarith
    have h := tri (P.image df) fun x hx => by
      obtain ⟨p, h, rfl⟩ := mem_image.mp hx; have hm := hp h
      have := hlt (i := p.2) (j := p.2 + p.1) (by omega) hm.2.2; dsimp [df]; omega
    rwa [card_image_of_injOn hinj, sum_image fun _ hx _ hy => hinj hx hy] at h
  have hineq : (P.card : ℝ) ^ 2 ≤ r * (r + 1) * N := by
    have : (P.card : ℝ) * (P.card + 1) ≤ r * (r + 1) * N := by exact_mod_cast (by nlinarith : P.card * (P.card + 1) ≤ r * (r + 1) * N)
    nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
  have hPR : (P.card : ℝ) + S = r * k := by exact_mod_cast hP
  have h2SR : 2 * (S : ℝ) = r * (r + 1) := by exact_mod_cast h2S
  by_contra! hgt
  set s := (N : ℝ).sqrt
  have hu2 : u ^ 2 = s := by
    rw [show s = (N : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast u 2, ← Real.rpow_mul hN.le]; norm_num
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN.le
  have hPgt : (r : ℝ) * (s + u / 2) < P.card := by nlinarith [show (0 : ℝ) < r by positivity]
  have hru : (N : ℝ) < r * u * s := by
    have : (N : ℝ) = u * (u * s) := by linear_combination -hs2 + s * hu2.symm
    have hpos : 0 < u * s := mul_pos (Real.rpow_pos_of_pos hN (4⁻¹ : ℝ)) (Real.sqrt_pos.mpr hN)
    nlinarith [mul_lt_mul_of_pos_right hr1 hpos]
  have h1 : ((r : ℝ) * (s + u / 2)) ^ 2 < (P.card : ℝ) ^ 2 := by nlinarith [show 0 ≤ (r : ℝ) * (s + u / 2) by positivity]
  nlinarith [show ((r : ℝ) * (s + u / 2)) ^ 2 = r ^ 2 * (N + u * s + u ^ 2 / 4) by linear_combination (r : ℝ) ^ 2 * hs2,
    show 0 ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]
