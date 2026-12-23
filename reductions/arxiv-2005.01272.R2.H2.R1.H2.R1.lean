import OMAReductions.R_arxiv_2005_01272_R2_H2_R1

namespace OMA.R_arxiv_2005_01272_R2_H2_R1_H2_R1

open OMA.S_arxiv_2005_01272 PowerSeries Finset

private lemma phi5_natDegree_loc :
    (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 4 := by
  have hlt : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).degree < (4 : ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
        · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
      · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.2 (by decide)
    · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.2 (by decide)
  have heq : (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) =
      Polynomial.X ^ 4 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow 4
  · rw [Polynomial.degree_X_pow]; exact hlt

private lemma q5_anti_indep
    (f g : PowerSeries ℤ)
    (h : let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
         let Q5 := AdjoinRoot phi
         let z : Q5 := AdjoinRoot.root phi
         let toQ : PowerSeries ℤ → PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
         C (z - z ^ 4) * toQ f + C (z ^ 2 - z ^ 3) * toQ g = 0) :
    f = 0 ∧ g = 0 := by
  let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let Q5 := AdjoinRoot phi
  let z : Q5 := AdjoinRoot.root phi
  let toQ : PowerSeries ℤ →+* PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
  change C (z - z ^ 4) * toQ f + C (z ^ 2 - z ^ 3) * toQ g = 0 at h
  have hzsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    have he := AdjoinRoot.eval₂_root phi
    dsimp only [phi] at he
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at he
    change z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 at he
    linear_combination he
  have hbasis : ∀ a b c d : ℚ,
      algebraMap ℚ Q5 a + algebraMap ℚ Q5 b * z + algebraMap ℚ Q5 c * z ^ 2 + algebraMap ℚ Q5 d * z ^ 3 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := fun a b c d hlin => by
    let p : Polynomial ℚ := Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
    have hmk : AdjoinRoot.mk phi p = 0 := by
      simp only [p, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; exact hlin
    have hdvd : phi ∣ p := AdjoinRoot.mk_eq_zero.1 hmk
    have hp0 : p = 0 := by
      by_contra hne
      have hdeg_le : p.natDegree ≤ 3 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · simp
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hdeg_ge : 4 ≤ p.natDegree := by
        rw [← phi5_natDegree_loc]; exact Polynomial.natDegree_le_of_dvd hdvd hne
      omega
    have hc0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hp0
    have hc1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) hp0
    have hc2 := congrArg (fun q : Polynomial ℚ => q.coeff 2) hp0
    have hc3 := congrArg (fun q : Polynomial ℚ => q.coeff 3) hp0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_zero] at hc0 hc1 hc2 hc3
    norm_num at hc0 hc1 hc2 hc3
    exact ⟨hc0, hc1, hc2, hc3⟩
  have h1 : z - z ^ 4 = 1 + 2 * z + z ^ 2 + z ^ 3 := by linear_combination -hzsum
  have h4 : toQ f + C z * toQ (2 * f) + C (z ^ 2) * toQ (f + g) + C (z ^ 3) * toQ (f - g) = 0 := by
    rw [h1] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at h ⊢
    linear_combination h
  have hcoeff : ∀ n : ℕ, coeff n f = 0 ∧ coeff n g = 0 := fun n => by
    have hn := congrArg (coeff n) h4
    simp only [map_add, map_zero, coeff_C_mul, toQ, coeff_map] at hn
    have hq : algebraMap ℚ Q5 ((coeff n f : ℤ) : ℚ) +
        algebraMap ℚ Q5 ((coeff n (2 * f) : ℤ) : ℚ) * z +
        algebraMap ℚ Q5 ((coeff n (f + g) : ℤ) : ℚ) * z ^ 2 +
        algebraMap ℚ Q5 ((coeff n (f - g) : ℤ) : ℚ) * z ^ 3 = 0 := by
      have hint : ∀ k : ℤ, algebraMap ℚ Q5 (k : ℚ) = (Int.castRingHom Q5) k := fun k => by simp
      rw [hint, hint, hint, hint]
      simp only [map_add, map_sub] at hn ⊢
      linear_combination hn
    obtain ⟨h0, _, h2, _⟩ := hbasis _ _ _ _ hq
    have hf0 : coeff n f = 0 := Int.cast_eq_zero.1 h0
    have hfg0 : coeff n (f + g) = 0 := Int.cast_eq_zero.1 h2
    rw [map_add, hf0, zero_add] at hfg0
    exact ⟨hf0, hfg0⟩
  exact ⟨PowerSeries.ext fun n => (hcoeff n).1, PowerSeries.ext fun n => (hcoeff n).2⟩

set_option maxHeartbeats 600000 in
private lemma crank5_dissect_core
    (eu E5 P1 P2 A B C' D L1 L2 M1 M2 : PowerSeries ℤ)
    (hP1u : IsUnit P1) (hP2u : IsUnit P2)
    (hEPP : E5 * P1 * P2 = eu)
    (hPA : P1 ^ 2 * A = E5 * P2) (hPB : P1 * B = E5) (hPC : P2 * C' = E5) (hPD : P2 ^ 2 * D = E5 * P1)
    (hm1 : P2 ^ 3 * (L1 - 3 * L2) = X * E5 ^ 2 * P1 ^ 2)
    (hm2 : P1 ^ 3 * (3 * L1 + L2 + 1) = E5 ^ 2 * P2 ^ 2)
    (hMω_eq :
      let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
      let Q5 := AdjoinRoot phi
      let z : Q5 := AdjoinRoot.root phi
      let toQ : PowerSeries ℤ → PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
      let p5 : PowerSeries Q5 → PowerSeries Q5 := fun f => PowerSeries.mk fun n => if 5 ∣ n then coeff (n / 5) f else 0
      C (z - z ^ 4) * toQ M1 + C (z ^ 2 - z ^ 3) * toQ M2 =
        (p5 (toQ A) + X * p5 (C (z + z ^ 4 - 1) * toQ B) +
         X ^ 2 * p5 (C (z ^ 2 + z ^ 3) * toQ C') - X ^ 3 * p5 (C (z + z ^ 4) * toQ D)) *
        (p5 (-(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)) -
         X * p5 (C (z - z ^ 4) * toQ (E5 * A)) -
         X ^ 2 * p5 (C (z - z ^ 4 + (z ^ 2 - z ^ 3)) * toQ (E5 * B)) -
         X ^ 3 * p5 (C (z - z ^ 4 - (z ^ 2 - z ^ 3)) * toQ (E5 * C')) -
         X ^ 4 * p5 (C (z ^ 2 - z ^ 3) * toQ (E5 * D)))) :
    let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => PowerSeries.mk fun n => coeff (5 * n + r) f
    eu * d5 4 M1 = 4 * E5 ^ 4 ∧
    eu * d5 4 M2 = -(2 * E5 ^ 4) ∧
    d5 2 M1 = 2 * C' * (L1 - L2) ∧
    d5 0 M1 = -(A * L1) ∧
    d5 1 M2 = B * (L1 - 4 * L2) ∧
    d5 2 M2 = C' * (-6 * L1 + L2 - 2) := by
  let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let Q5 := AdjoinRoot phi
  let z : Q5 := AdjoinRoot.root phi
  let toQ : PowerSeries ℤ →+* PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
  let d5Q : ℕ → PowerSeries Q5 → PowerSeries Q5 := fun r f => PowerSeries.mk fun n => coeff (5 * n + r) f
  let d5 : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => PowerSeries.mk fun n => coeff (5 * n + r) f
  let p5 : PowerSeries Q5 → PowerSeries Q5 := fun f => PowerSeries.mk fun n => if 5 ∣ n then coeff (n / 5) f else 0
  let Calg : PowerSeries Q5 := p5 (toQ A) + X * p5 (C (z + z ^ 4 - 1) * toQ B) +
    X ^ 2 * p5 (C (z ^ 2 + z ^ 3) * toQ C') - X ^ 3 * p5 (C (z + z ^ 4) * toQ D)
  let L : PowerSeries Q5 := p5 (-(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)) -
    X * p5 (C (z - z ^ 4) * toQ (E5 * A)) -
    X ^ 2 * p5 (C (z - z ^ 4 + (z ^ 2 - z ^ 3)) * toQ (E5 * B)) -
    X ^ 3 * p5 (C (z - z ^ 4 - (z ^ 2 - z ^ 3)) * toQ (E5 * C')) -
    X ^ 4 * p5 (C (z ^ 2 - z ^ 3) * toQ (E5 * D))
  change C (z - z ^ 4) * toQ M1 + C (z ^ 2 - z ^ 3) * toQ M2 = Calg * L at hMω_eq
  have hzsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    have he := AdjoinRoot.eval₂_root phi
    dsimp only [phi] at he
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at he
    change z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 at he
    linear_combination he
  have hz5 : z ^ 5 = 1 := by linear_combination (z - 1) * hzsum
  have hE1 : (z + z ^ 4) * (z - z ^ 4) = z ^ 2 - z ^ 3 := by linear_combination -z ^ 3 * hz5
  have hE2 : (z + z ^ 4) * (z ^ 2 - z ^ 3) = (z - z ^ 4) - (z ^ 2 - z ^ 3) := by linear_combination (z - z ^ 2) * hz5
  have hZ23 : z ^ 2 + z ^ 3 = -(1 + (z + z ^ 4)) := by linear_combination hzsum
  have hcmulQ : ∀ (f g : PowerSeries Q5) (n : ℕ), coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := fun f g n => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  have hXmulQ : ∀ (n : ℕ) (f : PowerSeries Q5), coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := fun n f => by
    rw [← pow_one (X : PowerSeries Q5), coeff_X_pow_mul']
  have hd5Q_add : ∀ r f g, d5Q r (f + g) = d5Q r f + d5Q r g := fun r f g => by ext n; dsimp only [d5Q]; simp
  have hd5Q_sub : ∀ r f g, d5Q r (f - g) = d5Q r f - d5Q r g := fun r f g => by ext n; dsimp only [d5Q]; simp
  have hd5Q_C : ∀ r (c : Q5) f, d5Q r (C c * f) = C c * d5Q r f := fun r c f => by ext n; dsimp only [d5Q]; simp [coeff_C_mul]
  have htoQ_d5 : ∀ r f, d5Q r (toQ f) = toQ (d5 r f) := fun r f => by ext n; dsimp only [d5Q, d5, toQ]; simp [coeff_map]
  have htoQ_X : toQ X = X := PowerSeries.map_X _
  have hd5Q_Xp : ∀ r s (hr : r < 5) (hs : s < 5) (f : PowerSeries Q5), d5Q r (X ^ s * p5 f) = if r = s then f else 0 := fun r s hr hs f => by
    ext n; dsimp only [d5Q, p5]; rw [coeff_mk, coeff_X_pow_mul']
    by_cases hrs : r = s
    · subst hrs; rw [if_pos (by omega), if_pos rfl, coeff_mk, if_pos ⟨n, by omega⟩, show (5 * n + r - r) / 5 = n by omega]
    · rw [if_neg hrs, map_zero]; split_ifs with h1
      · rw [coeff_mk, if_neg (by rintro ⟨q, hq⟩; omega)]
      · rfl
  have hd5Q_mul : ∀ (f g : PowerSeries Q5) (r : ℕ) (hr : r < 5),
      d5Q r (f * g) = (∑ s ∈ range (r + 1), d5Q s f * d5Q (r - s) g) + X * ∑ s ∈ Icc (r + 1) 4, d5Q s f * d5Q (r + 5 - s) g := fun f g r hr => by
    ext n; dsimp only [d5Q]
    rw [coeff_mk, hcmulQ, map_add, map_sum, hXmulQ]
    have hpart : ∑ i ∈ range (5 * n + r + 1), coeff i f * coeff (5 * n + r - i) g =
        ∑ s ∈ range 5, ∑ i ∈ (range (5 * n + r + 1)).filter (fun i => i % 5 = s), coeff i f * coeff (5 * n + r - i) g := by
      symm; exact sum_fiberwise_of_maps_to (fun i _ => mem_range.2 (Nat.mod_lt i (by omega))) _
    rw [hpart]
    have hsplit : range 5 = range (r + 1) ∪ Icc (r + 1) 4 := by ext x; simp only [mem_union, mem_range, mem_Icc]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Icc] at h1 h2; omega)]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have hs' : s ≤ r := Nat.le_of_lt_succ (mem_range.1 hs)
      rw [hcmulQ]; refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
      · intro i hi; have := mem_range.1 (mem_filter.1 hi).1; exact mem_range.2 (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq; have h1 := (mem_filter.1 hi₁).2; have h2 := (mem_filter.1 hi₂).2; omega
      · intro k hk; have := mem_range.1 hk; exact ⟨5 * k + s, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
      · intro i hi; have h1 := (mem_filter.1 hi).2; have h2 := mem_range.1 (mem_filter.1 hi).1
        rw [coeff_mk, coeff_mk, show 5 * (i / 5) + s = i by omega, show 5 * (n - i / 5) + (r - s) = 5 * n + r - i by omega]
    · cases n with
      | zero =>
        rw [if_neg (by omega)]; refine sum_eq_zero fun s hs => ?_
        have hs' := mem_Icc.1 hs; refine sum_eq_zero fun i hi => ?_
        have h1 := mem_range.1 (mem_filter.1 hi).1; have h2 := (mem_filter.1 hi).2; omega
      | succ m =>
        rw [if_pos (by omega : 1 ≤ m + 1), Nat.succ_sub_one, map_sum]
        refine sum_congr rfl fun s hs => ?_
        have hs' := mem_Icc.1 hs; rw [hcmulQ]
        refine sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
        · intro i hi; have h1 := mem_range.1 (mem_filter.1 hi).1; have h2 := (mem_filter.1 hi).2; exact mem_range.2 (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq; have h1 := (mem_filter.1 hi₁).2; have h2 := (mem_filter.1 hi₂).2; omega
        · intro k hk; have := mem_range.1 hk; exact ⟨5 * k + s, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
        · intro i hi; have h1 := (mem_filter.1 hi).2; have h2 := mem_range.1 (mem_filter.1 hi).1
          rw [coeff_mk, coeff_mk, show 5 * (i / 5) + s = i by omega, show 5 * (m - i / 5) + (r + 5 - s) = 5 * (m + 1) + r - i by omega]
  have hCalg_dis : ∀ r < 5, d5Q r Calg =
      if r = 0 then toQ A else if r = 1 then C (z + z ^ 4 - 1) * toQ B
      else if r = 2 then C (z ^ 2 + z ^ 3) * toQ C' else if r = 3 then -(C (z + z ^ 4) * toQ D) else 0 := fun r hr => by
    dsimp only [Calg]
    have h0w : p5 (toQ A) = X ^ 0 * p5 (toQ A) := by simp
    have h1w : X * p5 (C (z + z ^ 4 - 1) * toQ B) = X ^ 1 * p5 (C (z + z ^ 4 - 1) * toQ B) := by simp
    rw [hd5Q_sub, hd5Q_add, hd5Q_add, h0w, h1w,
      hd5Q_Xp r 0 hr (by omega), hd5Q_Xp r 1 hr (by omega), hd5Q_Xp r 2 hr (by omega), hd5Q_Xp r 3 hr (by omega)]
    have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  have hL_dis : ∀ r < 5, d5Q r L =
      if r = 0 then -(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)
      else if r = 1 then -(C (z - z ^ 4) * toQ (E5 * A))
      else if r = 2 then -(C (z - z ^ 4 + (z ^ 2 - z ^ 3)) * toQ (E5 * B))
      else if r = 3 then -(C (z - z ^ 4 - (z ^ 2 - z ^ 3)) * toQ (E5 * C'))
      else -(C (z ^ 2 - z ^ 3) * toQ (E5 * D)) := fun r hr => by
    dsimp only [L]
    have h0w : p5 (-(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)) =
        X ^ 0 * p5 (-(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)) := by simp
    have h1w : X * p5 (C (z - z ^ 4) * toQ (E5 * A)) = X ^ 1 * p5 (C (z - z ^ 4) * toQ (E5 * A)) := by simp
    rw [hd5Q_sub, hd5Q_sub, hd5Q_sub, hd5Q_sub, h0w, h1w,
      hd5Q_Xp r 0 hr (by omega), hd5Q_Xp r 1 hr (by omega), hd5Q_Xp r 2 hr (by omega),
      hd5Q_Xp r 3 hr (by omega), hd5Q_Xp r 4 hr (by omega)]
    have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  have hE_BC : eu * (E5 * B * C') = E5 ^ 4 := by
    rw [← hEPP]
    calc E5 * P1 * P2 * (E5 * B * C') = E5 ^ 2 * (P1 * B) * (P2 * C') := by ring
      _ = E5 ^ 4 := by rw [hPB, hPC]; ring
  have hC_s1_u : C (z + z ^ 4 - 1) * C (z - z ^ 4) = -C (z - z ^ 4) + C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z + z ^ 4 - 1) * (z - z ^ 4) = -(z - z ^ 4) + (z ^ 2 - z ^ 3) by linear_combination hE1]
    simp only [map_add, map_neg]
  have hC_s1_v : C (z + z ^ 4 - 1) * C (z ^ 2 - z ^ 3) = C (z - z ^ 4) - 2 * C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z + z ^ 4 - 1) * (z ^ 2 - z ^ 3) = (z - z ^ 4) - 2 * (z ^ 2 - z ^ 3) by linear_combination hE2]
    simp only [map_sub, map_mul, map_ofNat]
  have hC_t_u : C (z ^ 2 + z ^ 3) * C (z - z ^ 4) = -C (z - z ^ 4) - C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z ^ 2 + z ^ 3) * (z - z ^ 4) = -(z - z ^ 4) - (z ^ 2 - z ^ 3) by linear_combination (z - z ^ 4) * hZ23 - hE1]
    simp only [map_sub, map_neg]
  have hC_t_v : C (z ^ 2 + z ^ 3) * C (z ^ 2 - z ^ 3) = -C (z - z ^ 4) := by
    rw [← map_mul, show (z ^ 2 + z ^ 3) * (z ^ 2 - z ^ 3) = -(z - z ^ 4) by linear_combination (z ^ 2 - z ^ 3) * hZ23 - hE2]
    simp only [map_neg]
  have hC_s_uv : C (z + z ^ 4) * C (z - z ^ 4 + (z ^ 2 - z ^ 3)) = C (z - z ^ 4) := by
    rw [← map_mul, show (z + z ^ 4) * (z - z ^ 4 + (z ^ 2 - z ^ 3)) = z - z ^ 4 by linear_combination hE1 + hE2]
  have hC_s_umv : C (z + z ^ 4) * C (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -C (z - z ^ 4) + 2 * C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z + z ^ 4) * (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -(z - z ^ 4) + 2 * (z ^ 2 - z ^ 3) by linear_combination hE1 - hE2]
    simp only [map_add, map_neg, map_mul, map_ofNat]
  have hC_t_umv : C (z ^ 2 + z ^ 3) * C (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z ^ 2 + z ^ 3) * (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -(z ^ 2 - z ^ 3) by linear_combination (z - z ^ 4 - (z ^ 2 - z ^ 3)) * hZ23 - hE1 + hE2]
    simp only [map_neg]
  have hC_s_v : C (z + z ^ 4) * C (z ^ 2 - z ^ 3) = C (z - z ^ 4) - C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, hE2]; simp only [map_sub]
  have hC_r4_1 : C (z + z ^ 4 - 1) * C (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -2 * C (z - z ^ 4) + 3 * C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z + z ^ 4 - 1) * (z - z ^ 4 - (z ^ 2 - z ^ 3)) = -2 * (z - z ^ 4) + 3 * (z ^ 2 - z ^ 3) by linear_combination hE1 - hE2]
    simp only [map_add, map_mul, map_neg, map_ofNat]
  have hC_r4_2 : C (z ^ 2 + z ^ 3) * C (z - z ^ 4 + (z ^ 2 - z ^ 3)) = -2 * C (z - z ^ 4) - C (z ^ 2 - z ^ 3) := by
    rw [← map_mul, show (z ^ 2 + z ^ 3) * (z - z ^ 4 + (z ^ 2 - z ^ 3)) = -2 * (z - z ^ 4) - (z ^ 2 - z ^ 3) by linear_combination (z - z ^ 4 + (z ^ 2 - z ^ 3)) * hZ23 - hE1 - hE2]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
  have hC_r4_3 : C (z + z ^ 4) * C (z - z ^ 4) = C (z ^ 2 - z ^ 3) := by rw [← map_mul, hE1]
  have hAB_mao : E5 * A * B = C' * (3 * L1 + L2 + 1) := by
    apply ((hP1u.pow 3).mul hP2u).mul_left_cancel
    calc P1 ^ 3 * P2 * (E5 * A * B) = E5 * P2 * (P1 ^ 2 * A) * (P1 * B) := by ring
      _ = E5 ^ 3 * P2 ^ 2 := by rw [hPA, hPB]; ring
      _ = E5 * (P1 ^ 3 * (3 * L1 + L2 + 1)) := by rw [hm2]; ring
      _ = P1 ^ 3 * (P2 * C') * (3 * L1 + L2 + 1) := by rw [hPC]; ring
      _ = P1 ^ 3 * P2 * (C' * (3 * L1 + L2 + 1)) := by ring
  have hDD_mao : X * E5 * D * D = C' * (L1 - 3 * L2) := by
    apply (hP2u.pow 4).mul_left_cancel
    calc P2 ^ 4 * (X * E5 * D * D) = X * E5 * (P2 ^ 2 * D) ^ 2 := by ring
      _ = X * E5 ^ 3 * P1 ^ 2 := by rw [hPD]; ring
      _ = E5 * (P2 ^ 3 * (L1 - 3 * L2)) := by rw [hm1]; ring
      _ = P2 ^ 3 * (P2 * C') * (L1 - 3 * L2) := by rw [hPC]; ring
      _ = P2 ^ 4 * (C' * (L1 - 3 * L2)) := by ring
  have hCD_mao : X * E5 * C' * D = B * (L1 - 3 * L2) := by
    apply (hP1u.mul (hP2u.pow 3)).mul_left_cancel
    calc P1 * P2 ^ 3 * (X * E5 * C' * D) = X * E5 * P1 * (P2 * C') * (P2 ^ 2 * D) := by ring
      _ = E5 * (X * E5 ^ 2 * P1 ^ 2) := by rw [hPC, hPD]; ring
      _ = (P1 * B) * (P2 ^ 3 * (L1 - 3 * L2)) := by rw [hPB, hm1]
      _ = P1 * P2 ^ 3 * (B * (L1 - 3 * L2)) := by ring
  -- Residue r = 4:
  have hr4 : d5 4 M1 = 4 * (E5 * B * C') ∧ d5 4 M2 = -(2 * (E5 * B * C')) := by
    have h := congrArg (d5Q 4) hMω_eq
    rw [hd5Q_add, hd5Q_C, hd5Q_C, htoQ_d5, htoQ_d5, hd5Q_mul _ _ 4 (by omega)] at h
    simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 5 4 = ∅ by decide, sum_empty,
      mul_zero, add_zero, Nat.reduceEqDiff, Nat.reduceSub,
      hCalg_dis 0 (by omega), hCalg_dis 1 (by omega), hCalg_dis 2 (by omega), hCalg_dis 3 (by omega), hCalg_dis 4 (by omega),
      hL_dis 0 (by omega), hL_dis 1 (by omega), hL_dis 2 (by omega), hL_dis 3 (by omega), hL_dis 4 (by omega), ↓reduceIte] at h
    have hzero : C (z - z ^ 4) * toQ (d5 4 M1 - 4 * (E5 * B * C')) +
        C (z ^ 2 - z ^ 3) * toQ (d5 4 M2 + 2 * (E5 * B * C')) = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat] at h hC_r4_1 hC_r4_2 hC_r4_3 ⊢
      linear_combination h - toQ B * toQ E5 * toQ C' * hC_r4_1 -
        toQ C' * toQ E5 * toQ B * hC_r4_2 + toQ D * toQ E5 * toQ A * hC_r4_3
    obtain ⟨h1, h2⟩ := q5_anti_indep _ _ hzero
    exact ⟨sub_eq_zero.1 h1, eq_neg_of_add_eq_zero_left h2⟩
  -- Residue r = 2:
  have hr2 : d5 2 M1 = 2 * C' * (L1 - L2) ∧ d5 2 M2 = C' * (-6 * L1 + L2 - 2) := by
    have h := congrArg (d5Q 2) hMω_eq
    rw [hd5Q_add, hd5Q_C, hd5Q_C, htoQ_d5, htoQ_d5, hd5Q_mul _ _ 2 (by omega)] at h
    simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 3 4 = {3, 4} by decide, sum_insert,
      mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceSub, Nat.reduceAdd,
      hCalg_dis 0 (by omega), hCalg_dis 1 (by omega), hCalg_dis 2 (by omega), hCalg_dis 3 (by omega), hCalg_dis 4 (by omega),
      hL_dis 0 (by omega), hL_dis 1 (by omega), hL_dis 2 (by omega), hL_dis 3 (by omega), hL_dis 4 (by omega), ↓reduceIte, zero_mul, add_zero] at h
    have h1m := congrArg toQ hAB_mao; have h2m := congrArg toQ hDD_mao
    have hzero : C (z - z ^ 4) * toQ (d5 2 M1 - 2 * C' * (L1 - L2)) +
        C (z ^ 2 - z ^ 3) * toQ (d5 2 M2 - C' * (-6 * L1 + L2 - 2)) = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat, map_one, map_neg, htoQ_X] at h hC_s1_u hC_t_u hC_t_v hC_s_v h1m h2m ⊢
      linear_combination h - toQ B * toQ E5 * toQ A * hC_s1_u -
        toQ C' * toQ L1 * hC_t_u - toQ C' * toQ L2 * hC_t_v +
        X * toQ D * toQ E5 * toQ D * hC_s_v -
        (2 * (C (z ^ 2) - C (z ^ 3))) * h1m +
        ((C z - C (z ^ 4)) - (C (z ^ 2) - C (z ^ 3))) * h2m
    obtain ⟨h1, h2⟩ := q5_anti_indep _ _ hzero
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  -- Residue r = 0:
  have hr0 : d5 0 M1 = -(A * L1) := by
    have h := congrArg (d5Q 0) hMω_eq
    rw [hd5Q_add, hd5Q_C, hd5Q_C, htoQ_d5, htoQ_d5, hd5Q_mul _ _ 0 (by omega)] at h
    simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 1 4 = {1, 2, 3, 4} by decide, sum_insert,
      mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub,
      hCalg_dis 0 (by omega), hCalg_dis 1 (by omega), hCalg_dis 2 (by omega), hCalg_dis 3 (by omega), hCalg_dis 4 (by omega),
      hL_dis 0 (by omega), hL_dis 1 (by omega), hL_dis 2 (by omega), hL_dis 3 (by omega), hL_dis 4 (by omega), ↓reduceIte, zero_mul, add_zero] at h
    have hzero : C (z - z ^ 4) * toQ (d5 0 M1 + A * L1) +
        C (z ^ 2 - z ^ 3) * toQ (d5 0 M2 + A * L2 - 2 * X * E5 * B * D - X * E5 * C' * C') = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat, map_one, htoQ_X] at h hC_s1_v hC_t_umv hC_s_uv ⊢
      linear_combination h - X * toQ B * toQ E5 * toQ D * hC_s1_v -
        X * toQ C' * toQ E5 * toQ C' * hC_t_umv + X * toQ D * toQ E5 * toQ B * hC_s_uv
    exact eq_neg_of_add_eq_zero_left (q5_anti_indep _ _ hzero).1
  -- Residue r = 1:
  have hr1 : d5 1 M2 = B * (L1 - 4 * L2) := by
    have h := congrArg (d5Q 1) hMω_eq
    rw [hd5Q_add, hd5Q_C, hd5Q_C, htoQ_d5, htoQ_d5, hd5Q_mul _ _ 1 (by omega)] at h
    simp only [sum_range_succ, sum_range_zero, zero_add, show Icc 2 4 = {2, 3, 4} by decide, sum_insert,
      mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub, Nat.reduceAdd,
      hCalg_dis 0 (by omega), hCalg_dis 1 (by omega), hCalg_dis 2 (by omega), hCalg_dis 3 (by omega), hCalg_dis 4 (by omega),
      hL_dis 0 (by omega), hL_dis 1 (by omega), hL_dis 2 (by omega), hL_dis 3 (by omega), hL_dis 4 (by omega), ↓reduceIte, zero_mul, add_zero] at h
    have hm := congrArg toQ hCD_mao
    have hzero : C (z - z ^ 4) * toQ (d5 1 M1 + E5 * A * A - B * L1 + B * L2) +
        C (z ^ 2 - z ^ 3) * toQ (d5 1 M2 - B * (L1 - 4 * L2)) = 0 := by
      simp only [map_sub, map_add, map_mul, map_ofNat, map_one, htoQ_X] at h hC_s1_u hC_s1_v hC_t_v hC_s_umv hm ⊢
      linear_combination h - toQ B * toQ L1 * hC_s1_u - toQ B * toQ L2 * hC_s1_v -
        X * toQ C' * toQ E5 * toQ D * hC_t_v + X * toQ D * toQ E5 * toQ C' * hC_s_umv +
        (2 * (C (z ^ 2) - C (z ^ 3))) * hm
    exact sub_eq_zero.1 (q5_anti_indep _ _ hzero).2
  refine ⟨?_, ?_, hr2.1, hr0, hr1, hr2.2⟩
  · change eu * d5 4 M1 = 4 * E5 ^ 4
    rw [hr4.1]; calc eu * (4 * (E5 * B * C')) = 4 * (eu * (E5 * B * C')) := by ring
      _ = 4 * E5 ^ 4 := by rw [hE_BC]
  · change eu * d5 4 M2 = -(2 * E5 ^ 4)
    rw [hr4.2]; calc eu * -(2 * (E5 * B * C')) = -(2 * (eu * (E5 * B * C'))) := by ring
      _ = -(2 * E5 ^ 4) := by rw [hE_BC]

def H1 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let Q5 := AdjoinRoot phi
  let z : Q5 := AdjoinRoot.root phi
  let toQ : PowerSeries ℤ → PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
  let qp : Q5 → PowerSeries Q5 := fun a => mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  let lam : Q5 → PowerSeries Q5 := fun a => mk fun n => ∑ d ∈ n.divisors, a ^ d
  let M1 : PowerSeries ℤ := mk fun n => Mω 1 5 n - Mω 4 5 n
  let M2 : PowerSeries ℤ := mk fun n => Mω 2 5 n - Mω 3 5 n
  qp z * qp (z ^ 4) * (C (z - z ^ 4) * toQ M1 + C (z ^ 2 - z ^ 3) * toQ M2) = toQ eu * (lam (z ^ 4) - lam z)

def H2 : Prop :=
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J (r : ℤ) : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + r * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let i := Ring.inverse (M₀ := PowerSeries ℤ)
  let P1 := i E5 * J 1
  let P2 := i E5 * J 2
  let A := E5 * P2 * i P1 ^ 2
  let B := E5 * i P1
  let C' := E5 * i P2
  let D := E5 * P1 * i P2 ^ 2
  let L (a b : ℕ) : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = a then (1 : ℤ) else if d % 5 = b then -1 else 0
  let L1 := L 1 4
  let L2 := L 2 3
  let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let Q5 := AdjoinRoot phi
  let z : Q5 := AdjoinRoot.root phi
  let u := z - z ^ 4
  let v := z ^ 2 - z ^ 3
  let s := z + z ^ 4
  let t := PowerSeries.map (Int.castRingHom Q5)
  let p5 (f : PowerSeries Q5) : PowerSeries Q5 := mk fun n => if 5 ∣ n then coeff (n / 5) f else 0
  let f5 (c : Q5) (x : PowerSeries ℤ) := p5 (C c * t x)
  let d5 (r : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ := mk fun n => coeff (5 * n + r) f
  let lam (a : Q5) : PowerSeries Q5 := mk fun n => ∑ d ∈ n.divisors, a ^ d
  let qp (a : Q5) : PowerSeries Q5 := mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  (E5 * P1 * P2 = eu ∧ P1 * d5 0 eu = E5 * P2 ∧ d5 1 eu = -E5 ∧ P2 * d5 2 eu = -(E5 * P1) ∧ d5 3 eu = 0 ∧ d5 4 eu = 0) →
  qp z * qp (z ^ 4) * (p5 (t A) + X * f5 (s - 1) B + X ^ 2 * f5 (z ^ 2 + z ^ 3) C' - X ^ 3 * f5 s D) = t eu ∧
  P2 ^ 3 * (L1 - 3 * L2) = X * E5 ^ 2 * P1 ^ 2 ∧
  P1 ^ 3 * (3 * L1 + L2 + 1) = E5 ^ 2 * P2 ^ 2 ∧
  lam (z ^ 4) - lam z = p5 (-(C u * t L1 + C v * t L2)) - X * f5 u (E5 * A) - X ^ 2 * f5 (u + v) (E5 * B) - X ^ 3 * f5 (u - v) (E5 * C') - X ^ 4 * f5 v (E5 * D)
theorem main : H1 → H2 → OMA.R_arxiv_2005_01272_R2_H2_R1.H2 := by
  intro h1 h2 hbase
  let eu : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let E5 : PowerSeries ℤ := mk fun n => if 5 ∣ n then coeff (n / 5) eu else 0
  let J1 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let J2 : PowerSeries ℤ := mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let P1 := Ring.inverse E5 * J1
  let P2 := Ring.inverse E5 * J2
  let A := E5 * P2 * (Ring.inverse P1) ^ 2
  let B := E5 * Ring.inverse P1
  let C' := E5 * Ring.inverse P2
  let D := E5 * P1 * (Ring.inverse P2) ^ 2
  let L1 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0
  let L2 : PowerSeries ℤ := mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0
  let M1 : PowerSeries ℤ := mk fun n => Mω 1 5 n - Mω 4 5 n
  let M2 : PowerSeries ℤ := mk fun n => Mω 2 5 n - Mω 3 5 n
  let phi : Polynomial ℚ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let Q5 := AdjoinRoot phi
  let z : Q5 := AdjoinRoot.root phi
  let toQ : PowerSeries ℤ → PowerSeries Q5 := PowerSeries.map (Int.castRingHom Q5)
  let p5 : PowerSeries Q5 → PowerSeries Q5 := fun f => mk fun n => if 5 ∣ n then coeff (n / 5) f else 0
  let lam : Q5 → PowerSeries Q5 := fun a => mk fun n => ∑ d ∈ n.divisors, a ^ d
  let qp : Q5 → PowerSeries Q5 := fun a => mk fun n => coeff n (∏ j ∈ range (n + 1), (1 - C a * X ^ (j + 1)))
  have hJ1eq : (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) := by
    ext n; simp only [coeff_mk, one_mul]
  have hbase' : E5 * (Ring.inverse E5 * (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0)) * P2 = eu ∧
      (Ring.inverse E5 * (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0)) * (PowerSeries.mk fun n => coeff (5 * n + 0) eu) = E5 * P2 ∧
      (PowerSeries.mk fun n => coeff (5 * n + 1) eu) = -E5 ∧
      P2 * (PowerSeries.mk fun n => coeff (5 * n + 2) eu) = -(E5 * (Ring.inverse E5 * (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0))) ∧
      (PowerSeries.mk fun n => coeff (5 * n + 3) eu) = 0 ∧
      (PowerSeries.mk fun n => coeff (5 * n + 4) eu) = 0 := by
    rw [hJ1eq]; exact hbase
  have h2res := h2 hbase'
  dsimp only at h2res
  rw [hJ1eq] at h2res
  rcases h2res with ⟨hGarv, hm1, hm2, hLam⟩
  have heuc : constantCoeff eu = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [eu]; rw [coeff_mk]; decide
  have hE5c : constantCoeff E5 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [E5]; rw [coeff_mk, if_pos (dvd_zero 5), Nat.zero_div, coeff_zero_eq_constantCoeff, heuc]
  have hJ1c : constantCoeff J1 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J1]; rw [coeff_mk]; decide
  have hJ2c : constantCoeff J2 = 1 := by
    rw [← coeff_zero_eq_constantCoeff]; dsimp only [J2]; rw [coeff_mk]; decide
  have heuu : IsUnit eu := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [heuc]; exact isUnit_one)
  have hE5u : IsUnit E5 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hE5c]; exact isUnit_one)
  have hP1c : constantCoeff P1 = 1 := by
    have h0 := congrArg constantCoeff (Ring.inverse_mul_cancel E5 hE5u)
    rw [map_mul, hE5c, mul_one, map_one] at h0; dsimp only [P1]; rw [map_mul, h0, hJ1c, one_mul]
  have hP2c : constantCoeff P2 = 1 := by
    have h0 := congrArg constantCoeff (Ring.inverse_mul_cancel E5 hE5u)
    rw [map_mul, hE5c, mul_one, map_one] at h0; dsimp only [P2]; rw [map_mul, h0, hJ2c, one_mul]
  have hP1u : IsUnit P1 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hP1c]; exact isUnit_one)
  have hP2u : IsUnit P2 := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hP2c]; exact isUnit_one)
  have hPA : P1 ^ 2 * A = E5 * P2 := by
    dsimp only [A]; calc P1 ^ 2 * (E5 * P2 * Ring.inverse P1 ^ 2) = E5 * P2 * (Ring.inverse P1 * P1) ^ 2 := by ring
      _ = E5 * P2 := by rw [Ring.inverse_mul_cancel P1 hP1u, one_pow, mul_one]
  have hPB : P1 * B = E5 := by
    dsimp only [B]; calc P1 * (E5 * Ring.inverse P1) = E5 * (Ring.inverse P1 * P1) := by ring
      _ = E5 := by rw [Ring.inverse_mul_cancel P1 hP1u, mul_one]
  have hPC : P2 * C' = E5 := by
    dsimp only [C']; calc P2 * (E5 * Ring.inverse P2) = E5 * (Ring.inverse P2 * P2) := by ring
      _ = E5 := by rw [Ring.inverse_mul_cancel P2 hP2u, mul_one]
  have hPD : P2 ^ 2 * D = E5 * P1 := by
    dsimp only [D]; calc P2 ^ 2 * (E5 * P1 * Ring.inverse P2 ^ 2) = E5 * P1 * (Ring.inverse P2 * P2) ^ 2 := by ring
      _ = E5 * P1 := by rw [Ring.inverse_mul_cancel P2 hP2u, one_pow, mul_one]
  have hqpu : ∀ a : Q5, IsUnit (qp a) := fun a =>
    PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← coeff_zero_eq_constantCoeff]; dsimp only [qp]; rw [coeff_mk, range_one, prod_singleton]; simp)
  have hMω_eq : C (z - z ^ 4) * toQ M1 + C (z ^ 2 - z ^ 3) * toQ M2 =
      (p5 (toQ A) + X * p5 (C (z + z ^ 4 - 1) * toQ B) +
       X ^ 2 * p5 (C (z ^ 2 + z ^ 3) * toQ C') - X ^ 3 * p5 (C (z + z ^ 4) * toQ D)) *
      (p5 (-(C (z - z ^ 4) * toQ L1 + C (z ^ 2 - z ^ 3) * toQ L2)) -
       X * p5 (C (z - z ^ 4) * toQ (E5 * A)) -
       X ^ 2 * p5 (C (z - z ^ 4 + (z ^ 2 - z ^ 3)) * toQ (E5 * B)) -
       X ^ 3 * p5 (C (z - z ^ 4 - (z ^ 2 - z ^ 3)) * toQ (E5 * C')) -
       X ^ 4 * p5 (C (z ^ 2 - z ^ 3) * toQ (E5 * D))) := by
    apply ((hqpu z).mul (hqpu (z ^ 4))).mul_left_cancel
    change qp z * qp (z ^ 4) * (C (z - z ^ 4) * toQ M1 + C (z ^ 2 - z ^ 3) * toQ M2) = toQ eu * (lam (z ^ 4) - lam z) at h1
    change qp z * qp (z ^ 4) * (p5 (toQ A) + X * p5 (C (z + z ^ 4 - 1) * toQ B) + X ^ 2 * p5 (C (z ^ 2 + z ^ 3) * toQ C') - X ^ 3 * p5 (C (z + z ^ 4) * toQ D)) = toQ eu at hGarv
    rw [h1, ← mul_assoc, hGarv, hLam]
  obtain ⟨hM1_4, hM2_4, hM1_2, hM1_0, hM2_1, hM2_2⟩ :=
    crank5_dissect_core eu E5 P1 P2 A B C' D L1 L2 M1 M2 hP1u hP2u hbase.1 hPA hPB hPC hPD hm1 hm2 hMω_eq
  refine ⟨?_, hm1, hm2, hM1_4, hM1_2, hM1_0, hM2_1, hM2_2⟩
  intro n
  have hsum : eu * ((PowerSeries.mk fun n => coeff (5 * n + 4) M1) + 2 * (PowerSeries.mk fun n => coeff (5 * n + 4) M2)) = eu * 0 := by
    rw [mul_zero]; linear_combination hM1_4 + 2 * hM2_4
  have h0 := heuu.mul_left_cancel hsum
  have hc := congrArg (coeff n) h0
  rw [show (2 : PowerSeries ℤ) * (PowerSeries.mk fun n => coeff (5 * n + 4) M2) = C 2 * (PowerSeries.mk fun n => coeff (5 * n + 4) M2) from rfl] at hc
  simp only [map_add, map_zero, coeff_C_mul, M1, M2, coeff_mk] at hc
  linarith

end OMA.R_arxiv_2005_01272_R2_H2_R1_H2_R1
