import OMAStatements.S_mo_331526

namespace Mo331526Proof

open Polynomial
open scoped Classical

abbrev k2 := ZMod 2
abbrev Ps := Polynomial k2
abbrev Ks := RatFunc k2
abbrev R0 := Polynomial Ks
abbrev F := FractionRing R0

/-! ### Section 1: Weighted Liouville discrete valuations `vi` on `F = Frac(𝔽₂(s)[t])` -/

/-- Canonical embedding `𝔽₂[s][t] →+* 𝔽₂(s)[t] = R0`. -/
noncomputable def pstToR0 : Polynomial Ps →+* R0 :=
  Polynomial.mapRingHom (algebraMap Ps Ks)

lemma pstToR0_injective : Function.Injective pstToR0 :=
  Polynomial.map_injective _ (IsFractionRing.injective Ps Ks)

/-- Canonical embedding `𝔽₂[t] →+* R0` (viewing `t` as the outer variable `X`). -/
noncomputable def ptToR0 : Polynomial k2 →+* R0 :=
  Polynomial.mapRingHom (algebraMap k2 Ks)

lemma ptToR0_eq_pstToR0 (p : Polynomial k2) :
    ptToR0 p = pstToR0 (p.map Polynomial.C) := by
  simp [ptToR0, pstToR0, Polynomial.map_map]

/-- Specialization `𝔽₂[s][t] →+* 𝔽₂[t]` sending `s ↦ q(t)` and `t ↦ t`. -/
noncomputable def evalS (q : Polynomial k2) : Polynomial Ps →+* Polynomial k2 :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C q) Polynomial.X

lemma evalS_C (q : Polynomial k2) (c : Ps) : evalS q (C c) = c.comp q := by
  simp [evalS, Polynomial.comp]

lemma evalS_X (q : Polynomial k2) : evalS q X = X := by
  simp [evalS]

lemma evalS_map_C (q p : Polynomial k2) : evalS q (p.map C) = p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [Polynomial.map_add, map_add, h₁, h₂]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; simp [evalS]

lemma dvd_eval_sub (c : Ps) (q₁ q₂ : Polynomial k2) :
    q₁ - q₂ ∣ c.comp q₁ - c.comp q₂ := by
  induction c using Polynomial.induction_on' with
  | add c₁ c₂ h₁ h₂ =>
    have : (c₁ + c₂).comp q₁ - (c₁ + c₂).comp q₂ =
        (c₁.comp q₁ - c₁.comp q₂) + (c₂.comp q₁ - c₂.comp q₂) := by
      simp only [add_comp]; ring
    rw [this]; exact dvd_add h₁ h₂
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp, C_comp, pow_comp, X_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow q₁ q₂ n) _

lemma dvd_evalS_sub (G : Polynomial Ps) (q₁ q₂ : Polynomial k2) :
    q₁ - q₂ ∣ evalS q₁ G - evalS q₂ G := by
  induction G using Polynomial.induction_on' with
  | add G₁ G₂ h₁ h₂ =>
    have heq : evalS q₁ (G₁ + G₂) - evalS q₂ (G₁ + G₂) =
        (evalS q₁ G₁ - evalS q₂ G₁) + (evalS q₁ G₂ - evalS q₂ G₂) := by
      simp only [map_add]; ring
    rw [heq]; exact dvd_add h₁ h₂
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow, evalS_C, evalS_X]; rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_eval_sub c q₁ q₂) _

/-- Truncated Liouville polynomial `β_M(T) = 1 + ∑_{k=2}^M T^{k!}` over `𝔽₂`. -/
noncomputable def betaTrunc (M : ℕ) : Polynomial k2 :=
  1 + ∑ k ∈ Finset.Icc 2 M, (X : Polynomial k2) ^ k.factorial

lemma betaTrunc_sub_dvd {M N : ℕ} (hMN : M ≤ N) (P : Polynomial k2) :
    P ^ (M + 1).factorial ∣ (betaTrunc N).comp P - (betaTrunc M).comp P := by
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 2 N := Finset.Icc_subset_Icc_right hMN
  have heq : betaTrunc N - betaTrunc M =
      ∑ k ∈ Finset.Icc 2 N \ Finset.Icc 2 M, (X : Polynomial k2) ^ k.factorial := by
    simp only [betaTrunc, add_sub_add_left_eq_sub]
    rw [← Finset.sum_sdiff hsub]; ring
  have hev : (betaTrunc N).comp P - (betaTrunc M).comp P = (betaTrunc N - betaTrunc M).comp P := by
    rw [sub_comp]
  rw [hev, heq, sum_comp]
  apply Finset.dvd_sum
  intro k hk
  rw [X_pow_comp]
  apply pow_dvd_pow
  apply Nat.factorial_le
  simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
  omega

/-- In characteristic 2, `(β_M(P))^{2^r} = 1 + ∑_{k=2}^M P^{2^r · k!}`. -/
lemma betaTrunc_eval_pow_two (M r : ℕ) (P : Polynomial k2) :
    ((betaTrunc M).comp P) ^ (2 ^ r) =
      1 + ∑ k ∈ Finset.Icc 2 M, P ^ (2 ^ r * k.factorial) := by
  induction r with
  | zero => simp [betaTrunc, add_comp, sum_comp]
  | succ r ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hsp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial k2), (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, f k ^ 2 := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha h => rw [Finset.sum_insert ha, add_pow_char, h, Finset.sum_insert ha]
    rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, hsp]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← pow_mul]; ring_nf

/-- Frobenius-Liouville degree gap lemma: for any nonzero `2`-polynomial `∑_{r≤d} c_r(t) Z^{2^r}`
and any nonconstant `P ∈ 𝔽₂[t]`, for large `M`, evaluating at `β_M(P)` is nonzero and has degree
strictly less than `(2 + (M + 1)!) · deg P`. -/
lemma two_poly_betaTrunc_not_dvd {P : Polynomial k2} (hP : 1 ≤ P.natDegree)
    (d : ℕ) (c : Fin (d + 1) → Polynomial k2) (hc : ∃ r, c r ≠ 0) :
    ∃ M : ℕ, ¬ P ^ (2 + (M + 1).factorial) ∣
      ∑ r : Fin (d + 1), c r * ((betaTrunc M).comp P) ^ (2 ^ (r : ℕ)) := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  let S : Finset (Fin (d + 1)) := Finset.univ.filter (fun r => c r ≠ 0)
  have hSne : S.Nonempty := by rcases hc with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let rmax : Fin (d + 1) := S.max' hSne
  have hrmax : c rmax ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  let D : ℕ := S.sup (fun r => (c r).natDegree)
  let M : ℕ := max (max (2 ^ (d + 1) + 3) (D + 3)) 3
  use M
  have hM_ge2 : 2 ≤ M := by omega
  have hM_D : D < M.factorial := lt_of_lt_of_le (by omega : D < M) (Nat.self_le_factorial M)
  have hM_fac_ge : D + 1 ≤ (M - 1).factorial := by
    have h1 : D + 1 ≤ M - 1 := by omega
    exact le_trans h1 (Nat.self_le_factorial (M - 1))
  -- Split sum into the unique top term `(rmax, M)` and strictly lower-degree terms.
  let top : Polynomial k2 := c rmax * P ^ (2 ^ (rmax : ℕ) * M.factorial)
  have htop0 : top ≠ 0 := mul_ne_zero hrmax (pow_ne_zero _ hP0)
  have htop_deg : top.natDegree = (c rmax).natDegree + 2 ^ (rmax : ℕ) * M.factorial * P.natDegree := by
    rw [Polynomial.natDegree_mul hrmax (pow_ne_zero _ hP0), Polynomial.natDegree_pow]
  have hsum_eq : (∑ r : Fin (d + 1), c r * ((betaTrunc M).comp P) ^ (2 ^ (r : ℕ))) =
      top + (∑ r ∈ S, c r +
        (∑ r ∈ S.erase rmax, c r * P ^ (2 ^ (r : ℕ) * M.factorial)) +
        (∑ r ∈ S, ∑ k ∈ Finset.Icc 2 (M - 1), c r * P ^ (2 ^ (r : ℕ) * k.factorial))) := by
    have h1 : (∑ r : Fin (d + 1), c r * ((betaTrunc M).comp P) ^ (2 ^ (r : ℕ))) =
        ∑ r ∈ S, c r * ((betaTrunc M).comp P) ^ (2 ^ (r : ℕ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
      simp [hr]
    rw [h1]
    have hIcc : Finset.Icc 2 M = insert M (Finset.Icc 2 (M - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : M ∉ Finset.Icc 2 (M - 1) := by simp; omega
    have h2 : ∀ r ∈ S, c r * ((betaTrunc M).comp P) ^ (2 ^ (r : ℕ)) =
        c r + c r * P ^ (2 ^ (r : ℕ) * M.factorial) +
          ∑ k ∈ Finset.Icc 2 (M - 1), c r * P ^ (2 ^ (r : ℕ) * k.factorial) := by
      intro r _
      rw [betaTrunc_eval_pow_two, mul_add, mul_one, hIcc, Finset.sum_insert hnotmem,
        mul_add, Finset.mul_sum, add_assoc]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h3 : ∑ r ∈ S, c r * P ^ (2 ^ (r : ℕ) * M.factorial) =
        top + ∑ r ∈ S.erase rmax, c r * P ^ (2 ^ (r : ℕ) * M.factorial) := by
      rw [← Finset.add_sum_erase S _ (S.max'_mem hSne)]
    rw [h3]; ring
  -- Bound degree of remainder strictly below `top.natDegree`.
  let rem := (∑ r ∈ S, c r) +
      (∑ r ∈ S.erase rmax, c r * P ^ (2 ^ (r : ℕ) * M.factorial)) +
      (∑ r ∈ S, ∑ k ∈ Finset.Icc 2 (M - 1), c r * P ^ (2 ^ (r : ℕ) * k.factorial))
  have hdeg_bound : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial k2),
      (∀ x ∈ s, f x = 0 ∨ (f x).natDegree < top.natDegree) →
      (∑ x ∈ s, f x) = 0 ∨ (∑ x ∈ s, f x).natDegree < top.natDegree := by
    intro ι s f hf
    by_cases hs : (∑ x ∈ s, f x) = 0
    · exact Or.inl hs
    · right
      have hpos : 0 < top.natDegree := by
        rw [htop_deg]
        have h1 : 1 ≤ 2 ^ (rmax : ℕ) := Nat.one_le_two_pow
        have h2 : 1 ≤ M.factorial := Nat.factorial_pos M
        have h3 : 1 ≤ 2 ^ (rmax : ℕ) * M.factorial * P.natDegree := Nat.mul_pos (Nat.mul_pos h1 h2) hP
        omega
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le s f) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hpos, fun x hx => ?_⟩
      rcases hf x hx with h0 | hlt
      · simp [h0, hpos]
      · exact hlt
  have hD_le : ∀ r ∈ S, (c r).natDegree ≤ D := fun r hr => Finset.le_sup (f := fun r => (c r).natDegree) hr
  have hA : (∑ r ∈ S, c r) = 0 ∨ (∑ r ∈ S, c r).natDegree < top.natDegree := by
    apply hdeg_bound; intro r hr; right
    have h1 := hD_le r hr
    have h2 : 1 ≤ 2 ^ (rmax : ℕ) := Nat.one_le_two_pow
    have h3 : D < 2 ^ (rmax : ℕ) * M.factorial * P.natDegree := by
      calc D < M.factorial := hM_D
        _ = 1 * M.factorial * 1 := by ring
        _ ≤ 2 ^ (rmax : ℕ) * M.factorial * P.natDegree := by gcongr
    rw [htop_deg]; omega
  have hB : (∑ r ∈ S.erase rmax, c r * P ^ (2 ^ (r : ℕ) * M.factorial)) = 0 ∨
      (∑ r ∈ S.erase rmax, c r * P ^ (2 ^ (r : ℕ) * M.factorial)).natDegree < top.natDegree := by
    apply hdeg_bound; intro r hr; right
    have hrS : r ∈ S := Finset.mem_of_mem_erase hr
    have hrne : r ≠ rmax := Finset.ne_of_mem_erase hr
    have hrlt : (r : ℕ) < (rmax : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne (S.le_max' r hrS) hrne)
    have hcr : c r ≠ 0 := (Finset.mem_filter.mp hrS).2
    rw [Polynomial.natDegree_mul hcr (pow_ne_zero _ hP0), Polynomial.natDegree_pow, htop_deg]
    have hpow : 2 ^ (r : ℕ) + 2 ^ (r : ℕ) ≤ 2 ^ (rmax : ℕ) := by
      have : 2 ^ ((r : ℕ) + 1) ≤ 2 ^ (rmax : ℕ) := Nat.pow_le_pow_right (by omega) hrlt
      linarith [pow_succ 2 (r : ℕ)]
    have h1 : 1 ≤ 2 ^ (r : ℕ) := Nat.one_le_two_pow
    have h2 : (c r).natDegree ≤ D := hD_le r hrS
    have hgap : D < (2 ^ (rmax : ℕ) - 2 ^ (r : ℕ)) * M.factorial * P.natDegree := by
      calc D < M.factorial := hM_D
        _ = 1 * M.factorial * 1 := by ring
        _ ≤ (2 ^ (rmax : ℕ) - 2 ^ (r : ℕ)) * M.factorial * P.natDegree := by
          gcongr; omega
    have hle : 2 ^ (r : ℕ) ≤ 2 ^ (rmax : ℕ) := by omega
    have hsub : (2 ^ (rmax : ℕ) - 2 ^ (r : ℕ)) * M.factorial * P.natDegree =
        2 ^ (rmax : ℕ) * M.factorial * P.natDegree - 2 ^ (r : ℕ) * M.factorial * P.natDegree := by
      rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hC : (∑ r ∈ S, ∑ k ∈ Finset.Icc 2 (M - 1), c r * P ^ (2 ^ (r : ℕ) * k.factorial)) = 0 ∨
      (∑ r ∈ S, ∑ k ∈ Finset.Icc 2 (M - 1), c r * P ^ (2 ^ (r : ℕ) * k.factorial)).natDegree <
        top.natDegree := by
    apply hdeg_bound; intro r hrS
    apply hdeg_bound; intro k hk; right
    have hcr : c r ≠ 0 := (Finset.mem_filter.mp hrS).2
    rw [Polynomial.natDegree_mul hcr (pow_ne_zero _ hP0), Polynomial.natDegree_pow, htop_deg]
    have hk_le : k.factorial ≤ (M - 1).factorial :=
      Nat.factorial_le (Finset.mem_Icc.mp hk).2
    have hr_le : (r : ℕ) ≤ (rmax : ℕ) := Fin.le_def.mp (S.le_max' r hrS)
    have hpr : 2 ^ (r : ℕ) ≤ 2 ^ (rmax : ℕ) := Nat.pow_le_pow_right (by omega) hr_le
    have hM3 : 3 ≤ M := by omega
    have hMfac : M.factorial = M * (M - 1).factorial := by
      obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]
    have h2 : (c r).natDegree ≤ D := hD_le r hrS
    have h3 : 2 ^ (r : ℕ) * k.factorial ≤ 2 ^ (rmax : ℕ) * (M - 1).factorial :=
      Nat.mul_le_mul hpr hk_le
    have h4 : 2 ^ (rmax : ℕ) * (M - 1).factorial + (M - 1).factorial ≤
        2 ^ (rmax : ℕ) * M.factorial := by
      have h1 : 1 ≤ 2 ^ (rmax : ℕ) := Nat.one_le_two_pow
      calc 2 ^ (rmax : ℕ) * (M - 1).factorial + (M - 1).factorial
          = (2 ^ (rmax : ℕ) + 1) * (M - 1).factorial := by ring
        _ ≤ (2 ^ (rmax : ℕ) + 2 ^ (rmax : ℕ)) * (M - 1).factorial := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (rmax : ℕ) * (2 * (M - 1).factorial) := by ring
        _ ≤ 2 ^ (rmax : ℕ) * (M * (M - 1).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 2 ^ (rmax : ℕ) * M.factorial := by rw [← hMfac]
    have h5 : D < (M - 1).factorial * P.natDegree := by
      calc D < D + 1 := Nat.lt_succ_self D
        _ = (D + 1) * 1 := (mul_one _).symm
        _ ≤ (M - 1).factorial * P.natDegree := Nat.mul_le_mul hM_fac_ge hP
    nlinarith
  have hadd_lt : ∀ u v : Polynomial k2,
      (u = 0 ∨ u.natDegree < top.natDegree) → (v = 0 ∨ v.natDegree < top.natDegree) →
      (u + v = 0 ∨ (u + v).natDegree < top.natDegree) := by
    intro u v hu hv
    rcases hu with rfl | hu
    · simpa using hv
    · rcases hv with rfl | hv
      · simpa using Or.inr hu
      · by_cases huv : u + v = 0
        · exact Or.inl huv
        · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_add_le u v) (max_lt hu hv))
  have hrem : rem = 0 ∨ rem.natDegree < top.natDegree := hadd_lt _ _ (hadd_lt _ _ hA hB) hC
  have htot_ne : top + rem ≠ 0 ∧ (top + rem).natDegree = top.natDegree := by
    rcases hrem with h0 | hlt
    · simp [h0, htop0]
    · refine ⟨fun h => ?_, ?_⟩
      · have heq : top = -rem := eq_neg_of_add_eq_zero_left h
        have : top.natDegree = rem.natDegree := by rw [heq, Polynomial.natDegree_neg]
        omega
      · rw [add_comm, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt]
  rw [hsum_eq]
  intro hdvd
  have hle_deg := Polynomial.natDegree_le_of_dvd hdvd htot_ne.1
  rw [htot_ne.2, htop_deg, Polynomial.natDegree_pow] at hle_deg
  have hrmax_lt : (rmax : ℕ) < d + 1 := rmax.2
  have hpow_le : 2 ^ (rmax : ℕ) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (le_of_lt hrmax_lt)
  have hsucc_fac : (M + 1).factorial = (M + 1) * M.factorial := Nat.factorial_succ M
  have h2d_add : 2 ^ (d + 1) + 2 ≤ M + 1 := by omega
  have hcr_le : (c rmax).natDegree < M.factorial * P.natDegree := by
    calc (c rmax).natDegree ≤ D := hD_le rmax (S.max'_mem hSne)
      _ < M.factorial := hM_D
      _ = M.factorial * 1 := (mul_one _).symm
      _ ≤ M.factorial * P.natDegree := Nat.mul_le_mul_left _ hP
  have hstrict : (c rmax).natDegree + 2 ^ (rmax : ℕ) * M.factorial * P.natDegree <
      (2 + (M + 1).factorial) * P.natDegree := by
    rw [hsucc_fac]
    have : (2 ^ (rmax : ℕ) + 1) * M.factorial ≤ (M + 1) * M.factorial :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  omega

/-- Every nonzero polynomial `H ∈ 𝔽₂[t][Z]` divides a nonzero `2`-polynomial
`∑_{r ≤ d} c_r(t) Z^{2^r}` in `𝔽₂[t][Z]`. -/
lemma exists_two_poly_dvd (H : Polynomial (Polynomial k2)) (hH : H ≠ 0) :
    ∃ (d : ℕ) (c : Fin (d + 1) → Polynomial k2), (∃ r, c r ≠ 0) ∧
      H ∣ ∑ r : Fin (d + 1), C (c r) * X ^ (2 ^ (r : ℕ)) := by
  let d := H.natDegree
  -- Map `H` into `Ks[Z]` where `Ks = RatFunc k2` is a field.
  let HK : Polynomial Ks := H.map (algebraMap (Polynomial k2) Ks)
  have hinj := IsFractionRing.injective (Polynomial k2) Ks
  have hHK0 : HK ≠ 0 := fun h => hH (Polynomial.map_injective _ hinj (by simpa [HK] using h))
  have hdeg : HK.natDegree = d := Polynomial.natDegree_map_eq_of_injective hinj H
  -- Remains of `X^{2^r} %ₘ (HK * C HK.leadingCoeff⁻¹)` live in `{p | p.natDegree < d}` (or `d = 0`).
  let u : Polynomial Ks := HK * C HK.leadingCoeff⁻¹
  have hu_monic : u.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hHK0)]
  have hu_deg : u.natDegree = d := by
    rw [Polynomial.natDegree_mul hHK0 (C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hHK0))),
      Polynomial.natDegree_C, add_zero, hdeg]
  -- Consider the `Ks`-linear map `(Fin (d + 1) → Ks) → (Fin d → Ks)` sending `α` to coefficients
  -- `< d` of `∑ α_r (X^{2^r} %ₘ u)`.
  let L : (Fin (d + 1) → Ks) →ₗ[Ks] (Fin d → Ks) :=
    { toFun := fun α j => (∑ r : Fin (d + 1), C (α r) * (X ^ (2 ^ (r : ℕ)) %ₘ u)).coeff j
      map_add' := fun α β => by
        ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a α => by
        ext j; simp [mul_assoc, ← Finset.mul_sum, Polynomial.coeff_C_mul] }
  have hnotinj : ¬ Function.Injective L := by
    intro hL
    have hle := LinearMap.finrank_le_finrank_of_injective hL
    simp at hle
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨α, hLα, hα0⟩
  have hrem0 : (∑ r : Fin (d + 1), C (α r) * (X ^ (2 ^ (r : ℕ)) %ₘ u)) = 0 := by
    by_contra hne
    have hlt : (∑ r : Fin (d + 1), C (α r) * (X ^ (2 ^ (r : ℕ)) %ₘ u)).degree < (d : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
      intro r _
      by_cases hαr : α r = 0
      · simp [hαr, WithBot.bot_lt_coe]
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        rw [Polynomial.degree_C hαr, zero_add]
        calc (X ^ (2 ^ (r : ℕ)) %ₘ u).degree < u.degree := Polynomial.degree_modByMonic_lt _ hu_monic
          _ = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hu_monic.ne_zero, hu_deg]
    have hnd : (∑ r : Fin (d + 1), C (α r) * (X ^ (2 ^ (r : ℕ)) %ₘ u)).natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt
    have hc0 := congrFun hLα ⟨_, hnd⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hc0
  have hdvdK : HK ∣ ∑ r : Fin (d + 1), C (α r) * X ^ (2 ^ (r : ℕ)) := by
    have hdu : u ∣ ∑ r : Fin (d + 1), C (α r) * X ^ (2 ^ (r : ℕ)) := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hu_monic]
      have : (∑ r : Fin (d + 1), C (α r) * X ^ (2 ^ (r : ℕ))) %ₘ u =
          ∑ r : Fin (d + 1), C (α r) * (X ^ (2 ^ (r : ℕ)) %ₘ u) := by
        have hsm : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → Polynomial Ks), (∑ r ∈ s, f r) %ₘ u = ∑ r ∈ s, (f r %ₘ u) := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_modByMonic, ih, Finset.sum_insert ha]
        rw [hsm]; refine Finset.sum_congr rfl fun r _ => ?_
        simpa [Algebra.smul_def] using Polynomial.smul_modByMonic (α r) (X ^ (2 ^ (r : ℕ)))
      rw [this, hrem0]
    exact dvd_trans ⟨C HK.leadingCoeff⁻¹, rfl⟩ hdu
  rcases hdvdK with ⟨QK, hQK⟩
  -- Clear denominators of `α` and `QK` in `Polynomial k2` (a UFD, using Gauss's lemma).
  have hden_α : ∃ D₁ : Polynomial k2, D₁ ≠ 0 ∧
      ∀ r : Fin (d + 1), ∃ cr : Polynomial k2, algebraMap (Polynomial k2) Ks cr = algebraMap _ Ks D₁ * α r := by
    choose pair hspec using fun r => IsLocalization.surj (nonZeroDivisors (Polynomial k2)) (α r)
    let num : Fin (d + 1) → Polynomial k2 := fun r => (pair r).1
    let den : Fin (d + 1) → nonZeroDivisors (Polynomial k2) := fun r => (pair r).2
    refine ⟨∏ r : Fin (d + 1), (den r : Polynomial k2),
      Finset.prod_ne_zero_iff.mpr fun r _ => nonZeroDivisors.ne_zero (den r).2, fun r => ?_⟩
    refine ⟨num r * ∏ s ∈ Finset.univ.erase r, (den s : Polynomial k2), ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun s => (den s : Polynomial k2)) (Finset.mem_univ r)]
    simp only [map_mul]
    have hsr : algebraMap (Polynomial k2) Ks (num r) = α r * algebraMap (Polynomial k2) Ks (den r : Polynomial k2) := (hspec r).symm
    rw [hsr]; ring
  rcases hden_α with ⟨D₁, hD₁, hcr⟩
  choose c₀ hc₀ using hcr
  have hden_Q : ∃ (D₂ : Polynomial k2), D₂ ≠ 0 ∧ ∃ Q₀ : Polynomial (Polynomial k2),
      Q₀.map (algebraMap (Polynomial k2) Ks) = C (algebraMap _ Ks D₂) * QK := by
    refine ⟨∏ i ∈ QK.support, (IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff i)).2.1,
      Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (IsLocalization.sec _ _).2.2, ?_⟩
    let D₂ := ∏ i ∈ QK.support, (IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff i)).2.1
    refine ⟨∑ i ∈ QK.support, Polynomial.monomial i
      ((IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff i)).1 *
        ∏ j ∈ QK.support.erase i, (IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff j)).2.1), ?_⟩
    ext i
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.coeff_C_mul]
    split_ifs with hi
    · have hsec := IsLocalization.sec_spec (nonZeroDivisors (Polynomial k2)) (QK.coeff i)
      have hD : D₂ = (IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff i)).2.1 *
          ∏ j ∈ QK.support.erase i, (IsLocalization.sec (nonZeroDivisors (Polynomial k2)) (QK.coeff j)).2.1 :=
        (Finset.mul_prod_erase _ _ hi).symm
      rw [map_mul, ← hsec]; change _ = algebraMap _ Ks D₂ * _; rw [hD, map_mul]; ring
    · simp [Polynomial.notMem_support_iff.mp hi]
  rcases hden_Q with ⟨D₂, hD₂, Q₀, hQ₀⟩
  -- Multiply by `D₁ * D₂` so `C (D₂ * c₀ r)` works in `(Polynomial k2)[Z]`: `H * (C D₁ * Q₀) = ∑ C (D₂ * c₀ r) X^{2^r}`.
  refine ⟨d, fun r => D₂ * c₀ r, ?_, C D₁ * Q₀, ?_⟩
  · have : ∃ r, α r ≠ 0 := Function.ne_iff.mp hα0
    rcases this with ⟨r, hr⟩
    refine ⟨r, mul_ne_zero hD₂ fun h0 => ?_⟩
    have : algebraMap (Polynomial k2) Ks D₁ * α r = 0 := by rw [← hc₀ r, h0, map_zero]
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hD₁ (hinj (by simpa using h1))
    · exact hr h2
  · apply Polynomial.map_injective _ hinj
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, hc₀, hQ₀]
    calc (∑ r : Fin (d + 1), C (algebraMap _ Ks D₂) * (C (algebraMap _ Ks D₁) * C (α r)) * X ^ (2 ^ (r : ℕ)))
        = C (algebraMap _ Ks D₁) * C (algebraMap _ Ks D₂) * (∑ r : Fin (d + 1), C (α r) * X ^ (2 ^ (r : ℕ))) := by
          rw [Finset.mul_sum]; congr 1; ext r; ring
      _ = HK * (C (algebraMap _ Ks D₁) * (C (algebraMap _ Ks D₂) * QK)) := by rw [hQK]; ring

/-- Key transcendence consequence: for any nonzero `G ∈ 𝔽₂[s][t]`, any nonconstant `P ∈ 𝔽₂[t]`,
and any `a ∈ 𝔽₂[t]`, for some `M : ℕ`, `P ^ (2 + (M + 1)!)` does not divide
`evalS (a + P ^ 2 * (betaTrunc M).comp P) G`. -/
lemma exists_not_dvd_evalS {P : Polynomial k2} (hP : 1 ≤ P.natDegree) (a : Polynomial k2)
    {G : Polynomial Ps} (hG : G ≠ 0) :
    ∃ M : ℕ, ¬ P ^ (2 + (M + 1).factorial) ∣ evalS (a + P ^ 2 * (betaTrunc M).comp P) G := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  -- Map `G(s, t)` to `H(t, Z) = G(a(t) + P(t)^2 Z, t) ∈ 𝔽₂[t][Z]`.
  let sSub : Ps →+* Polynomial (Polynomial k2) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) (C a + C (P ^ 2) * X)
  let phi : Polynomial Ps →+* Polynomial (Polynomial k2) :=
    Polynomial.eval₂RingHom sSub (C X)
  -- Show `phi G ≠ 0`: specialize back via an algebraic independence argument (invert `P^2` in `Ks[Z]`).
  have hphiG : phi G ≠ 0 := by
    intro h0
    -- Map `phi G` to `Ks[Z]` and evaluate `Z ↦ P⁻² * (X - C a)` to recover `G` with `s, t` swapped!
    let evZ : Polynomial (Polynomial k2) →+* Polynomial Ks :=
      Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap (Polynomial k2) Ks))
        (C (algebraMap (Polynomial k2) Ks (P ^ 2))⁻¹ * (X - C (algebraMap (Polynomial k2) Ks a)))
    have hP2K : algebraMap (Polynomial k2) Ks (P ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero 2 hP0)
    have hev_sSub : ∀ c : Ps, evZ (sSub c) = c.map (algebraMap k2 Ks) := by
      intro c
      induction c using Polynomial.induction_on' with
      | add c₁ c₂ h₁ h₂ => simp [map_add, Polynomial.map_add, h₁, h₂]
      | monomial n b =>
        have hZ : evZ (C a + C (P ^ 2) * X) = X := by
          simp only [evZ, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.coe_comp, Function.comp_apply]
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hP2K, C_1, one_mul, add_sub_cancel]
        have hC : evZ (C (C b)) = C (algebraMap k2 Ks b) := by
          simp only [evZ, coe_eval₂RingHom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
          rfl
        rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X]
        have hs1 : sSub (C b * X ^ n) = C (C b) * (C a + C (P ^ 2) * X) ^ n := by
          simp [sSub]
        rw [hs1, map_mul, map_pow, hC, hZ]
    -- Apply `evZ (phi G) = 0` and examine coefficient of `X^m` (`s^m`), which equals `∑_n G_{n,m} t^n`!
    have hev0 : evZ (phi G) = 0 := by rw [h0, map_zero]
    apply hG; ext n m
    have hcoeff : ∀ Q : Polynomial Ps,
        (evZ (phi Q)).coeff m = algebraMap (Polynomial k2) Ks
          (∑ k ∈ Q.support, Polynomial.monomial k ((Q.coeff k).coeff m)) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ h₁ h₂ =>
        rw [map_add, map_add, Polynomial.coeff_add, h₁, h₂, ← map_add]
        congr 1; ext k
        simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Finset.sum_ite_eq']
        have hite : ∀ R : Polynomial Ps,
            (if k ∈ R.support then ((R.coeff k).coeff m) else 0) = (R.coeff k).coeff m := fun R => by
          split_ifs with hk
          · rfl
          · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.coeff_zero]
        rw [← Polynomial.coeff_add (Q₁.coeff k), ← Polynomial.coeff_add Q₁ Q₂, hite (Q₁ + Q₂), hite Q₁, hite Q₂, Polynomial.coeff_add, Polynomial.coeff_add]
      | monomial k c =>
        have hpm : phi (Polynomial.monomial k c) = sSub c * (C X) ^ k := by
          rw [← C_mul_X_pow_eq_monomial]; simp [phi]
        rw [hpm, map_mul, map_pow, hev_sSub]
        have hCX : evZ (C X) = C (algebraMap (Polynomial k2) Ks X) := by simp [evZ, coe_eval₂RingHom]
        rw [hCX, ← C_pow, ← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_map]
        have hsum : (∑ j ∈ (Polynomial.monomial k c).support,
            Polynomial.monomial j (((Polynomial.monomial k c).coeff j).coeff m)) =
            Polynomial.monomial k (c.coeff m) := by
          ext j
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
          by_cases hjk : j = k
          · subst hjk
            by_cases hc0 : c = 0
            · simp [hc0]
            · rw [if_pos (Polynomial.mem_support_iff.mpr (by simpa using hc0)),
                if_pos rfl, if_pos rfl]
          · have hnot : j ∉ (Polynomial.monomial k c).support := by
              rw [Polynomial.notMem_support_iff, Polynomial.coeff_monomial, if_neg (Ne.symm hjk)]
            rw [if_neg hnot, if_neg (Ne.symm hjk)]
        rw [hsum, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
    have hzero := hcoeff G
    rw [hev0, Polynomial.coeff_zero] at hzero
    have hp0 : (∑ k ∈ G.support, Polynomial.monomial k ((G.coeff k).coeff m)) = 0 :=
      IsFractionRing.injective (Polynomial k2) Ks (by simpa using hzero.symm)
    have := congrArg (fun p : Polynomial k2 => p.coeff n) hp0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Polynomial.coeff_zero, Polynomial.mem_support_iff, ite_eq_right_iff] at this
    by_cases hGn : G.coeff n = 0
    · simp [hGn]
    · simpa using this hGn
  rcases exists_two_poly_dvd (phi G) hphiG with ⟨d, c, hc, hdiv⟩
  rcases two_poly_betaTrunc_not_dvd hP d c hc with ⟨M, hM⟩
  refine ⟨M, fun hdvd => hM ?_⟩
  have hev_phi : ∀ Q : Polynomial Ps, (phi Q).eval ((betaTrunc M).comp P) =
      evalS (a + P ^ 2 * (betaTrunc M).comp P) Q := fun Q => by
    have hs : ∀ u : Ps, (sSub u).eval ((betaTrunc M).comp P) =
        u.comp (a + P ^ 2 * (betaTrunc M).comp P) := by
      intro u
      induction u using Polynomial.induction_on' with
      | add u₁ u₂ h₁ h₂ => simp [map_add, eval_add, h₁, h₂]
      | monomial n b => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [sSub, mul_comp, pow_comp, X_comp, C_comp]
    induction Q using Polynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ => rw [map_add, eval_add, map_add, h₁, h₂]
    | monomial n u => rw [← C_mul_X_pow_eq_monomial]; simp [phi, hs u, evalS_C, evalS_X]
  rw [← hev_phi G] at hdvd
  rcases hdiv with ⟨R, hR⟩
  have := congrArg (Polynomial.eval ((betaTrunc M).comp P)) hR
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at this
  rw [this]
  exact dvd_mul_of_dvd_left hdvd _



/-! ### Section 1b: Sequences `Q i`, `P i`, `a i` and discrete valuations `vi i` -/

abbrev MonicIrr : Type := {q : Ps // q.Monic ∧ Irreducible q}

lemma k2_eq_one_of_ne_zero {u : k2} (hu : u ≠ 0) : u = 1 := by
  fin_cases u
  · exact False.elim (hu rfl)
  · rfl

lemma monic_of_irreducible_k2 {q : Ps} (hq : Irreducible q) : q.Monic :=
  k2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero)

lemma exists_monic_irr_of_deg (m : ℕ) (hm : 0 < m) :
    ∃ P : Polynomial k2, P.Monic ∧ Irreducible P ∧ P.natDegree = m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Field.exists_primitive_element k2 (GaloisField 2 m) with ⟨α, hα⟩
  refine ⟨minpoly k2 α, minpoly.monic (Algebra.IsIntegral.isIntegral α),
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α), ?_⟩
  have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := k2) α)
  have h2 : Module.finrank k2 (GaloisField 2 m) = m := GaloisField.finrank 2 (Nat.ne_of_gt hm)
  rw [hα, IntermediateField.topEquiv.toLinearEquiv.finrank_eq, h2] at h1
  exact h1.symm

lemma infinite_monicIrr : Infinite MonicIrr := by
  choose f hf using fun n : ℕ => exists_monic_irr_of_deg (n + 1) (Nat.succ_pos n)
  refine Infinite.of_injective (fun n : ℕ => (⟨f n, (hf n).1, (hf n).2.1⟩ : MonicIrr)) ?_
  intro a b hab
  have := congrArg (fun x : MonicIrr => x.1.natDegree) hab
  dsimp at this
  rw [(hf a).2.2, (hf b).2.2] at this
  omega

noncomputable def enumQ : ℕ ≃ MonicIrr := by
  have : Infinite MonicIrr := infinite_monicIrr
  have : Countable Ps := Function.Injective.countable
    (f := fun p : Ps => if p = 0 then (none : Option (List k2))
      else some (List.ofFn fun j : Fin (p.natDegree + 1) => p.coeff j))
    (fun p q hpq => by
      by_cases hp : p = 0 <;> by_cases hq : q = 0
      · rw [hp, hq]
      · simp [hp, hq] at hpq
      · simp [hp, hq] at hpq
      · simp only [hp, hq, ↓reduceIte, Option.some.injEq] at hpq
        have hlen : p.natDegree = q.natDegree := by
          have := congrArg List.length hpq; simp at this; omega
        ext n
        by_cases hn : n < p.natDegree + 1
        · cases n with
          | zero =>
            have h1 := congrArg (fun l : List k2 => l[0]?) hpq
            simpa using h1
          | succ k =>
            have hk : k < p.natDegree := Nat.lt_of_succ_lt_succ hn
            have hkq : k < q.natDegree := hlen ▸ hk
            have h1 := congrArg (fun l : List k2 => l[k + 1]?) hpq
            simpa [hk, hkq] using h1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
  have : Countable MonicIrr := Subtype.countable
  exact Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := MonicIrr))

noncomputable def Qseq (i : ℕ) : Ps := (enumQ i).1

lemma Qseq_monic (i : ℕ) : (Qseq i).Monic := (enumQ i).2.1
lemma Qseq_irr (i : ℕ) : Irreducible (Qseq i) := (enumQ i).2.2
lemma Qseq_deg_pos (i : ℕ) : 0 < (Qseq i).natDegree := (Qseq_irr i).natDegree_pos
lemma Qseq_inj : Function.Injective Qseq := fun _ _ h => enumQ.injective (Subtype.ext h)

/-- Quadratic Taylor congruence: `(q.comp (a + h)) - (q.comp a + q.derivative.comp a * h)` is
divisible by `h ^ 2`. -/
lemma sq_dvd_eval_add_sub (q : Ps) (a h : Polynomial k2) :
    h ^ 2 ∣ q.comp (a + h) - (q.comp a + q.derivative.comp a * h) := by
  let tq : Polynomial (Polynomial k2) := Polynomial.taylor a (q.map C)
  have hev : tq.eval h = q.comp (a + h) := by
    have h1 := Polynomial.taylor_eval a (q.map C) h
    rw [add_comm h a] at h1
    have h2 : ∀ (p r : Polynomial k2), (p.map C).eval r = p.comp r := fun p r => by
      induction p using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [Polynomial.map_add, eval_add, add_comp, ih₁, ih₂]
      | monomial n b => rw [← C_mul_X_pow_eq_monomial]; simp [mul_comp, pow_comp, X_comp, C_comp]
    exact h1.trans (h2 q (a + h))
  have hmap_ev : ∀ (p r : Polynomial k2), (p.map C).eval r = p.comp r := fun p r => by
    induction p using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [Polynomial.map_add, eval_add, add_comp, ih₁, ih₂]
    | monomial n b => rw [← C_mul_X_pow_eq_monomial]; simp [mul_comp, pow_comp, X_comp, C_comp]
  have hc0 : tq.coeff 0 = q.comp a := (Polynomial.taylor_coeff_zero _ _).trans (hmap_ev q a)
  have hc1 : tq.coeff 1 = q.derivative.comp a := by
    rw [Polynomial.taylor_coeff_one]
    have hdm : ∀ r : Ps, Polynomial.derivative (r.map (C : k2 →+* Polynomial k2)) = r.derivative.map C :=
      fun r => by
        induction r using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, derivative_add, derivative_add, Polynomial.map_add, ih₁, ih₂]
        | monomial n b => rw [← C_mul_X_pow_eq_monomial]; cases n <;> simp
    rw [hdm q]; exact hmap_ev q.derivative a
  have hsplit : ∀ p : Polynomial (Polynomial k2),
      h ^ 2 ∣ p.eval h - (p.coeff 0 + p.coeff 1 * h) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have : (p₁ + p₂).eval h - ((p₁ + p₂).coeff 0 + (p₁ + p₂).coeff 1 * h) =
          (p₁.eval h - (p₁.coeff 0 + p₁.coeff 1 * h)) +
          (p₂.eval h - (p₂.coeff 0 + p₂.coeff 1 * h)) := by
        simp only [eval_add, coeff_add]; ring
      rw [this]; exact dvd_add ih₁ ih₂
    | monomial n c =>
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ m =>
          simp only [eval_monomial, coeff_monomial,
            show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte,
            zero_mul, add_zero, sub_zero, pow_add]
          exact ⟨c * h ^ m, by ring⟩
  simpa [hev, hc0, hc1] using hsplit tq

/-- Given monic irreducible `Q` of degree `d` and `P` of degree `l * d` (`l ≥ 1`), there exists
`a ∈ 𝔽₂[t]` with `P ^ 3 ∣ Q.comp a` and `¬ P ∣ Q.derivative.comp a`. -/
lemma exists_lift_cube (Q P : Polynomial k2) (_ : Q.Monic) (hQi : Irreducible Q)
    (_ : P.Monic) (hPi : Irreducible P) (l : ℕ) (_ : 1 ≤ l)
    (hdeg : P.natDegree = l * Q.natDegree) :
    ∃ a : Polynomial k2, P ^ 3 ∣ Q.comp a ∧ ¬ P ∣ Q.derivative.comp a := by
  have : Fact (Irreducible Q) := ⟨hQi⟩
  have : Fact (Irreducible P) := ⟨hPi⟩
  have : Module.Finite k2 (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQi.ne_zero).finite
  have : Module.Finite k2 (AdjoinRoot P) := (AdjoinRoot.powerBasis hPi.ne_zero).finite
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite k2
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k2
  have : Fintype (AdjoinRoot Q) := Fintype.ofFinite _
  have : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hfrQ : Module.finrank k2 (AdjoinRoot Q) = Q.natDegree :=
    (AdjoinRoot.powerBasis hQi.ne_zero).finrank
  have hfrP : Module.finrank k2 (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hPi.ne_zero).finrank
  have hdvd_fr : Module.finrank k2 (AdjoinRoot Q) ∣ Module.finrank k2 (AdjoinRoot P) := by
    rw [hfrQ, hfrP, hdeg]; exact dvd_mul_left _ _
  rcases FiniteField.nonempty_algHom_of_finrank_dvd (F := k2)
      (K := AdjoinRoot Q) (L := AdjoinRoot P) hdvd_fr with ⟨φ⟩
  rcases Ideal.Quotient.mk_surjective (φ (AdjoinRoot.root Q)) with ⟨a₀, ha₀⟩
  have hmk_eq : AdjoinRoot.mk P a₀ = φ (AdjoinRoot.root Q) := ha₀
  have hQa₀ : P ∣ Q.comp a₀ := by
    rw [← AdjoinRoot.mk_eq_zero]
    have hev : Polynomial.aeval (AdjoinRoot.mk P a₀) Q = 0 := by
      have h1 := Polynomial.aeval_algHom_apply φ (AdjoinRoot.root Q) Q
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at h1
      rw [hmk_eq, ← h1]
    have hmk : ∀ q : Ps, AdjoinRoot.mk P (q.comp a₀) = Polynomial.aeval (AdjoinRoot.mk P a₀) q := fun q => by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [add_comp, map_add, map_add, ih₁, ih₂]
      | monomial n b =>
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
          map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        rfl
    rw [hmk Q, hev]
  have hQ' : ¬ P ∣ Q.derivative.comp a₀ := by
    have hsep : IsCoprime Q Q.derivative := by
      rw [(irreducible_iff_prime.mp hQi).coprime_iff_not_dvd]
      intro hdvd
      have hQ'0 : Q.derivative = 0 := by
        by_contra hne
        exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hne)
          (Polynomial.natDegree_derivative_lt hQi.natDegree_pos.ne')
      let R : Polynomial k2 := ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial k (Q.coeff (2 * k))
      have hR2 : R ^ 2 = Q := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hsq : ∀ s : Finset ℕ, (∑ k ∈ s, Polynomial.monomial k (Q.coeff (2 * k))) ^ 2 =
            ∑ k ∈ s, (Polynomial.monomial k (Q.coeff (2 * k))) ^ 2 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => rw [Finset.sum_insert hj, add_pow_char, ih, Finset.sum_insert hj]
        rw [hsq]; ext m
        simp only [Polynomial.finsetSum_coeff, ← C_mul_X_pow_eq_monomial, mul_pow, ← pow_mul]
        have hc2 : ∀ x : k2, x ^ 2 = x := fun x => by fin_cases x <;> rfl
        simp only [← C_pow, hc2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hme : Even m
        · rcases hme with ⟨k, rfl⟩
          have h2 : k + k = 2 * k := by omega
          rw [h2]
          by_cases hk : k < Q.natDegree + 1
          · rw [Finset.sum_eq_single k (fun j _ hjk => if_neg (by omega))
              (fun h => False.elim (h (Finset.mem_range.mpr hk))), if_pos (by omega)]
          · rw [Finset.sum_eq_zero (fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h => hme ⟨j, by omega⟩))]
          obtain ⟨k, rfl⟩ : Odd m := Nat.not_even_iff_odd.mp hme
          have hd := congrArg (fun p : Polynomial k2 => p.coeff (2 * k)) hQ'0
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hd
          have hcast : ((2 * k : ℕ) : k2) + 1 = 1 := by
            rw [Nat.cast_mul, show ((2 : ℕ) : k2) = 0 from rfl, zero_mul, zero_add]
          rw [hcast, mul_one] at hd; exact hd.symm
      have hRR : Irreducible (R * R) := by rwa [← sq, hR2]
      rcases hRR.isUnit_or_isUnit rfl with hu | hu <;>
        exact hRR.not_isUnit (hu.mul hu)
    rcases hsep with ⟨u, v, huv⟩
    intro hdvd
    have h1 := congrArg (fun p : Polynomial k2 => p.comp a₀) huv
    simp only [add_comp, mul_comp, one_comp] at h1
    have : P ∣ (1 : Polynomial k2) := by
      rw [← h1]
      exact dvd_add (dvd_mul_of_dvd_right hQa₀ _) (dvd_mul_of_dvd_right hdvd _)
    exact hPi.not_isUnit (isUnit_of_dvd_one this)
  -- Newton step 1: `P ∣ Q(a₀) → P^2 ∣ Q(a₁)` with `a₁ = a₀ + c₁ * P`.
  have hcop : IsCoprime P (Q.derivative.comp a₀) :=
    (irreducible_iff_prime.mp hPi).coprime_iff_not_dvd.mpr hQ'
  rcases hcop with ⟨u, v, huv⟩
  rcases hQa₀ with ⟨r₁, hr₁⟩
  let a₁ : Polynomial k2 := a₀ + (-v * r₁) * P
  have hQa₁ : P ^ 2 ∣ Q.comp a₁ := by
    have ht := sq_dvd_eval_add_sub Q a₀ ((-v * r₁) * P)
    have hP2 : P ^ 2 ∣ ((-v * r₁) * P) ^ 2 := ⟨(-v * r₁) ^ 2, by ring⟩
    have hlin : P ^ 2 ∣ Q.comp a₀ + Q.derivative.comp a₀ * ((-v * r₁) * P) := by
      refine ⟨u * r₁, ?_⟩
      have : 1 - v * Q.derivative.comp a₀ = u * P := by linear_combination -huv
      rw [hr₁]
      calc P * r₁ + Q.derivative.comp a₀ * (-v * r₁ * P)
          = P * r₁ * (1 - v * Q.derivative.comp a₀) := by ring
        _ = P * r₁ * (u * P) := by rw [this]
        _ = P ^ 2 * (u * r₁) := by ring
    have := dvd_add (dvd_trans hP2 ht) hlin
    simpa [a₁] using this
  have hQ'₁ : ¬ P ∣ Q.derivative.comp a₁ := by
    intro hd
    have hsub : P ∣ Q.derivative.comp a₁ - Q.derivative.comp a₀ :=
      dvd_trans ⟨-v * r₁, by simp [a₁]; ring⟩ (dvd_eval_sub Q.derivative a₁ a₀)
    exact hQ' (by simpa using dvd_sub hd hsub)
  -- Newton step 2: `P^2 ∣ Q(a₁) → P^3 ∣ Q(a₂)` with `a₂ = a₁ + c₂ * P^2`.
  have hcop₁ : IsCoprime P (Q.derivative.comp a₁) :=
    (irreducible_iff_prime.mp hPi).coprime_iff_not_dvd.mpr hQ'₁
  rcases hcop₁ with ⟨u₂, v₂, huv₂⟩
  rcases hQa₁ with ⟨r₂, hr₂⟩
  let a₂ : Polynomial k2 := a₁ + (-v₂ * r₂) * P ^ 2
  refine ⟨a₂, ?_, ?_⟩
  · have ht := sq_dvd_eval_add_sub Q a₁ ((-v₂ * r₂) * P ^ 2)
    have hP3 : P ^ 3 ∣ ((-v₂ * r₂) * P ^ 2) ^ 2 := ⟨(-v₂ * r₂) ^ 2 * P, by ring⟩
    have hlin : P ^ 3 ∣ Q.comp a₁ + Q.derivative.comp a₁ * ((-v₂ * r₂) * P ^ 2) := by
      refine ⟨u₂ * r₂, ?_⟩
      have : 1 - v₂ * Q.derivative.comp a₁ = u₂ * P := by linear_combination -huv₂
      rw [hr₂]
      calc P ^ 2 * r₂ + Q.derivative.comp a₁ * (-v₂ * r₂ * P ^ 2)
          = P ^ 2 * r₂ * (1 - v₂ * Q.derivative.comp a₁) := by ring
        _ = P ^ 2 * r₂ * (u₂ * P) := by rw [this]
        _ = P ^ 3 * (u₂ * r₂) := by ring
    have := dvd_add (dvd_trans hP3 ht) hlin
    simpa [a₂] using this
  · intro hd
    have hsub : P ∣ Q.derivative.comp a₂ - Q.derivative.comp a₁ :=
      dvd_trans ⟨-v₂ * r₂ * P, by simp [a₂]; ring⟩ (dvd_eval_sub Q.derivative a₂ a₁)
    exact hQ'₁ (by simpa using dvd_sub hd hsub)

/-- Auxiliary step choosing `(l_i, P_i, a_i)` with strictly increasing `(P_i).natDegree`. -/
structure ValData (i : ℕ) where
  l : ℕ
  P : Polynomial k2
  a : Polynomial k2
  hl : i + 2 ≤ l
  hPm : P.Monic
  hPi : Irreducible P
  hdeg : P.natDegree = l * (Qseq i).natDegree
  hQa : P ^ 3 ∣ (Qseq i).comp a
  hQ'a : ¬ P ∣ (Qseq i).derivative.comp a

noncomputable def mkValData (i : ℕ) (bound : ℕ) : {d : ValData i // bound < d.l} := by
  let l : ℕ := max (i + 2) (bound + 1)
  have hl1 : i + 2 ≤ l := le_max_left _ _
  have hl2 : bound < l := Nat.lt_of_succ_le (le_max_right _ _)
  have hm : 0 < l * (Qseq i).natDegree := Nat.mul_pos (by omega) (Qseq_deg_pos i)
  let hP := exists_monic_irr_of_deg (l * (Qseq i).natDegree) hm
  let P := Classical.choose hP
  have hPspec := Classical.choose_spec hP
  let ha := exists_lift_cube (Qseq i) P (Qseq_monic i) (Qseq_irr i)
    hPspec.1 hPspec.2.1 l (by omega) hPspec.2.2
  let a := Classical.choose ha
  have haspec := Classical.choose_spec ha
  exact ⟨⟨l, P, a, hl1, hPspec.1, hPspec.2.1, hPspec.2.2, haspec.1, haspec.2⟩, hl2⟩

noncomputable def valSeq : (i : ℕ) → ValData i
  | 0 => (mkValData 0 0).1
  | i + 1 => (mkValData (i + 1) (valSeq i).P.natDegree).1

noncomputable def lseq (i : ℕ) : ℕ := (valSeq i).l
noncomputable def Pseq (i : ℕ) : Polynomial k2 := (valSeq i).P
noncomputable def aseq (i : ℕ) : Polynomial k2 := (valSeq i).a

lemma lseq_ge (i : ℕ) : i + 2 ≤ lseq i := (valSeq i).hl
lemma Pseq_monic (i : ℕ) : (Pseq i).Monic := (valSeq i).hPm
lemma Pseq_irr (i : ℕ) : Irreducible (Pseq i) := (valSeq i).hPi
lemma Pseq_deg (i : ℕ) : (Pseq i).natDegree = lseq i * (Qseq i).natDegree := (valSeq i).hdeg
lemma Pseq_deg_pos (i : ℕ) : 1 ≤ (Pseq i).natDegree := (Pseq_irr i).natDegree_pos
lemma Pseq_Qa (i : ℕ) : Pseq i ^ 3 ∣ (Qseq i).comp (aseq i) := (valSeq i).hQa
lemma Pseq_Q'a (i : ℕ) : ¬ Pseq i ∣ (Qseq i).derivative.comp (aseq i) := (valSeq i).hQ'a

lemma Pseq_deg_strictMono : StrictMono (fun i => (Pseq i).natDegree) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hlt : (Pseq i).natDegree < lseq (i + 1) := (mkValData (i + 1) (valSeq i).P.natDegree).2
  have hd : 1 ≤ (Qseq (i + 1)).natDegree := Qseq_deg_pos (i + 1)
  rw [Pseq_deg (i + 1)]
  exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hd)

lemma Pseq_ne_of_ne {i j : ℕ} (hij : i ≠ j) : Pseq i ≠ Pseq j := fun h =>
  hij (Pseq_deg_strictMono.injective (congrArg Polynomial.natDegree h))

lemma Pseq_coprime_of_ne {i j : ℕ} (hij : i ≠ j) : IsCoprime (Pseq i) (Pseq j) := by
  rw [(irreducible_iff_prime.mp (Pseq_irr i)).coprime_iff_not_dvd]
  intro hdvd
  rcases (Pseq_irr j).dvd_iff.mp hdvd with hu | hassoc
  · exact (Pseq_irr i).not_isUnit hu
  · rcases hassoc with ⟨u, hu⟩
    have hu1 : (u : Polynomial k2) = 1 := by
      have hd0 : (u : Polynomial k2).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have hc0 : (u : Polynomial k2).coeff 0 ≠ 0 := fun h =>
        u.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
      rw [k2_eq_one_of_ne_zero hc0, map_one]
    rw [hu1, mul_one] at hu
    exact Pseq_ne_of_ne hij hu.symm

/-- Truncated specialization polynomial `s_{i, M}(t) = a_i(t) + P_i(t)^2 β_M(P_i(t))`. -/
noncomputable def sTrunc (i M : ℕ) : Polynomial k2 :=
  aseq i + Pseq i ^ 2 * (betaTrunc M).comp (Pseq i)

lemma sTrunc_sub_dvd (i : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    Pseq i ^ (2 + (M + 1).factorial) ∣ sTrunc i N - sTrunc i M := by
  have : sTrunc i N - sTrunc i M =
      Pseq i ^ 2 * ((betaTrunc N).comp (Pseq i) - (betaTrunc M).comp (Pseq i)) := by
    simp [sTrunc]; ring
  rw [this, pow_add]
  exact mul_dvd_mul_left _ (betaTrunc_sub_dvd hMN (Pseq i))

lemma evalS_sTrunc_sub_dvd (i : ℕ) (G : Polynomial Ps) {M N : ℕ} (hMN : M ≤ N) :
    Pseq i ^ (2 + (M + 1).factorial) ∣ evalS (sTrunc i N) G - evalS (sTrunc i M) G :=
  dvd_trans (sTrunc_sub_dvd i hMN) (dvd_evalS_sub G (sTrunc i N) (sTrunc i M))

/-- `P`-adic multiplicity on nonzero polynomials in `𝔽₂[t]`. -/
lemma exists_not_pow_Pseq_dvd (i : ℕ) {p : Polynomial k2} (hp : p ≠ 0) :
    ∃ n : ℕ, ¬ Pseq i ^ (n + 1) ∣ p := by
  refine ⟨p.natDegree, fun hd => ?_⟩
  have hle := Polynomial.natDegree_le_of_dvd hd hp
  rw [Polynomial.natDegree_pow] at hle
  have := Pseq_deg_pos i; nlinarith

noncomputable def pVal (i : ℕ) (p : Polynomial k2) : ℕ :=
  if hp : p = 0 then 0 else Nat.find (exists_not_pow_Pseq_dvd i hp)

lemma pVal_spec {i : ℕ} {p : Polynomial k2} (hp : p ≠ 0) :
    Pseq i ^ pVal i p ∣ p ∧ ¬ Pseq i ^ (pVal i p + 1) ∣ p := by
  have heq : pVal i p = Nat.find (exists_not_pow_Pseq_dvd i hp) := dif_neg hp
  rw [heq]
  refine ⟨?_, Nat.find_spec (exists_not_pow_Pseq_dvd i hp)⟩
  cases hk : Nat.find (exists_not_pow_Pseq_dvd i hp) with
  | zero => simp
  | succ m =>
    have hlt : m < Nat.find (exists_not_pow_Pseq_dvd i hp) := by omega
    exact not_not.mp (Nat.find_min (exists_not_pow_Pseq_dvd i hp) hlt)

lemma pVal_eq_iff {i : ℕ} {p : Polynomial k2} (hp : p ≠ 0) (k : ℕ) :
    pVal i p = k ↔ Pseq i ^ k ∣ p ∧ ¬ Pseq i ^ (k + 1) ∣ p := by
  constructor
  · rintro rfl; exact pVal_spec hp
  · rintro ⟨hd, hnd⟩
    rcases pVal_spec hp with ⟨hd', hnd'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnd' (dvd_trans (pow_dvd_pow (Pseq i) (Nat.succ_le_of_lt hlt)) hd)
    · exact hnd (dvd_trans (pow_dvd_pow (Pseq i) (Nat.succ_le_of_lt hgt)) hd')

lemma pVal_congr_of_not_dvd {i K : ℕ} {p q : Polynomial k2}
    (hnd : ¬ Pseq i ^ K ∣ p) (hsub : Pseq i ^ K ∣ q - p) :
    q ≠ 0 ∧ ¬ Pseq i ^ K ∣ q ∧ pVal i q = pVal i p := by
  have hp : p ≠ 0 := fun h => hnd (by simp [h])
  have hnq : ¬ Pseq i ^ K ∣ q := fun hq => hnd (by simpa using dvd_sub hq hsub)
  have hq : q ≠ 0 := fun h => hnq (by simp [h])
  refine ⟨hq, hnq, ?_⟩
  rcases pVal_spec hp with ⟨hd, hnd1⟩
  have hlt : pVal i p < K := by
    by_contra hge; exact hnd (dvd_trans (pow_dvd_pow (Pseq i) (le_of_not_gt hge)) hd)
  rw [pVal_eq_iff hq]
  refine ⟨?_, ?_⟩
  · have : q = (q - p) + p := by ring
    rw [this]; exact dvd_add (dvd_trans (pow_dvd_pow (Pseq i) (le_of_lt hlt)) hsub) hd
  · intro hdq
    have hdsub : Pseq i ^ (pVal i p + 1) ∣ q - p :=
      dvd_trans (pow_dvd_pow (Pseq i) (Nat.succ_le_of_lt hlt)) hsub
    exact hnd1 (by simpa using dvd_sub hdq hdsub)

lemma pVal_mul {i : ℕ} {p q : Polynomial k2} (hp : p ≠ 0) (hq : q ≠ 0) :
    pVal i (p * q) = pVal i p + pVal i q := by
  rw [pVal_eq_iff (mul_ne_zero hp hq)]
  rcases pVal_spec hp with ⟨hdp, hnp⟩
  rcases pVal_spec hq with ⟨hdq, hnq⟩
  refine ⟨by rw [pow_add]; exact mul_dvd_mul hdp hdq, ?_⟩
  have hcancel : ∀ (a b : ℕ) (x y : Polynomial k2),
      p = Pseq i ^ a * x → q = Pseq i ^ b * y →
      ¬ Pseq i ^ (a + 1) ∣ p → ¬ Pseq i ^ (b + 1) ∣ q →
      ¬ Pseq i ^ (a + b + 1) ∣ p * q := by
    intro a b x y hx hy hna hnb hd
    have h1 : Pseq i ^ (a + b) * Pseq i ∣ Pseq i ^ (a + b) * (x * y) := by
      rw [← pow_succ]; convert hd using 1; rw [hx, hy, pow_add]; ring
    have h2 : Pseq i ∣ x * y :=
      (mul_dvd_mul_iff_left (pow_ne_zero (a + b) (Pseq_irr i).ne_zero)).mp h1
    rcases (irreducible_iff_prime.mp (Pseq_irr i)).dvd_or_dvd h2 with h | h
    · exact hna (by rw [hx, pow_succ]; exact mul_dvd_mul_left _ h)
    · exact hnb (by rw [hy, pow_succ]; exact mul_dvd_mul_left _ h)
  rcases hdp with ⟨p', hp'⟩
  rcases hdq with ⟨q', hq'⟩
  exact hcancel (pVal i p) (pVal i q) p' q' hp' hq' hnp hnq

/-- Valuation `viPoly i G` of a nonzero polynomial `G ∈ 𝔽₂[s][t]`. -/
noncomputable def viPoly (i : ℕ) (G : Polynomial Ps) : ℕ :=
  if hG : G = 0 then 0
  else
    let M := Classical.choose (exists_not_dvd_evalS (Pseq_deg_pos i) (aseq i) hG)
    pVal i (evalS (sTrunc i M) G)

lemma viPoly_eq_of_not_dvd (i : ℕ) {G : Polynomial Ps} (M : ℕ)
    (hnd : ¬ Pseq i ^ (2 + (M + 1).factorial) ∣ evalS (sTrunc i M) G) :
    viPoly i G = pVal i (evalS (sTrunc i M) G) := by
  have hG : G ≠ 0 := fun h => hnd (by simp [h])
  simp only [viPoly, dif_neg hG]
  set M₀ := Classical.choose (exists_not_dvd_evalS (Pseq_deg_pos i) (aseq i) hG)
  have hM₀ : ¬ Pseq i ^ (2 + (M₀ + 1).factorial) ∣ evalS (sTrunc i M₀) G :=
    Classical.choose_spec (exists_not_dvd_evalS (Pseq_deg_pos i) (aseq i) hG)
  rcases le_total M M₀ with hle | hle
  · exact (pVal_congr_of_not_dvd hnd (evalS_sTrunc_sub_dvd i G hle)).2.2
  · exact (pVal_congr_of_not_dvd hM₀ (evalS_sTrunc_sub_dvd i G hle)).2.2.symm

lemma exists_good_M (i : ℕ) {G : Polynomial Ps} (hG : G ≠ 0) (M₀ : ℕ) :
    ∃ M ≥ M₀, ∀ N ≥ M, evalS (sTrunc i N) G ≠ 0 ∧
      ¬ Pseq i ^ (2 + (N + 1).factorial) ∣ evalS (sTrunc i N) G ∧
      viPoly i G = pVal i (evalS (sTrunc i N) G) := by
  rcases exists_not_dvd_evalS (Pseq_deg_pos i) (aseq i) hG with ⟨M₁, hM₁⟩
  refine ⟨max M₀ M₁, le_max_left _ _, fun N hN => ?_⟩
  have hM₁N : M₁ ≤ N := le_trans (le_max_right _ _) hN
  rcases pVal_congr_of_not_dvd hM₁ (evalS_sTrunc_sub_dvd i G hM₁N) with ⟨hne, hnd1, heq⟩
  have hndN : ¬ Pseq i ^ (2 + (N + 1).factorial) ∣ evalS (sTrunc i N) G := fun h =>
    hnd1 (dvd_trans (pow_dvd_pow (Pseq i) (by gcongr)) h)
  exact ⟨hne, hndN, viPoly_eq_of_not_dvd i N hndN⟩

lemma viPoly_one (i : ℕ) : viPoly i 1 = 0 := by
  have hnd : ¬ Pseq i ^ (2 + (0 + 1).factorial) ∣ evalS (sTrunc i 0) 1 := by
    rw [map_one]; intro h
    exact (Pseq_irr i).not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self (Pseq i) (by omega)) h))
  rw [viPoly_eq_of_not_dvd i 0 hnd, map_one, pVal_eq_iff one_ne_zero]
  refine ⟨by simp, fun h => (Pseq_irr i).not_isUnit (isUnit_of_dvd_one (by simpa using h))⟩

lemma viPoly_mul (i : ℕ) {G₁ G₂ : Polynomial Ps} (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0) :
    viPoly i (G₁ * G₂) = viPoly i G₁ + viPoly i G₂ := by
  rcases exists_good_M i h₁ 0 with ⟨M₁, _, hM₁⟩
  rcases exists_good_M i h₂ M₁ with ⟨M₂, h12, hM₂⟩
  rcases exists_good_M i (mul_ne_zero h₁ h₂) M₂ with ⟨M, h2M, hM⟩
  rw [(hM M le_rfl).2.2, (hM₁ M (le_trans h12 h2M)).2.2, (hM₂ M h2M).2.2, map_mul,
    pVal_mul (hM₁ M (le_trans h12 h2M)).1 (hM₂ M h2M).1]

lemma viPoly_add_ge (i : ℕ) {G₁ G₂ : Polynomial Ps}
    (h₁ : G₁ ≠ 0) (h₂ : G₂ ≠ 0) (h12 : G₁ + G₂ ≠ 0) :
    min (viPoly i G₁) (viPoly i G₂) ≤ viPoly i (G₁ + G₂) := by
  rcases exists_good_M i h₁ 0 with ⟨M₁, _, hM₁⟩
  rcases exists_good_M i h₂ M₁ with ⟨M₂, h12', hM₂⟩
  rcases exists_good_M i h12 M₂ with ⟨M, h2M, hM⟩
  rcases hM₁ M (le_trans h12' h2M) with ⟨hn1, _, he1⟩
  rcases hM₂ M h2M with ⟨hn2, _, he2⟩
  rcases hM M le_rfl with ⟨hn3, _, he3⟩
  rw [he1, he2, he3]
  have hstep : ∀ (k : ℕ) (p₁ p₂ : Polynomial k2), p₁ ≠ 0 → p₂ ≠ 0 → p₁ + p₂ ≠ 0 →
      k ≤ pVal i p₁ → k ≤ pVal i p₂ → k ≤ pVal i (p₁ + p₂) := by
    intro k p₁ p₂ hp₁ hp₂ hp12 hk₁ hk₂
    have hd : Pseq i ^ k ∣ p₁ + p₂ :=
      dvd_add (dvd_trans (pow_dvd_pow (Pseq i) hk₁) (pVal_spec hp₁).1)
        (dvd_trans (pow_dvd_pow (Pseq i) hk₂) (pVal_spec hp₂).1)
    by_contra hlt
    exact (pVal_spec hp12).2 (dvd_trans (pow_dvd_pow (Pseq i) (Nat.succ_le_of_lt (lt_of_not_ge hlt))) hd)
  rw [map_add] at hn3 ⊢
  exact hstep _ _ _ hn1 hn2 hn3 (min_le_left _ _) (min_le_right _ _)

lemma viPoly_map_C (i : ℕ) {p : Polynomial k2} (hp : p ≠ 0) :
    viPoly i (p.map C) = pVal i p := by
  have hG : p.map (C : k2 →+* Ps) ≠ 0 := fun h =>
    hp (Polynomial.map_injective C Polynomial.C_injective (by simpa using h))
  rcases exists_good_M i hG 0 with ⟨M, _, hM⟩
  rw [(hM M le_rfl).2.2, evalS_map_C]

lemma viPoly_Pseq (i : ℕ) : viPoly i ((Pseq i).map C) = 1 := by
  rw [viPoly_map_C i (Pseq_irr i).ne_zero, pVal_eq_iff (Pseq_irr i).ne_zero]
  refine ⟨by simp, fun h => ?_⟩
  have hle := Polynomial.natDegree_le_of_dvd h (Pseq_irr i).ne_zero
  rw [Polynomial.natDegree_pow] at hle
  have := Pseq_deg_pos i; omega

lemma viPoly_Pseq_ne {i j : ℕ} (hij : i ≠ j) : viPoly i ((Pseq j).map C) = 0 := by
  rw [viPoly_map_C i (Pseq_irr j).ne_zero, pVal_eq_iff (Pseq_irr j).ne_zero]
  refine ⟨by simp, fun h => ?_⟩
  rw [zero_add, pow_one] at h
  exact (Pseq_irr i).not_isUnit ((Pseq_coprime_of_ne hij).isUnit_of_dvd' dvd_rfl h)

lemma viPoly_Qseq_same (i : ℕ) : viPoly i (C (Qseq i)) = 2 := by
  have hev : evalS (sTrunc i 0) (C (Qseq i)) = (Qseq i).comp (aseq i + Pseq i ^ 2) := by
    simp [evalS_C, sTrunc, betaTrunc, one_comp]
  have ht := sq_dvd_eval_add_sub (Qseq i) (aseq i) (Pseq i ^ 2)
  have hP3 : Pseq i ^ 3 ∣ (Qseq i).comp (aseq i + Pseq i ^ 2) -
      (Qseq i).derivative.comp (aseq i) * Pseq i ^ 2 := by
    have h1 : Pseq i ^ 3 ∣ (Pseq i ^ 2) ^ 2 := ⟨Pseq i, by ring⟩
    have h2 := dvd_add (dvd_trans h1 ht) (Pseq_Qa i)
    convert h2 using 1; ring
  have hd2 : Pseq i ^ 2 ∣ evalS (sTrunc i 0) (C (Qseq i)) := by
    rw [hev]
    have hsub : Pseq i ^ 2 ∣ (Qseq i).comp (aseq i + Pseq i ^ 2) -
        (Qseq i).derivative.comp (aseq i) * Pseq i ^ 2 :=
      dvd_trans (pow_dvd_pow (Pseq i) (by omega)) hP3
    have hmul2 : Pseq i ^ 2 ∣ (Qseq i).derivative.comp (aseq i) * Pseq i ^ 2 := ⟨(Qseq i).derivative.comp (aseq i), by ring⟩
    have := dvd_add hsub hmul2
    simpa using this
  have hnd3 : ¬ Pseq i ^ 3 ∣ evalS (sTrunc i 0) (C (Qseq i)) := by
    rw [hev]; intro h
    have hlin : Pseq i ^ 3 ∣ (Qseq i).derivative.comp (aseq i) * Pseq i ^ 2 := by
      simpa using dvd_sub h hP3
    have : Pseq i ^ 2 * Pseq i ∣ Pseq i ^ 2 * (Qseq i).derivative.comp (aseq i) := by
      convert hlin using 1 <;> ring
    exact Pseq_Q'a i ((mul_dvd_mul_iff_left (pow_ne_zero 2 (Pseq_irr i).ne_zero)).mp this)
  have hEq : 2 + (0 + 1).factorial = 3 := rfl
  rw [viPoly_eq_of_not_dvd i 0 (by rwa [hEq]),
    pVal_eq_iff (fun h => hnd3 (by simp [h]))]
  exact ⟨hd2, hnd3⟩

lemma viPoly_Qseq_ne {i j : ℕ} (hij : i ≠ j) : viPoly i (C (Qseq j)) = 0 := by
  have hnd1 : ¬ Pseq i ∣ evalS (sTrunc i 0) (C (Qseq j)) := by
    rw [evalS_C]; intro hd
    have hsub : Pseq i ∣ (Qseq j).comp (sTrunc i 0) - (Qseq j).comp (aseq i) :=
      dvd_trans ⟨Pseq i * (betaTrunc 0).comp (Pseq i), by simp [sTrunc]; ring⟩
        (dvd_eval_sub (Qseq j) (sTrunc i 0) (aseq i))
    have hQj : Pseq i ∣ (Qseq j).comp (aseq i) := by simpa using dvd_sub hd hsub
    have hQi : Pseq i ∣ (Qseq i).comp (aseq i) :=
      dvd_trans (dvd_pow_self (Pseq i) (by omega)) (Pseq_Qa i)
    have hcop : IsCoprime (Qseq i) (Qseq j) := by
      rw [(irreducible_iff_prime.mp (Qseq_irr i)).coprime_iff_not_dvd]
      intro hdiv
      rcases (Qseq_irr j).dvd_iff.mp hdiv with hu | ⟨u, hu⟩
      · exact (Qseq_irr i).not_isUnit hu
      · have hd0 : (u : Ps).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        have hc0 : (u : Ps).coeff 0 ≠ 0 := fun h =>
          u.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
        have hu1 : (u : Ps) = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, k2_eq_one_of_ne_zero hc0, map_one]
        rw [hu1, mul_one] at hu
        exact hij (Qseq_inj hu.symm)
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (fun p : Polynomial k2 => p.comp (aseq i)) huv
    simp only [add_comp, mul_comp, one_comp] at h1
    have : Pseq i ∣ (1 : Polynomial k2) := by
      rw [← h1]; exact dvd_add (dvd_mul_of_dvd_right hQi _) (dvd_mul_of_dvd_right hQj _)
    exact (Pseq_irr i).not_isUnit (isUnit_of_dvd_one this)
  have hnd3 : ¬ Pseq i ^ (2 + (0 + 1).factorial) ∣ evalS (sTrunc i 0) (C (Qseq j)) := fun h =>
    hnd1 (dvd_trans (dvd_pow_self (Pseq i) (by omega)) h)
  rw [viPoly_eq_of_not_dvd i 0 hnd3, pVal_eq_iff (fun h => hnd1 (by simp [h]))]
  exact ⟨by simp, by simpa using hnd1⟩

lemma viPoly_sub_sTrunc_ge (i M : ℕ) :
    2 + (M + 1).factorial ≤ viPoly i (C X - (sTrunc i M).map C) := by
  have hG : (C (X : Ps) - (sTrunc i M).map C : Polynomial Ps) ≠ 0 := by
    intro h
    have heq : (C (X : Ps) : Polynomial Ps) = (sTrunc i M).map C := sub_eq_zero.mp h
    have := congrArg (fun p : Polynomial Ps => (p.coeff 0).coeff 1) heq
    simp at this
  rcases exists_good_M i hG M with ⟨N, hMN, hN⟩
  rcases hN N le_rfl with ⟨hne, _, heq⟩
  rw [heq]
  have hev : evalS (sTrunc i N) (C X - (sTrunc i M).map C) = sTrunc i N - sTrunc i M := by
    simp [map_sub, evalS_C, evalS_map_C]
  have hdvd : Pseq i ^ (2 + (M + 1).factorial) ∣ evalS (sTrunc i N) (C X - (sTrunc i M).map C) := by
    rw [hev]; exact sTrunc_sub_dvd i hMN
  by_contra hlt
  exact (pVal_spec hne).2 (dvd_trans (pow_dvd_pow (Pseq i) (Nat.succ_le_of_lt (lt_of_not_ge hlt))) hdvd)

/-- Every nonzero `c ∈ 𝔽₂[s]` has `viPoly i (C c) = 0` for all but finitely many `i`, and in fact
`viPoly i (C c)` is always even! -/
lemma viPoly_C_even (i : ℕ) : ∀ {c : Ps}, c ≠ 0 → ∃ k : ℕ, viPoly i (C c) = 2 * k := by
  intro c
  induction hn : c.natDegree using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro hc
    by_cases hu : IsUnit c
    · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hc0 : c.coeff 0 ≠ 0 := fun h => hc (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
      have hc1 : c = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, k2_eq_one_of_ne_zero hc0, map_one]
      rw [hc1]; exact ⟨0, by simpa using viPoly_one i⟩
    · rcases WfDvdMonoid.exists_irreducible_factor hu hc with ⟨q, hqi, a, rfl⟩
      have ha : a ≠ 0 := right_ne_zero_of_mul hc
      have hlt : a.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hqi.ne_zero ha]
        have := hqi.natDegree_pos; omega
      rcases ih a.natDegree hlt (c := a) rfl ha with ⟨k, hk⟩
      rcases enumQ.surjective ⟨q, monic_of_irreducible_k2 hqi, hqi⟩ with ⟨j, hj⟩
      have hqj : q = Qseq j := (congrArg Subtype.val hj).symm
      rw [C_mul, viPoly_mul i (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr ha), hk, hqj]
      by_cases hij : i = j
      · subst hij; rw [viPoly_Qseq_same]; exact ⟨k + 1, by omega⟩
      · rw [viPoly_Qseq_ne hij]; exact ⟨k, by omega⟩

/-- Finite character of `viPoly`: any nonzero `G ∈ 𝔽₂[s][t]` satisfies `0 < viPoly i G` for only
finitely many `i : ℕ`. -/
lemma finite_viPoly_pos {G : Polynomial Ps} (hG : G ≠ 0) :
    {i : ℕ | 0 < viPoly i G}.Finite := by
  -- Pick some `r₀` with `G.coeff r₀ ≠ 0`.
  have hsup : G.support.Nonempty := Polynomial.support_nonempty.mpr hG
  rcases hsup with ⟨r₀, hr₀⟩
  have hcr₀ : G.coeff r₀ ≠ 0 := Polynomial.mem_support_iff.mp hr₀
  -- For `i ≥ G.natDegree`, `lseq i ≥ i + 2 > G.natDegree`; we show `0 < viPoly i G → Qseq i ∣ G.coeff r₀`!
  let S₁ : Set ℕ := {i : ℕ | i ≤ G.natDegree}
  let S₂ : Set ℕ := {i : ℕ | (Qseq i).natDegree ≤ (G.coeff r₀).natDegree ∧ Qseq i ∣ G.coeff r₀}
  have hS₁ : S₁.Finite := Set.finite_le_nat G.natDegree
  have hS₂ : S₂.Finite := by
    -- Only finitely many polynomials in `𝔽₂[s]` have `natDegree ≤ D`, and `Qseq` is injective!
    let D := (G.coeff r₀).natDegree
    let f : S₂ → (Fin (D + 1) → k2) := fun x j => (Qseq x.1).coeff j
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext; apply Qseq_inj; ext n
      by_cases hn : n < D + 1
      · exact congrFun hxy ⟨n, hn⟩
      · have hx := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt x.2.1 (by omega : D < n))
        have hy := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt y.2.1 (by omega : D < n))
        rw [hx, hy]
    exact Finite.of_injective f hfinj
  refine (hS₁.union hS₂).subset fun i (hi : 0 < viPoly i G) => ?_
  by_cases hle : i ≤ G.natDegree
  · exact Or.inl hle
  · right
    have hli : G.natDegree < lseq i := by have := lseq_ge i; omega
    -- `0 < viPoly i G` implies `Pseq i ∣ G(aseq i, t)`.
    rcases exists_good_M i hG 0 with ⟨M, _, hM⟩
    rcases hM M le_rfl with ⟨hne, _, heq⟩
    rw [heq] at hi
    have hd1 : Pseq i ∣ evalS (sTrunc i M) G := by
      have h1 : 1 ≤ pVal i (evalS (sTrunc i M) G) := hi
      simpa only [pow_one] using dvd_trans (pow_dvd_pow (Pseq i) h1) (pVal_spec hne).1
    have hsub : Pseq i ∣ evalS (sTrunc i M) G - evalS (aseq i) G :=
      dvd_trans ⟨Pseq i * (betaTrunc M).comp (Pseq i), by simp [sTrunc]; ring⟩
        (dvd_evalS_sub G (sTrunc i M) (aseq i))
    have hd0 : Pseq i ∣ evalS (aseq i) G := by simpa using dvd_sub hd1 hsub
    -- Work in `L = AdjoinRoot (Pseq i)` and subfield `E = k2(ᾱ)` of degree `(Qseq i).natDegree`.
    have : Fact (Irreducible (Pseq i)) := ⟨Pseq_irr i⟩
    let α : AdjoinRoot (Pseq i) := AdjoinRoot.mk (Pseq i) (aseq i)
    let E : IntermediateField k2 (AdjoinRoot (Pseq i)) := IntermediateField.adjoin k2 {α}
    have hQα : Polynomial.aeval α (Qseq i) = 0 := by
      have hmk : ∀ q : Ps, AdjoinRoot.mk (Pseq i) (q.comp (aseq i)) = Polynomial.aeval α q := fun q => by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ => rw [add_comp, map_add, map_add, ih₁, ih₂]
        | monomial n b => rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
      replace hmk := hmk (Qseq i)
      rw [← hmk, AdjoinRoot.mk_eq_zero]
      exact dvd_trans (dvd_pow_self (Pseq i) (by omega)) (Pseq_Qa i)
    have hminα : minpoly k2 α = Qseq i :=
      (minpoly.eq_of_irreducible_of_monic (Qseq_irr i) hQα (Qseq_monic i)).symm
    have hα_int : IsIntegral k2 α := ⟨Qseq i, Qseq_monic i, hQα⟩
    have hfrE : Module.finrank k2 E = (Qseq i).natDegree := by
      rw [IntermediateField.adjoin.finrank hα_int, hminα]
    have hfrL : Module.finrank k2 (AdjoinRoot (Pseq i)) = lseq i * (Qseq i).natDegree := by
      have hpb := (AdjoinRoot.powerBasis (Pseq_irr i).ne_zero).finrank
      rw [AdjoinRoot.powerBasis_dim, Pseq_deg i] at hpb; exact hpb
    have : Module.Finite k2 (AdjoinRoot (Pseq i)) :=
      (AdjoinRoot.powerBasis (Pseq_irr i).ne_zero).finite
    have hfrLE : Module.finrank E (AdjoinRoot (Pseq i)) = lseq i := by
      have hmul := Module.finrank_mul_finrank k2 E (AdjoinRoot (Pseq i))
      rw [hfrE, hfrL, mul_comm] at hmul
      exact Nat.eq_of_mul_eq_mul_right (Qseq_deg_pos i) hmul
    -- `τ = AdjoinRoot.root (Pseq i)` generates `L` over `k2`, hence over `E`, so `deg(minpoly E τ) = lseq i`!
    let τ : AdjoinRoot (Pseq i) := AdjoinRoot.root (Pseq i)
    have hτ_int : IsIntegral E τ := Algebra.IsIntegral.isIntegral τ
    have hadjτ : IntermediateField.adjoin E ({τ} : Set (AdjoinRoot (Pseq i))) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rcases AdjoinRoot.mk_surjective x with ⟨p, rfl⟩
      have : AdjoinRoot.mk (Pseq i) p = Polynomial.aeval τ p := by simp [τ]
      rw [this]
      have hmemτ : ∀ q : Polynomial k2,
          Polynomial.aeval τ q ∈ IntermediateField.adjoin E ({τ} : Set (AdjoinRoot (Pseq i))) :=
        fun q => by
          induction q using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
          | monomial n b =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.aeval_C, Polynomial.aeval_X]
            refine Subalgebra.mul_mem _ ?_
              (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self E τ) n)
            have hc : algebraMap k2 (AdjoinRoot (Pseq i)) b =
                algebraMap E (AdjoinRoot (Pseq i)) (algebraMap k2 E b) := rfl
            rw [hc]; exact IntermediateField.algebraMap_mem _ _
      exact hmemτ p
    have hdeg_minτ : (minpoly E τ).natDegree = lseq i := by
      have h1 := IntermediateField.adjoin.finrank hτ_int
      rw [hadjτ, IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hfrLE] at h1
      exact h1.symm
    -- Build the polynomial `gE ∈ E[X]` with coefficients `aeval α (G.coeff r)` (lifted to `E`).
    have hmemE : ∀ c : Ps, Polynomial.aeval α c ∈ E := fun c => by
      induction c using Polynomial.induction_on' with
      | add c₁ c₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
      | monomial n b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        exact Subalgebra.mul_mem _ (IntermediateField.algebraMap_mem E b) (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self k2 α) n)
    let gE : Polynomial E :=
      ∑ r ∈ Finset.range (G.natDegree + 1),
        Polynomial.monomial r (⟨Polynomial.aeval α (G.coeff r), hmemE (G.coeff r)⟩ : E)
    have hgE_eval : Polynomial.aeval τ gE = 0 := by
      have h1 : Polynomial.aeval τ gE = AdjoinRoot.mk (Pseq i) (evalS (aseq i) G) := by
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
        simp only [gE, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, evalS_C, evalS_X]
        apply Finset.sum_congr rfl; intro r _
        have hmk : ∀ q : Ps, AdjoinRoot.mk (Pseq i) (q.comp (aseq i)) = Polynomial.aeval α q := fun q => by
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ => rw [add_comp, map_add, map_add, ih₁, ih₂]
          | monomial n b => rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
        replace hmk := hmk (G.coeff r)
        rw [hmk]; rfl
      rw [h1, AdjoinRoot.mk_eq_zero.mpr hd0]
    have hgE_zero : gE = 0 := by
      by_contra hneE
      have hdvd_min : minpoly E τ ∣ gE := minpoly.dvd E τ hgE_eval
      have hle1 := Polynomial.natDegree_le_of_dvd hdvd_min hneE
      have hle2 : gE.natDegree ≤ G.natDegree := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun r hr => ?_⟩
        refine le_trans (Polynomial.natDegree_monomial_le _) ?_
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    have hr₀_le : r₀ < G.natDegree + 1 := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hcr₀)
    have hc0 : Polynomial.aeval α (G.coeff r₀) = 0 := by
      have h0 := congrArg (fun p : Polynomial E => (p.coeff r₀).1) hgE_zero
      simp only [gE, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range, hr₀_le, ↓reduceIte, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at h0
      exact h0
    have hdvdQ : Qseq i ∣ G.coeff r₀ := by
      rw [← hminα]; exact minpoly.dvd k2 α hc0
    exact ⟨Polynomial.natDegree_le_of_dvd hdvdQ hcr₀, hdvdQ⟩




/-! ### Section 2: Extension `vi i : F → WithTop ℤ`, DVR `Ovi i`, and regular domain `B` -/

/-- Canonical ring homomorphism `𝔽₂[s][t] →+* F = FractionRing R0`. -/
noncomputable def pstToF : Polynomial Ps →+* F :=
  (algebraMap R0 F).comp pstToR0

lemma pstToF_injective : Function.Injective pstToF :=
  (IsFractionRing.injective R0 F).comp pstToR0_injective

lemma pstToF_ne_zero {G : Polynomial Ps} (hG : G ≠ 0) : pstToF G ≠ 0 := fun h =>
  hG (pstToF_injective (by simpa using h))

/-- Every element of `R0 = 𝔽₂(s)[t]` is `pstToR0 G / C d` for some `G ∈ 𝔽₂[s][t]` and `d ∈ 𝔽₂[s] \ {0}`. -/
lemma R0_clear_denom (f : R0) :
    ∃ (G : Polynomial Ps) (d : Ps), d ≠ 0 ∧
      pstToR0 (C d) * f = pstToR0 G := by
  let den : ℕ → Ps := fun n => (IsLocalization.sec (nonZeroDivisors Ps) (f.coeff n)).2.1
  let num : ℕ → Ps := fun n => (IsLocalization.sec (nonZeroDivisors Ps) (f.coeff n)).1
  let d : Ps := ∏ n ∈ f.support, den n
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ =>
    nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors Ps) (f.coeff n)).2.2
  let G : Polynomial Ps :=
    ∑ n ∈ f.support, Polynomial.monomial n (num n * ∏ m ∈ f.support.erase n, den m)
  refine ⟨G, d, hd, ?_⟩
  ext n
  simp only [pstToR0, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with hn
  · have hsec := IsLocalization.sec_spec (nonZeroDivisors Ps) (f.coeff n)
    have hd_eq : d = den n * ∏ m ∈ f.support.erase n, den m :=
      (Finset.mul_prod_erase f.support den hn).symm
    rw [hd_eq, map_mul, map_mul, ← hsec]; ring
  · simp [Polynomial.notMem_support_iff.mp hn]

/-- Every element of `F` is a ratio `pstToF G / pstToF H` with `H ≠ 0`. -/
lemma F_exists_ratio (x : F) :
    ∃ (G H : Polynomial Ps), H ≠ 0 ∧ x * pstToF H = pstToF G := by
  rcases IsLocalization.surj (nonZeroDivisors R0) x with ⟨⟨f, s⟩, hspec⟩
  have hs0 : (s : R0) ≠ 0 := nonZeroDivisors.ne_zero s.2
  rcases R0_clear_denom f with ⟨Gf, df, hdf, hf⟩
  rcases R0_clear_denom (s : R0) with ⟨Gs, ds, hds, hs⟩
  have hGs0 : Gs ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs
    rcases mul_eq_zero.mp hs with h1 | h2
    · have h2 : pstToR0 (C ds) = pstToR0 0 := by rw [map_zero]; exact h1
      exact hds (C_injective (by rw [C_0]; exact pstToR0_injective h2))
    · exact hs0 h2
  refine ⟨C ds * Gf, C df * Gs, mul_ne_zero (C_ne_zero.mpr hdf) hGs0, ?_⟩
  have hfF := congrArg (algebraMap R0 F) hf
  have hsF := congrArg (algebraMap R0 F) hs
  simp only [map_mul] at hfF hsF
  change x * pstToF (C df * Gs) = pstToF (C ds * Gf)
  simp only [map_mul]
  change pstToF (C df) * algebraMap R0 F f = pstToF Gf at hfF
  change pstToF (C ds) * algebraMap R0 F (s : R0) = pstToF Gs at hsF
  calc x * (pstToF (C df) * pstToF Gs)
      = pstToF (C df) * pstToF (C ds) * (x * algebraMap R0 F (s : R0)) := by rw [← hsF]; ring
    _ = pstToF (C ds) * (pstToF (C df) * algebraMap R0 F f) := by rw [hspec]; ring
    _ = pstToF (C ds) * pstToF Gf := by rw [hfF]

/-- Discrete valuation `vi i : F → WithTop ℤ`. -/
noncomputable def vi (i : ℕ) (x : F) : WithTop ℤ :=
  if x = 0 then ⊤
  else
    (((viPoly i (Classical.choose (F_exists_ratio x)) : ℤ) -
      (viPoly i (Classical.choose (Classical.choose_spec (F_exists_ratio x))) : ℤ) : ℤ) : WithTop ℤ)

lemma vi_zero (i : ℕ) : vi i 0 = ⊤ := by simp [vi]

lemma vi_eq_of_ratio (i : ℕ) {x : F} {G H : Polynomial Ps}
    (hG : G ≠ 0) (hH : H ≠ 0) (h : x * pstToF H = pstToF G) :
    vi i x = (((viPoly i G : ℤ) - (viPoly i H : ℤ) : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := fun h0 => by simp [h0] at h; exact pstToF_ne_zero hG h.symm
  simp only [vi, if_neg hx]
  let G₀ := Classical.choose (F_exists_ratio x)
  let H₀ := Classical.choose (Classical.choose_spec (F_exists_ratio x))
  have hspec₀ : H₀ ≠ 0 ∧ x * pstToF H₀ = pstToF G₀ :=
    Classical.choose_spec (Classical.choose_spec (F_exists_ratio x))
  rcases hspec₀ with ⟨hH₀, h₀⟩
  have hG₀ : G₀ ≠ 0 := fun hg0 =>
    mul_ne_zero hx (pstToF_ne_zero hH₀) (by rw [h₀, hg0, map_zero])
  have hcross : G₀ * H = G * H₀ := pstToF_injective (by
    simp only [map_mul]
    calc pstToF G₀ * pstToF H = (x * pstToF H₀) * pstToF H := by rw [h₀]
      _ = (x * pstToF H) * pstToF H₀ := by ring
      _ = pstToF G * pstToF H₀ := by rw [h])
  have hv : (viPoly i G₀ : ℤ) + (viPoly i H : ℤ) = (viPoly i G : ℤ) + (viPoly i H₀ : ℤ) := by
    exact_mod_cast (viPoly_mul i hG₀ hH).symm.trans ((congrArg (viPoly i) hcross).trans (viPoly_mul i hG hH₀))
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (sub_eq_sub_iff_add_eq_add.mpr hv)

lemma vi_ne_top_iff (i : ℕ) (x : F) : vi i x ≠ ⊤ ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; exact h (vi_zero i)
  · intro hx; simp [vi, if_neg hx]

lemma vi_pstToF (i : ℕ) {G : Polynomial Ps} (hG : G ≠ 0) :
    vi i (pstToF G) = ((viPoly i G : ℤ) : WithTop ℤ) := by
  rw [vi_eq_of_ratio i hG one_ne_zero (by simp), viPoly_one]; simp

lemma vi_one (i : ℕ) : vi i 1 = 0 := by
  simpa [viPoly_one] using vi_pstToF i (one_ne_zero (α := Polynomial Ps))

lemma vi_neg (i : ℕ) (x : F) : vi i (-x) = vi i x := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases F_exists_ratio x with ⟨G, H, hH, h⟩
    have hG : G ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact mul_ne_zero hx (pstToF_ne_zero hH) h
    have hnegG : -G = G := by
      ext n m; change -(G.coeff n).coeff m = (G.coeff n).coeff m
      exact CharTwo.neg_eq _
    have h2 : (-x) * pstToF H = pstToF (-G) := by rw [map_neg, neg_mul, h]
    rw [vi_eq_of_ratio i hG hH h, vi_eq_of_ratio i (by rw [hnegG]; exact hG) hH h2, hnegG]

lemma vi_mul (i : ℕ) (x y : F) : vi i (x * y) = vi i x + vi i y := by
  by_cases hx : x = 0
  · simp [hx, vi_zero]
  by_cases hy : y = 0
  · simp [hy, vi_zero]
  rcases F_exists_ratio x with ⟨Gx, Hx, hHx, hxeq⟩
  rcases F_exists_ratio y with ⟨Gy, Hy, hHy, hyeq⟩
  have hGx : Gx ≠ 0 := fun h0 => by rw [h0, map_zero] at hxeq; exact mul_ne_zero hx (pstToF_ne_zero hHx) hxeq
  have hGy : Gy ≠ 0 := fun h0 => by rw [h0, map_zero] at hyeq; exact mul_ne_zero hy (pstToF_ne_zero hHy) hyeq
  have hxy : (x * y) * pstToF (Hx * Hy) = pstToF (Gx * Gy) := by
    simp only [map_mul]
    calc x * y * (pstToF Hx * pstToF Hy) = (x * pstToF Hx) * (y * pstToF Hy) := by ring
      _ = pstToF Gx * pstToF Gy := by rw [hxeq, hyeq]
  rw [vi_eq_of_ratio i hGx hHx hxeq, vi_eq_of_ratio i hGy hHy hyeq,
    vi_eq_of_ratio i (mul_ne_zero hGx hGy) (mul_ne_zero hHx hHy) hxy,
    viPoly_mul i hGx hGy, viPoly_mul i hHx hHy, ← WithTop.coe_add]
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by push_cast; ring)

lemma vi_inv_of_eq (i : ℕ) {x : F} {z : ℤ} (h : vi i x = (z : WithTop ℤ)) :
    vi i x⁻¹ = ((-z : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := (vi_ne_top_iff i x).mp (by rw [h]; simp)
  have hm : vi i x + vi i x⁻¹ = 0 := by rw [← vi_mul, mul_inv_cancel₀ hx, vi_one]
  cases hvi : vi i x⁻¹ with
  | top => exact False.elim ((vi_ne_top_iff i x⁻¹).mpr (inv_ne_zero hx) hvi)
  | coe w =>
    rw [h, hvi, ← WithTop.coe_add] at hm
    have : z + w = 0 := WithTop.coe_eq_coe.mp hm
    exact congrArg (fun t : ℤ => (t : WithTop ℤ)) (by omega)

lemma vi_pow (i : ℕ) (x : F) (n : ℕ) : vi i (x ^ n) = n • vi i x := by
  induction n with
  | zero => simp [vi_one]
  | succ n ih => rw [pow_succ, vi_mul, ih, succ_nsmul]

lemma vi_add_ge (i : ℕ) (x y : F) : min (vi i x) (vi i y) ≤ vi i (x + y) := by
  by_cases hx : x = 0
  · simp [hx, vi_zero]
  by_cases hy : y = 0
  · simp [hy, vi_zero]
  by_cases hxy : x + y = 0
  · simp [hxy, vi_zero]
  rcases F_exists_ratio x with ⟨Gx, Hx, hHx, hxeq⟩
  rcases F_exists_ratio y with ⟨Gy, Hy, hHy, hyeq⟩
  have hGx : Gx ≠ 0 := fun h0 => by rw [h0, map_zero] at hxeq; exact mul_ne_zero hx (pstToF_ne_zero hHx) hxeq
  have hGy : Gy ≠ 0 := fun h0 => by rw [h0, map_zero] at hyeq; exact mul_ne_zero hy (pstToF_ne_zero hHy) hyeq
  have hsum_eq : (x + y) * pstToF (Hx * Hy) = pstToF (Gx * Hy + Gy * Hx) := by
    simp only [map_add, map_mul]
    calc (x + y) * (pstToF Hx * pstToF Hy)
        = (x * pstToF Hx) * pstToF Hy + (y * pstToF Hy) * pstToF Hx := by ring
      _ = pstToF Gx * pstToF Hy + pstToF Gy * pstToF Hx := by rw [hxeq, hyeq]
  have hGsum : Gx * Hy + Gy * Hx ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hsum_eq
    exact mul_ne_zero hxy (pstToF_ne_zero (mul_ne_zero hHx hHy)) hsum_eq
  have hle := viPoly_add_ge i (mul_ne_zero hGx hHy) (mul_ne_zero hGy hHx) hGsum
  rw [viPoly_mul i hGx hHy, viPoly_mul i hGy hHx] at hle
  rw [vi_eq_of_ratio i hGx hHx hxeq, vi_eq_of_ratio i hGy hHy hyeq,
    vi_eq_of_ratio i hGsum (mul_ne_zero hHx hHy) hsum_eq, viPoly_mul i hHx hHy,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  omega

lemma vi_R0_unit_even (i : ℕ) (u : R0ˣ) :
    ∃ k : ℤ, vi i (algebraMap R0 F (u : R0)) = ((2 * k : ℤ) : WithTop ℤ) := by
  have hd0 : (u : R0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu0 : (u : R0).coeff 0 ≠ 0 := fun h =>
    u.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
  rcases IsLocalization.surj (nonZeroDivisors Ps) ((u : R0).coeff 0) with ⟨⟨a, b⟩, hab⟩
  have hb0 : (b : Ps) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hab
    exact mul_ne_zero hu0 ((map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr hb0) hab
  have hratio : algebraMap R0 F (u : R0) * pstToF (C (b : Ps)) = pstToF (C a) := by
    change algebraMap R0 F (u : R0) * algebraMap R0 F (pstToR0 (C (b : Ps))) = algebraMap R0 F (pstToR0 (C a))
    rw [← map_mul]
    congr 1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    simp only [pstToR0, Polynomial.coe_mapRingHom, Polynomial.map_C, ← C_mul, hab]
  rw [vi_eq_of_ratio i (C_ne_zero.mpr ha0) (C_ne_zero.mpr hb0) hratio]
  rcases viPoly_C_even i ha0 with ⟨ka, hka⟩
  rcases viPoly_C_even i hb0 with ⟨kb, hkb⟩
  refine ⟨(ka : ℤ) - (kb : ℤ), ?_⟩
  rw [hka, hkb]; congr 1; push_cast; ring

/-- The discrete valuation ring `Ovi i = {x ∈ F | 0 ≤ vi i x}`. -/
noncomputable def Ovi (i : ℕ) : Subring F where
  carrier := {x : F | (0 : WithTop ℤ) ≤ vi i x}
  zero_mem' := by simp [vi_zero]
  one_mem' := by simp [vi_one]
  add_mem' {x y} hx hy := le_trans (le_min hx hy) (vi_add_ge i x y)
  mul_mem' {x y} hx hy := by
    change (0 : WithTop ℤ) ≤ vi i (x * y); rw [vi_mul]
    cases hvx : vi i x with
    | top => simp
    | coe a => cases hvy : vi i y with
      | top => simp
      | coe b =>
        have ha : 0 ≤ a := WithTop.coe_le_coe.mp (hvx ▸ hx)
        have hb : 0 ≤ b := WithTop.coe_le_coe.mp (hvy ▸ hy)
        rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
  neg_mem' {x} hx := by change (0 : WithTop ℤ) ≤ vi i (-x); rw [vi_neg]; exact hx

lemma isUnit_Ovi_iff (i : ℕ) (x : Ovi i) : IsUnit x ↔ vi i x.1 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (0 : WithTop ℤ) ≤ vi i (u : Ovi i).1 := (u : Ovi i).2
    have h2 : (0 : WithTop ℤ) ≤ vi i (((u⁻¹ : (Ovi i)ˣ) : Ovi i)).1 := ((u⁻¹ : (Ovi i)ˣ) : Ovi i).2
    have hmul : (u : Ovi i).1 * ((u⁻¹ : (Ovi i)ˣ) : Ovi i).1 = 1 :=
      congrArg Subtype.val u.mul_inv
    have hv := congrArg (vi i) hmul
    rw [vi_mul, vi_one] at hv
    have hne1 : (u : Ovi i).1 ≠ 0 := fun h => by simp [h] at hmul
    have hne2 : ((u⁻¹ : (Ovi i)ˣ) : Ovi i).1 ≠ 0 := fun h => by simp [h] at hmul
    cases hvu : vi i (u : Ovi i).1 with
    | top => exact False.elim ((vi_ne_top_iff i _).mpr hne1 hvu)
    | coe a =>
      cases hvi : vi i ((u⁻¹ : (Ovi i)ˣ) : Ovi i).1 with
      | top => exact False.elim ((vi_ne_top_iff i _).mpr hne2 hvi)
      | coe b =>
        rw [hvu] at h1; rw [hvi] at h2; rw [hvu, hvi, ← WithTop.coe_add] at hv
        have ha : 0 ≤ a := WithTop.coe_le_coe.mp h1
        have hb : 0 ≤ b := WithTop.coe_le_coe.mp h2
        have hab : a + b = 0 := WithTop.coe_eq_coe.mp hv
        exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by omega)
  · intro hv
    have hx0 : x.1 ≠ 0 := (vi_ne_top_iff i x.1).mp (by rw [hv]; simp)
    have hinv : (0 : WithTop ℤ) ≤ vi i x.1⁻¹ := by
      rw [vi_inv_of_eq i hv]; simp
    exact ⟨⟨x, ⟨x.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

noncomputable def piOvi (i : ℕ) : Ovi i :=
  ⟨pstToF ((Pseq i).map C), by
    have hne : (Pseq i).map (C : k2 →+* Ps) ≠ 0 := fun h =>
      (Pseq_irr i).ne_zero (Polynomial.map_injective C Polynomial.C_injective (by simpa using h))
    show (0 : WithTop ℤ) ≤ vi i (pstToF ((Pseq i).map C)); rw [vi_pstToF i hne, viPoly_Pseq]; exact WithTop.coe_le_coe.mpr (by omega)⟩

lemma vi_piOvi (i : ℕ) : vi i (piOvi i).1 = (1 : WithTop ℤ) := by
  have hne : (Pseq i).map (C : k2 →+* Ps) ≠ 0 := fun h =>
    (Pseq_irr i).ne_zero (Polynomial.map_injective C Polynomial.C_injective (by simpa using h))
  simpa [piOvi, viPoly_Pseq] using vi_pstToF i hne

lemma Ovi_eq_pow_mul_unit (i : ℕ) {x : Ovi i} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : (Ovi i)ˣ), x = piOvi i ^ n * (u : Ovi i) := by
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  cases hv : vi i x.1 with
  | top => exact False.elim ((vi_ne_top_iff i x.1).mpr hx1 hv)
  | coe z =>
    have hz : 0 ≤ z := WithTop.coe_le_coe.mp (hv ▸ x.2)
    let n : ℕ := z.toNat
    have hnz : (n : ℤ) = z := Int.toNat_of_nonneg hz
    have hpi0 : (piOvi i).1 ≠ 0 := (vi_ne_top_iff i _).mp (by rw [vi_piOvi]; simp)
    let y : F := x.1 * ((piOvi i).1 ^ n)⁻¹
    have hpow_vi : vi i ((piOvi i).1 ^ n) = ((n : ℤ) : WithTop ℤ) := by
      induction n with
      | zero => simpa using vi_one i
      | succ k ih => rw [pow_succ, vi_mul, ih, vi_piOvi]; change ((k : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) = _; rw [← WithTop.coe_add]; push_cast; rfl
    have hvy : vi i y = 0 := by
      rw [vi_mul, hv, vi_inv_of_eq i hpow_vi, ← hnz]
      change ((n : ℤ) : WithTop ℤ) + ((-(n : ℤ) : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add, add_neg_cancel]
    have hy_mem : y ∈ Ovi i := by show (0 : WithTop ℤ) ≤ vi i y; rw [hvy]
    rcases (isUnit_Ovi_iff i ⟨y, hy_mem⟩).mpr hvy with ⟨u, hu⟩
    refine ⟨n, u, Subtype.ext ?_⟩
    change x.1 = (piOvi i).1 ^ n * (u : Ovi i).1
    have hu1 : (u : Ovi i).1 = y := congrArg Subtype.val hu
    rw [hu1]; simp only [y]; rw [mul_comm ((piOvi i).1 ^ n), mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hpi0), mul_one]

instance instPIROvi (i : ℕ) : IsPrincipalIdealRing (Ovi i) := by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, by simp [hI]⟩
  · have hex : ∃ n : ℕ, piOvi i ^ n ∈ I := by
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hI with ⟨x, hxI, hx0⟩
      rcases Ovi_eq_pow_mul_unit i hx0 with ⟨n, u, rfl⟩
      refine ⟨n, ?_⟩
      simpa [mul_assoc] using I.mul_mem_right ((u⁻¹ : (Ovi i)ˣ) : Ovi i) hxI
    let m := Nat.find hex
    have hm : piOvi i ^ m ∈ I := Nat.find_spec hex
    refine ⟨piOvi i ^ m, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))⟩
    intro x hxI
    by_cases hx0 : x = 0
    · simp [hx0]
    · rcases Ovi_eq_pow_mul_unit i hx0 with ⟨n, u, rfl⟩
      have hpin : piOvi i ^ n ∈ I := by
        simpa [mul_assoc] using I.mul_mem_right ((u⁻¹ : (Ovi i)ˣ) : Ovi i) hxI
      have hmn : m ≤ n := Nat.find_min' hex hpin
      rw [Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (piOvi i) hmn) _

instance instLocalRingOvi (i : ℕ) : IsLocalRing (Ovi i) :=
  IsLocalRing.of_nonunits_add fun {x y} hx hy => by
    intro hxy; rw [mem_nonunits_iff] at hx hy; rw [isUnit_Ovi_iff] at hx hy hxy
    have hx1 : (1 : WithTop ℤ) ≤ vi i x.1 := by
      cases hv : vi i x.1 with
      | top => exact le_top
      | coe z =>
        have hz0 : 0 ≤ z := WithTop.coe_le_coe.mp (hv ▸ x.2)
        have hzne : z ≠ 0 := fun h => hx (by rw [hv, h]; rfl)
        exact WithTop.coe_le_coe.mpr (by omega)
    have hy1 : (1 : WithTop ℤ) ≤ vi i y.1 := by
      cases hv : vi i y.1 with
      | top => exact le_top
      | coe z =>
        have hz0 : 0 ≤ z := WithTop.coe_le_coe.mp (hv ▸ y.2)
        have hzne : z ≠ 0 := fun h => hy (by rw [hv, h]; rfl)
        exact WithTop.coe_le_coe.mpr (by omega)
    have hsum : (1 : WithTop ℤ) ≤ vi i (x + y).1 := le_trans (le_min hx1 hy1) (vi_add_ge i x.1 y.1)
    rw [hxy] at hsum; exact absurd (WithTop.coe_le_coe.mp hsum) (by omega)

instance instIsFractionRingOvi (i : ℕ) : IsFractionRing (Ovi i) F := by
  refine ⟨fun s => isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero s.2 (Subtype.ext h),
    fun x => ?_, fun h => ⟨1, by simp [Subtype.ext h]⟩⟩
  by_cases hx : x = 0
  · exact ⟨⟨0, 1⟩, by simp [hx]⟩
  · cases hv : vi i x with
    | top => exact False.elim ((vi_ne_top_iff i x).mpr hx hv)
    | coe z =>
      let m : ℕ := (-z).toNat
      have hm : 0 ≤ z + (m : ℤ) := by omega
      have hmem : x * (piOvi i).1 ^ m ∈ Ovi i := by
        show (0 : WithTop ℤ) ≤ vi i (x * (piOvi i).1 ^ m)
        rw [vi_mul, hv, vi_pow, vi_piOvi]
        have : m • (1 : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) := by
          induction m with
          | zero => rfl
          | succ k ih => rw [succ_nsmul, ih]; change ((k : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) = _; rw [← WithTop.coe_add]; push_cast; rfl
        rw [this]; change (z : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) ≥ ((0 : ℤ) : WithTop ℤ)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr hm
      have hs : piOvi i ^ m ∈ nonZeroDivisors (Ovi i) :=
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m fun h => by
          have := vi_piOvi i; rw [show (piOvi i).1 = 0 from congrArg Subtype.val h, vi_zero] at this
          simp at this)
      exact ⟨⟨⟨x * (piOvi i).1 ^ m, hmem⟩, ⟨piOvi i ^ m, hs⟩⟩, rfl⟩

/-! ### The Dedekind domain `B ⊆ R0` with trivial unit group `Bˣ = {1}` -/

noncomputable def Bring : Subring R0 where
  carrier := {f : R0 | ∀ i : ℕ, (0 : WithTop ℤ) ≤ vi i (algebraMap R0 F f)}
  zero_mem' := by simp [vi_zero]
  one_mem' := by simp [vi_one]
  add_mem' {x y} hx hy i := by
    rw [map_add]; exact le_trans (le_min (hx i) (hy i)) (vi_add_ge i _ _)
  mul_mem' {x y} hx hy i := by rw [map_mul]; exact (Ovi i).mul_mem (hx i) (hy i)
  neg_mem' {x} hx i := by rw [map_neg, vi_neg]; exact hx i

noncomputable def BtoF : Bring →+* F := (algebraMap R0 F).comp Bring.subtype

lemma BtoF_injective : Function.Injective BtoF :=
  (IsFractionRing.injective R0 F).comp Subtype.val_injective

lemma pstToR0_mem_B (G : Polynomial Ps) : pstToR0 G ∈ Bring := by
  intro i
  by_cases hG : G = 0
  · simp [hG, vi_zero]
  · change (0 : WithTop ℤ) ≤ vi i (pstToF G)
    rw [vi_pstToF i hG]
    exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)

noncomputable def pstToB (G : Polynomial Ps) : Bring := ⟨pstToR0 G, pstToR0_mem_B G⟩

noncomputable def qiB (i : ℕ) : Bring := pstToB (C (Qseq i))
noncomputable def piB (i : ℕ) : Bring := pstToB ((Pseq i).map C)

lemma qiB_ne_zero (i : ℕ) : qiB i ≠ 0 := fun h =>
  (Qseq_irr i).ne_zero (C_injective (by rw [C_0]; exact pstToR0_injective (by rw [map_zero]; exact congrArg Subtype.val h)))

lemma piB_ne_zero (i : ℕ) : piB i ≠ 0 := fun h =>
  (Pseq_irr i).ne_zero (Polynomial.map_injective C C_injective
    (by rw [Polynomial.map_zero]; exact pstToR0_injective (by rw [map_zero]; exact congrArg Subtype.val h)))

lemma vi_qiB_same (i : ℕ) : vi i (BtoF (qiB i)) = (2 : WithTop ℤ) := by
  change vi i (pstToF (C (Qseq i))) = 2
  rw [vi_pstToF i (C_ne_zero.mpr (Qseq_irr i).ne_zero), viPoly_Qseq_same]; rfl

lemma vi_qiB_ne {i j : ℕ} (hij : i ≠ j) : vi i (BtoF (qiB j)) = 0 := by
  change vi i (pstToF (C (Qseq j))) = 0
  rw [vi_pstToF i (C_ne_zero.mpr (Qseq_irr j).ne_zero), viPoly_Qseq_ne hij]; rfl

lemma vi_piB_same (i : ℕ) : vi i (BtoF (piB i)) = (1 : WithTop ℤ) := vi_piOvi i

/-- The key element `z_i = P_i(t)^2 / Q_i(s) ∈ B` with `q_i * z_i = p_i ^ 2` and `v_i(z_i) = 0`. -/
noncomputable def ziR0 (i : ℕ) : R0 :=
  C (algebraMap Ps Ks (Qseq i))⁻¹ * (pstToR0 ((Pseq i).map C)) ^ 2

lemma qi_mul_ziR0 (i : ℕ) : (qiB i).1 * ziR0 i = (piB i).1 ^ 2 := by
  have hQ0 : algebraMap Ps Ks (Qseq i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr i).ne_zero
  change pstToR0 (C (Qseq i)) * (C (algebraMap Ps Ks (Qseq i))⁻¹ * (piB i).1 ^ 2) = (piB i).1 ^ 2
  have hc : pstToR0 (C (Qseq i)) = C (algebraMap Ps Ks (Qseq i)) := by simp [pstToR0]
  rw [hc, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]

lemma vi_ziR0_same (i : ℕ) : vi i (algebraMap R0 F (ziR0 i)) = 0 := by
  have h := congrArg (fun r : R0 => vi i (algebraMap R0 F r)) (qi_mul_ziR0 i)
  rw [map_mul, vi_mul, map_pow, vi_pow] at h
  change vi i (BtoF (qiB i)) + vi i (algebraMap R0 F (ziR0 i)) = 2 • vi i (BtoF (piB i)) at h
  rw [vi_qiB_same, vi_piB_same] at h
  cases hv : vi i (algebraMap R0 F (ziR0 i)) with
  | top => rw [hv] at h; simp at h
  | coe z =>
    rw [hv] at h
    change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) at h
    rw [← WithTop.coe_add, WithTop.coe_eq_coe] at h
    exact congrArg (fun w : ℤ => (w : WithTop ℤ)) (by omega)

lemma ziR0_mem_B (i : ℕ) : ziR0 i ∈ Bring := by
  intro j
  by_cases hji : j = i
  · subst hji; rw [vi_ziR0_same]
  · have h := congrArg (fun r : R0 => vi j (algebraMap R0 F r)) (qi_mul_ziR0 i)
    rw [map_mul, vi_mul] at h
    change vi j (BtoF (qiB i)) + vi j (algebraMap R0 F (ziR0 i)) =
      vi j (algebraMap R0 F ((piB i).1 ^ 2)) at h
    rw [vi_qiB_ne hji, zero_add] at h
    rw [h]; exact (pow_mem (piB i).2 2) j

noncomputable def ziB (i : ℕ) : Bring := ⟨ziR0 i, ziR0_mem_B i⟩

lemma qiB_mul_ziB (i : ℕ) : qiB i * ziB i = piB i ^ 2 := Subtype.ext (qi_mul_ziR0 i)

lemma vi_ziB_same (i : ℕ) : vi i (BtoF (ziB i)) = 0 := vi_ziR0_same i

/-- The unit group `Bˣ` is trivial (`Bˣ = {1}`)! -/
lemma ps_eq_one_of_isUnit {w : Ps} (hw : IsUnit w) : w = 1 := by
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hw
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  have hc : w.coeff 0 ≠ 0 := fun h =>
    hw.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h, map_zero])
  rw [k2_eq_one_of_ne_zero hc, map_one]

lemma viPoly_C_zero_of_not_dvd (j : ℕ) : ∀ {y : Ps}, y ≠ 0 → ¬ Qseq j ∣ y → viPoly j (C y) = 0 := by
  intro y
  induction hn : y.natDegree using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    intro hy hnd
    by_cases hu : IsUnit y
    · rw [ps_eq_one_of_isUnit hu, C_1, viPoly_one]
    · rcases WfDvdMonoid.exists_irreducible_factor hu hy with ⟨q, hqi, r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul hy
      have hlt : r.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hqi.ne_zero hr]; have := hqi.natDegree_pos; omega
      rcases enumQ.surjective ⟨q, monic_of_irreducible_k2 hqi, hqi⟩ with ⟨m, hm⟩
      have hqm : q = Qseq m := (congrArg Subtype.val hm).symm
      have hjm : j ≠ m := fun h => hnd (by rw [h, ← hqm]; exact dvd_mul_right q r)
      rw [C_mul, viPoly_mul j (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr hr), hqm,
        viPoly_Qseq_ne hjm, zero_add, ih r.natDegree hlt (y := r) rfl hr (fun h => hnd (dvd_mul_of_dvd_right h q))]

lemma ps_eq_of_forall_viPoly_C : ∀ {x y : Ps}, x ≠ 0 → y ≠ 0 →
    (∀ i : ℕ, viPoly i (C x) = viPoly i (C y)) → x = y := by
  intro x
  induction hn : x.natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro y hx hy hv
    by_cases hxu : IsUnit x
    · rw [ps_eq_one_of_isUnit hxu] at hv ⊢
      by_cases hyu : IsUnit y
      · exact (ps_eq_one_of_isUnit hyu).symm
      · rcases WfDvdMonoid.exists_irreducible_factor hyu hy with ⟨q, hqi, r, rfl⟩
        have hr : r ≠ 0 := right_ne_zero_of_mul hy
        rcases enumQ.surjective ⟨q, monic_of_irreducible_k2 hqi, hqi⟩ with ⟨j, hj⟩
        have hqj : q = Qseq j := (congrArg Subtype.val hj).symm
        have h := hv j
        rw [C_1, viPoly_one, C_mul, viPoly_mul j (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr hr),
          hqj, viPoly_Qseq_same] at h; omega
    · rcases WfDvdMonoid.exists_irreducible_factor hxu hx with ⟨q, hqi, x', rfl⟩
      have hx' : x' ≠ 0 := right_ne_zero_of_mul hx
      have hlt : x'.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hqi.ne_zero hx']; have := hqi.natDegree_pos; omega
      rcases enumQ.surjective ⟨q, monic_of_irreducible_k2 hqi, hqi⟩ with ⟨j, hj⟩
      have hqj : q = Qseq j := (congrArg Subtype.val hj).symm
      have hqdvd : q ∣ y := by
        by_contra hnd
        have hvj := viPoly_C_zero_of_not_dvd j hy (hqj ▸ hnd)
        have h := hv j
        rw [hvj, C_mul, viPoly_mul j (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr hx'),
          hqj, viPoly_Qseq_same] at h; omega
      rcases hqdvd with ⟨y', rfl⟩
      have hy' : y' ≠ 0 := right_ne_zero_of_mul hy
      congr 1
      exact ih x'.natDegree hlt (x := x') (y := y') rfl hx' hy' (fun i => by
        have h := hv i
        rw [C_mul, C_mul, viPoly_mul i (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr hx'),
          viPoly_mul i (C_ne_zero.mpr hqi.ne_zero) (C_ne_zero.mpr hy')] at h; omega)

lemma Bring_units_eq_one (u : Bringˣ) : u = 1 := by
  let uR : R0ˣ := Units.map Bring.subtype.toMonoidHom u
  have hd0 : (uR : R0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit uR.isUnit
  have hc0 : (uR : R0).coeff 0 ≠ 0 := fun h =>
    uR.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h, map_zero])
  -- Show `(uR : R0).coeff 0 = 1` in `Ks = RatFunc k2`.
  rcases IsLocalization.surj (nonZeroDivisors Ps) ((uR : R0).coeff 0) with ⟨⟨a, b⟩, hab⟩
  have hb0 : (b : Ps) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hab
    exact mul_ne_zero hc0 ((map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr hb0) hab
  have hratio : BtoF (u : Bring) * pstToF (C (b : Ps)) = pstToF (C a) := by
    rw [show BtoF (u : Bring) = algebraMap R0 F (uR : R0) from rfl, show pstToF (C (b : Ps)) = algebraMap R0 F (pstToR0 (C (b : Ps))) from rfl, ← map_mul]
    change algebraMap R0 F ((uR : R0) * pstToR0 (C (b : Ps))) = algebraMap R0 F (pstToR0 (C a))
    congr 1; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    simp only [pstToR0, Polynomial.coe_mapRingHom, Polynomial.map_C, ← C_mul, hab]
  have hveq : ∀ i : ℕ, viPoly i (C a) = viPoly i (C (b : Ps)) := by
    intro i
    have h1 : (0 : WithTop ℤ) ≤ vi i (BtoF (u : Bring)) := (u : Bring).2 i
    have h2 : (0 : WithTop ℤ) ≤ vi i (BtoF ((u⁻¹ : Bringˣ) : Bring)) := ((u⁻¹ : Bringˣ) : Bring).2 i
    have hinv : BtoF ((u⁻¹ : Bringˣ) : Bring) = (BtoF (u : Bring))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]; change BtoF ((u⁻¹ * u : Bringˣ) : Bring) = 1; simp
    have hvu := vi_eq_of_ratio i (C_ne_zero.mpr ha0) (C_ne_zero.mpr hb0) hratio
    rw [hinv, vi_inv_of_eq i hvu] at h2
    rw [hvu] at h1
    have hi1 : (0 : ℤ) ≤ (viPoly i (C a) : ℤ) - (viPoly i (C (b : Ps)) : ℤ) := WithTop.coe_le_coe.mp h1
    have hi2 : (0 : ℤ) ≤ -((viPoly i (C a) : ℤ) - (viPoly i (C (b : Ps)) : ℤ)) := WithTop.coe_le_coe.mp h2
    omega
  have heq : a = (b : Ps) := ps_eq_of_forall_viPoly_C ha0 hb0 hveq
  rw [heq] at hab
  have hbK : algebraMap Ps Ks (b : Ps) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr hb0
  have hc1 : (uR : R0).coeff 0 = 1 := mul_right_cancel₀ hbK (by rw [hab, one_mul])
  have huR1 : (uR : R0) = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc1, C_1]
  exact Units.ext (Subtype.ext huR1)

/-! ### Localization of `B` at every prime ideal is a local PID (field or DVR), and `B` is Noetherian -/

section BuildAring

noncomputable local instance instAlgebraBF : Algebra Bring F := BtoF.toAlgebra

/-- Canonical embedding `B ⊆ F` makes `F` a fraction ring of `B`. -/
lemma isFractionRing_B_F : IsFractionRing Bring F where
  map_units s := isUnit_iff_ne_zero.mpr fun h =>
    nonZeroDivisors.ne_zero s.2 (BtoF_injective (by change BtoF s.1 = 0 at h; rwa [map_zero]))
  exists_of_eq h := ⟨1, by simp [BtoF_injective h]⟩
  surj x := by
    rcases F_exists_ratio x with ⟨G, H, hH, h⟩
    have hHB : pstToB H ∈ nonZeroDivisors Bring :=
      mem_nonZeroDivisors_of_ne_zero fun h0 =>
        hH (pstToR0_injective (by rw [map_zero]; exact congrArg Subtype.val h0))
    exact ⟨⟨pstToB G, ⟨pstToB H, hHB⟩⟩, h⟩

/-- The subring `LocSub p ⊆ F` corresponding to `Localization.AtPrime p` for a prime `p : Ideal Bring`. -/
noncomputable def LocSub (p : Ideal Bring) [p.IsPrime] : Subring F where
  carrier := {x : F | ∃ (a b : Bring), b ∉ p ∧ x * BtoF b = BtoF a}
  zero_mem' := ⟨0, 1, p.primeCompl.one_mem, by simp⟩
  one_mem' := ⟨1, 1, p.primeCompl.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, p.primeCompl.mul_mem hb₁ hb₂, ?_⟩
    simp only [map_add, map_mul]
    calc (x + y) * (BtoF b₁ * BtoF b₂)
        = (x * BtoF b₁) * BtoF b₂ + (y * BtoF b₂) * BtoF b₁ := by ring
      _ = BtoF a₁ * BtoF b₂ + BtoF a₂ * BtoF b₁ := by rw [h₁, h₂]
  mul_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, p.primeCompl.mul_mem hb₁ hb₂, ?_⟩
    simp only [map_mul]
    calc x * y * (BtoF b₁ * BtoF b₂) = (x * BtoF b₁) * (y * BtoF b₂) := by ring
      _ = BtoF a₁ * BtoF a₂ := by rw [h₁, h₂]
  neg_mem' := by
    rintro x ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by rw [map_neg, neg_mul, h]⟩

noncomputable def locAtPrimeEquivLocSub (p : Ideal Bring) [p.IsPrime] :
    Localization.AtPrime p ≃+* LocSub p := by
  have hb0 : ∀ b : p.primeCompl, BtoF b.1 ≠ 0 := fun b h =>
    b.2 (by have : b.1 = 0 := BtoF_injective (by simpa using h); rw [this]; exact p.zero_mem)
  let toSub : Bring →+* LocSub p :=
    { toFun := fun a => ⟨BtoF a, a, 1, p.primeCompl.one_mem, by simp⟩
      map_zero' := Subtype.ext (map_zero BtoF)
      map_one' := Subtype.ext (map_one BtoF)
      map_add' := fun a b => Subtype.ext (map_add BtoF a b)
      map_mul' := fun a b => Subtype.ext (map_mul BtoF a b) }
  have hunit : ∀ y : p.primeCompl, IsUnit (toSub y.1) := fun y =>
    ⟨⟨toSub y.1, ⟨(BtoF y.1)⁻¹, 1, y.1, y.2, by simp [inv_mul_cancel₀ (hb0 y)]⟩,
      Subtype.ext (mul_inv_cancel₀ (hb0 y)), Subtype.ext (inv_mul_cancel₀ (hb0 y))⟩, rfl⟩
  let φ : Localization.AtPrime p →+* LocSub p := IsLocalization.lift (M := p.primeCompl) (g := toSub) hunit
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro z hz
    rcases IsLocalization.mk'_surjective p.primeCompl z with ⟨⟨a, u⟩, rfl⟩
    have : (φ (IsLocalization.mk' (Localization.AtPrime p) a u)).1 * BtoF u.1 = BtoF a := by
      have hm : φ (IsLocalization.mk' (Localization.AtPrime p) a u) * toSub u.1 = toSub a := by
        rw [← IsLocalization.lift_eq (M := p.primeCompl) (S := Localization.AtPrime p) hunit u.1, ← map_mul,
          IsLocalization.mk'_spec (Localization.AtPrime p) a u]
        exact IsLocalization.lift_eq (M := p.primeCompl) (S := Localization.AtPrime p) hunit a
      exact congrArg Subtype.val hm
    rw [hz] at this; simp at this
    have ha0 : a = 0 := BtoF_injective (by simpa using this.symm)
    simp [ha0]
  · rintro ⟨x, a, b, hb, h⟩
    let bu : p.primeCompl := ⟨b, hb⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime p) a bu, Subtype.ext ?_⟩
    have hm : (φ (IsLocalization.mk' (Localization.AtPrime p) a bu)).1 * BtoF b = BtoF a := by
      have h1 : φ (IsLocalization.mk' (Localization.AtPrime p) a bu) * toSub b = toSub a := by
        change φ (IsLocalization.mk' (Localization.AtPrime p) a bu) * toSub bu.1 = toSub a
        rw [← IsLocalization.lift_eq (M := p.primeCompl) (S := Localization.AtPrime p) hunit bu.1, ← map_mul,
          IsLocalization.mk'_spec (Localization.AtPrime p) a bu]
        exact IsLocalization.lift_eq (M := p.primeCompl) (S := Localization.AtPrime p) hunit a
      exact congrArg Subtype.val h1
    exact mul_right_cancel₀ (hb0 ⟨b, hb⟩) (hm.trans h.symm)

/-- Case 1 (and 2a): if `qiB j ∉ p` for all `j : ℕ`, then `R0 ⊆ LocSub p`, hence `LocSub p` is a
localization of the PID `R0` and therefore a PID! -/
lemma R0_le_LocSub_of_forall_qiB {p : Ideal Bring} [p.IsPrime]
    (hq : ∀ j : ℕ, qiB j ∉ p) (f : R0) : algebraMap R0 F f ∈ LocSub p := by
  rcases R0_clear_denom f with ⟨G, d, hd, hfd⟩
  have hd_notMem : pstToB (C d) ∉ p := by
    have haux : ∀ (n : ℕ) (w : Ps), w ≠ 0 → w.natDegree = n → pstToB (C w) ∉ p := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hw hwn
        by_cases hu : IsUnit w
        · rw [ps_eq_one_of_isUnit hu]
          have h1B : pstToB (C 1) = 1 := Subtype.ext (by simp [pstToB])
          rw [h1B]; exact p.primeCompl.one_mem
        · rcases WfDvdMonoid.exists_irreducible_factor hu hw with ⟨q, hqi, a, rfl⟩
          have ha : a ≠ 0 := right_ne_zero_of_mul hw
          have hlt : a.natDegree < n := by
            rw [← hwn, Polynomial.natDegree_mul hqi.ne_zero ha]; have := hqi.natDegree_pos; omega
          rcases enumQ.surjective ⟨q, monic_of_irreducible_k2 hqi, hqi⟩ with ⟨j, hj⟩
          have hqj : q = Qseq j := (congrArg Subtype.val hj).symm
          have hmul : pstToB (C (q * a)) = qiB j * pstToB (C a) :=
            Subtype.ext (by simp [pstToB, qiB, hqj, map_mul])
          rw [hmul]; exact p.primeCompl.mul_mem (hq j) (ih a.natDegree hlt a ha rfl)
    exact haux d.natDegree d hd rfl
  refine ⟨pstToB G, pstToB (C d), hd_notMem, ?_⟩
  have := congrArg (algebraMap R0 F) hfd
  rw [map_mul, mul_comm] at this
  exact this

lemma isPIR_LocSub_of_forall_qiB {p : Ideal Bring} [p.IsPrime]
    (hq : ∀ j : ℕ, qiB j ∉ p) : IsPrincipalIdealRing (LocSub p) := by
  let toL : R0 →+* LocSub p :=
    { toFun := fun f => ⟨algebraMap R0 F f, R0_le_LocSub_of_forall_qiB hq f⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
  let S : Submonoid R0 := Submonoid.map Bring.subtype.toMonoidHom p.primeCompl
  let _ : Algebra R0 (LocSub p) := toL.toAlgebra
  have hloc : IsLocalization S (LocSub p) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, b, hb, rfl⟩
      have hb0 : BtoF b ≠ 0 := fun h =>
        hb (by have : b = 0 := BtoF_injective (by simpa using h); rw [this]; exact p.zero_mem)
      exact ⟨⟨toL b.1, ⟨(BtoF b)⁻¹, 1, b, hb, by simp [inv_mul_cancel₀ (hb0)]⟩,
        Subtype.ext (mul_inv_cancel₀ hb0), Subtype.ext (inv_mul_cancel₀ hb0)⟩, rfl⟩
    · rintro ⟨x, a, b, hb, h⟩
      exact ⟨⟨a.1, ⟨b.1, b, hb, rfl⟩⟩, Subtype.ext h⟩
    · intro f₁ f₂ heq
      have : f₁ = f₂ := IsFractionRing.injective R0 F (congrArg Subtype.val heq)
      exact ⟨1, by simp [this]⟩
  refine ⟨fun I => ?_⟩
  rcases Submodule.IsPrincipal.principal (Ideal.comap (algebraMap R0 (LocSub p)) I) with ⟨g, hg⟩
  refine ⟨algebraMap R0 (LocSub p) g, le_antisymm ?_ ?_⟩
  · intro x hx
    rcases @IsLocalization.mk'_surjective R0 _ S (LocSub p) _ _ hloc x with ⟨⟨a, s⟩, rfl⟩
    have ha : a ∈ Ideal.comap (algebraMap R0 (LocSub p)) I := by
      change algebraMap R0 (LocSub p) a ∈ I
      rw [← IsLocalization.mk'_spec' (LocSub p) a s]; exact I.mul_mem_left _ hx
    rw [hg, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨@IsLocalization.mk' R0 _ S (LocSub p) _ _ hloc c s, ?_⟩
    have h1 := @IsLocalization.mk'_spec' R0 _ S (LocSub p) _ _ hloc c s
    have h2 := @IsLocalization.mk'_spec' R0 _ S (LocSub p) _ _ hloc (g * c) s
    have hs0 : (toL s.1 : LocSub p).1 ≠ 0 := by
      rcases s.2 with ⟨b, hb, hbs⟩
      intro h0
      exact hb (by
        have hb0 : b = 0 := BtoF_injective (by rw [map_zero]; have hbs' : b.1 = s.1 := hbs; change algebraMap R0 F b.1 = 0; rw [hbs']; exact h0)
        rw [hb0]; exact p.zero_mem)
    apply Subtype.ext
    apply mul_left_cancel₀ hs0
    have hmul : (toL s.1 * (toL g * @IsLocalization.mk' R0 _ S (LocSub p) _ _ hloc c s)).1 =
        (toL (g * c)).1 := by
      have : toL s.1 * (toL g * @IsLocalization.mk' R0 _ S (LocSub p) _ _ hloc c s) =
          toL g * (toL s.1 * @IsLocalization.mk' R0 _ S (LocSub p) _ _ hloc c s) := by ring
      have h1' : toL s.1 * @IsLocalization.mk' R0 _ S (LocSub p) _ _ hloc c s = toL c := h1
      rw [this, h1', ← map_mul]
    exact (congrArg Subtype.val h2).trans hmul.symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : g ∈ Ideal.comap (algebraMap R0 (LocSub p)) I := by rw [hg]; exact Ideal.mem_span_singleton_self g
    exact this

/-- Subcase 2b: if `piB i ∈ p` and `ziB i ∉ p`, then `LocSub p = Ovi i` as subrings of `F`! -/
lemma LocSub_eq_Ovi {p : Ideal Bring} [p.IsPrime] (i : ℕ)
    (hpi : piB i ∈ p) (hzi : ziB i ∉ p) : LocSub p = Ovi i := by
  -- First note: for any `h ∈ 𝔽₂[t]` with `¬ Pseq i ∣ h`, `pstToB (h.map C) ∉ p`!
  have hpt_notMem : ∀ h : Polynomial k2, ¬ Pseq i ∣ h → pstToB (h.map C) ∉ p := by
    intro h hnd hmem
    have hcop : IsCoprime (Pseq i) h :=
      (irreducible_iff_prime.mp (Pseq_irr i)).coprime_iff_not_dvd.mpr hnd
    rcases hcop with ⟨u, v, huv⟩
    have h1 : pstToB (u.map C) * piB i + pstToB (v.map C) * pstToB (h.map C) = 1 :=
      Subtype.ext (by
        show pstToR0 (u.map C) * pstToR0 ((Pseq i).map C) + pstToR0 (v.map C) * pstToR0 (h.map C) = 1
        rw [← map_mul, ← map_mul, ← map_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
        rw [huv, Polynomial.map_one, map_one])
    have : (1 : Bring) ∈ p := h1 ▸ p.add_mem (p.mul_mem_left _ hpi) (p.mul_mem_left _ hmem)
    exact p.primeCompl.one_mem this
  -- Also `LocSub p ≤ Ovi i`: every `b ∉ p` has `vi i (BtoF b) = 0`?! Prove `Ovi i ≤ LocSub p` first!
  -- Key helper: for any nonzero `H ∈ 𝔽₂[s][t]` with `r = viPoly i H`, `pstToF H / (BtoF (piB i))^r`
  -- is a UNIT of `LocSub p`!
  have hpiF0 : BtoF (piB i) ≠ 0 := pstToF_ne_zero fun h =>
    (Pseq_irr i).ne_zero (Polynomial.map_injective C C_injective (by simpa using h))
  have hziF0 : BtoF (ziB i) ≠ 0 := fun h =>
    hzi (by rw [show ziB i = 0 from BtoF_injective (by simpa using h)]; exact p.zero_mem)
  have hpoly_unit : ∀ (H : Polynomial Ps), H ≠ 0 →
      ∃ (num den : Bring), num ∉ p ∧ den ∉ p ∧
        pstToF H * BtoF den = (BtoF (piB i)) ^ (viPoly i H) * BtoF num := by
    intro H hH
    set r := viPoly i H
    let K : ℕ := r + 1
    rcases exists_good_M i hH (2 * K) with ⟨M, hMK, hM⟩
    rcases hM M le_rfl with ⟨hev_ne, _, hvr⟩
    -- Expand `H = (evalS (sTrunc i M) H).map C + uM * H₁` where `uM = C X - (sTrunc i M).map C`!
    let sM := sTrunc i M
    let uM : Polynomial Ps := C X - sM.map C
    have hdecomp : ∃ H₁ : Polynomial Ps, H = (evalS sM H).map C + uM * H₁ := by
      have hdvd_c : ∀ c : Ps, uM ∣ C c - (c.comp sM).map C := fun c => by
        induction c using Polynomial.induction_on' with
        | add c₁ c₂ ih₁ ih₂ =>
          have : C (c₁ + c₂) - ((c₁ + c₂).comp sM).map C =
              (C c₁ - (c₁.comp sM).map C) + (C c₂ - (c₂.comp sM).map C) := by
            simp only [map_add, add_comp, Polynomial.map_add]; ring
          rw [this]; exact dvd_add ih₁ ih₂
        | monomial n b =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comp, pow_comp, X_comp, C_comp,
            Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
          have : C (C b) * C X ^ n - C (C b) * sM.map C ^ n =
              C (C b) * (C X ^ n - sM.map C ^ n) := by ring
          rw [this]
          exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (C X) (sM.map C) n) _
      have hdvd_all : ∀ Q : Polynomial Ps, uM ∣ Q - (evalS sM Q).map C := fun Q => by
        induction Q using Polynomial.induction_on' with
        | add G₁ G₂ ih₁ ih₂ =>
          have : G₁ + G₂ - (evalS sM (G₁ + G₂)).map C =
              (G₁ - (evalS sM G₁).map C) + (G₂ - (evalS sM G₂).map C) := by
            simp only [map_add, Polynomial.map_add]; ring
          rw [this]; exact dvd_add ih₁ ih₂
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, evalS_C, evalS_X,
            Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← sub_mul]
          exact dvd_mul_of_dvd_left (hdvd_c c) _
      rcases hdvd_all H with ⟨H₁, hH₁⟩
      exact ⟨H₁, eq_add_of_sub_eq' hH₁⟩
    rcases hdecomp with ⟨H₁, hH₁⟩
    -- Factor `evalS sM H = Pseq i ^ r * h₀` with `¬ Pseq i ∣ h₀`.
    rcases pVal_spec hev_ne with ⟨hd_r, hnd_r1⟩
    rw [← hvr] at hd_r hnd_r1
    rcases hd_r with ⟨h₀, hh₀⟩
    have hnd_h₀ : ¬ Pseq i ∣ h₀ := fun hd =>
      hnd_r1 (by rw [hh₀, pow_succ]; exact mul_dvd_mul_left _ hd)
    -- Build `w := uM / Q_i(s)^K ∈ B`!
    let wR0 : R0 := C (algebraMap Ps Ks (Qseq i) ^ K)⁻¹ * pstToR0 uM
    have hqK_mul_w : (qiB i).1 ^ K * wR0 = pstToR0 uM := by
      have hQ0 : algebraMap Ps Ks (Qseq i) ^ K ≠ 0 :=
        pow_ne_zero K ((map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr i).ne_zero)
      have hc : (qiB i).1 ^ K = C (algebraMap Ps Ks (Qseq i) ^ K) := by
        simp [qiB, pstToB, pstToR0, C_pow]
      rw [hc]; simp only [wR0, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]
    have hw_mem : wR0 ∈ Bring := by
      intro j
      have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqK_mul_w
      rw [map_mul, vi_mul, map_pow, vi_pow] at hv
      change K • vi j (BtoF (qiB i)) + vi j (algebraMap R0 F wR0) = vi j (pstToF uM) at hv
      by_cases hji : j = i
      · subst hji
        have huM0 : uM ≠ 0 := fun h => by
          have := congrArg (fun q : Polynomial Ps => (q.coeff 0).coeff 1) (sub_eq_zero.mp h)
          simp at this
        have hge : 2 * K ≤ viPoly j uM := by
          have h1 : 2 + (M + 1).factorial ≤ viPoly j uM := viPoly_sub_sTrunc_ge j M
          have h2 : 2 * K ≤ (M + 1).factorial :=
            le_trans (le_trans hMK (Nat.le_succ M)) (Nat.self_le_factorial (M + 1))
          omega
        rw [vi_qiB_same, vi_pstToF j huM0] at hv
        cases hvw : vi j (algebraMap R0 F wR0) with
        | top => exact le_top
        | coe z =>
          rw [hvw] at hv
          have hns : K • (2 : WithTop ℤ) = (((2 * K : ℕ) : ℤ) : WithTop ℤ) := by
            induction K with
            | zero => rfl
            | succ k ih =>
              rw [succ_nsmul, ih]
              change (((2 * k : ℕ) : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) = _
              rw [← WithTop.coe_add]; congr 1
          rw [hns, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
          have hgeZ : (2 * (K : ℤ)) ≤ (viPoly j uM : ℤ) := by exact_mod_cast hge
          have hvZ : 2 * (K : ℤ) + z = (viPoly j uM : ℤ) := by exact_mod_cast hv
          exact WithTop.coe_le_coe.mpr (by omega)
      · rw [vi_qiB_ne hji, smul_zero, zero_add] at hv
        rw [hv]; exact (pstToB uM).2 j
    let wB : Bring := ⟨wR0, hw_mem⟩
    -- Notice `uM * z_i^K = (q_i^K * wB) * z_i^K = (q_i * z_i)^K * wB = p_i^{2K} * wB = p_i^r * (p_i^{2K - r} * wB)`!
    have h2Kr : r + 1 ≤ 2 * K := by omega
    let den : Bring := ziB i ^ K
    let num : Bring := pstToB (h₀.map C) * ziB i ^ K +
        piB i ^ (2 * K - r) * wB * pstToB H₁
    have hden : den ∉ p := p.primeCompl.pow_mem hzi K
    have hnum : num ∉ p := by
      have h1 : pstToB (h₀.map C) * ziB i ^ K ∉ p :=
        p.primeCompl.mul_mem (hpt_notMem h₀ hnd_h₀) hden
      have h2 : piB i ^ (2 * K - r) * wB * pstToB H₁ ∈ p :=
        p.mul_mem_right _ (p.mul_mem_right _ (by obtain ⟨t, ht⟩ : ∃ t, 2 * K - r = t + 1 := ⟨2 * K - r - 1, by omega⟩; rw [ht, pow_succ]; exact p.mul_mem_left _ hpi))
      intro hmem
      have : pstToB (h₀.map C) * ziB i ^ K = num - piB i ^ (2 * K - r) * wB * pstToB H₁ := by
        simp [num]
      exact h1 (this ▸ p.sub_mem hmem h2)
    refine ⟨num, den, hnum, hden, ?_⟩
    -- Pure algebraic identity in `R0` (then apply `algebraMap R0 F`)!
    show algebraMap R0 F (pstToR0 H) * algebraMap R0 F den.1 =
      algebraMap R0 F (piB i).1 ^ r * algebraMap R0 F num.1
    rw [← map_pow, ← map_mul, ← map_mul]
    apply congrArg (algebraMap R0 F)
    have huM_zi : pstToR0 uM * (ziB i).1 ^ K = (piB i).1 ^ r * ((piB i).1 ^ (2 * K - r) * wR0) := by
      calc pstToR0 uM * (ziB i).1 ^ K
          = (qiB i).1 ^ K * wR0 * (ziB i).1 ^ K := by rw [hqK_mul_w]
        _ = ((qiB i).1 * (ziB i).1) ^ K * wR0 := by ring
        _ = ((piB i).1 ^ 2) ^ K * wR0 := by
            have hqz : (qiB i).1 * (ziB i).1 = (piB i).1 ^ 2 := qi_mul_ziR0 i
            rw [hqz]
        _ = (piB i).1 ^ (2 * K) * wR0 := by rw [← pow_mul]
        _ = (piB i).1 ^ (r + (2 * K - r)) * wR0 := by congr 2; omega
        _ = (piB i).1 ^ r * ((piB i).1 ^ (2 * K - r) * wR0) := by rw [pow_add, mul_assoc]
    have hev_eq : pstToR0 ((evalS sM H).map C) = (piB i).1 ^ r * pstToR0 (h₀.map C) := by
      rw [hh₀, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]; rfl
    rw [hH₁, map_add, map_mul, hev_eq]
    calc ((piB i).1 ^ r * pstToR0 (h₀.map C) + pstToR0 uM * pstToR0 H₁) * (ziB i).1 ^ K
        = (piB i).1 ^ r * (pstToR0 (h₀.map C) * (ziB i).1 ^ K) +
            (pstToR0 uM * (ziB i).1 ^ K) * pstToR0 H₁ := by ring
      _ = (piB i).1 ^ r * num.1 := by
          have hnv : num.1 = pstToR0 (h₀.map C) * (ziB i).1 ^ K +
              (piB i).1 ^ (2 * K - r) * wR0 * pstToR0 H₁ := by
            simp only [num, AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
            rfl
          rw [huM_zi, hnv]; ring
  -- Deduce `Ovi i = LocSub p` immediately!
  have hle : Ovi i ≤ LocSub p := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    rcases F_exists_ratio x with ⟨G, H, hH, hxeq⟩
    have hG : G ≠ 0 := fun h0 => by rw [h0, map_zero] at hxeq; exact mul_ne_zero hx0 (pstToF_ne_zero hH) hxeq
    have hge : viPoly i H ≤ viPoly i G := by
      have hv := vi_eq_of_ratio i hG hH hxeq
      have h0 : (0 : WithTop ℤ) ≤ vi i x := hx
      rw [hv] at h0
      have h0' : (0 : ℤ) ≤ (viPoly i G : ℤ) - (viPoly i H : ℤ) := WithTop.coe_le_coe.mp h0
      omega
    rcases hpoly_unit G hG with ⟨nG, dG, _, hdG, hGeq⟩
    rcases hpoly_unit H hH with ⟨nH, dH, hnH, hdH, hHeq⟩
    refine ⟨piB i ^ (viPoly i G - viPoly i H) * nG * dH, dG * nH,
      p.primeCompl.mul_mem hdG hnH, ?_⟩
    apply mul_right_cancel₀ (mul_ne_zero (pstToF_ne_zero hH) (pow_ne_zero (viPoly i H) hpiF0))
    have hpow : BtoF (piB i) ^ viPoly i G =
        BtoF (piB i) ^ viPoly i H * BtoF (piB i) ^ (viPoly i G - viPoly i H) := by
      rw [← pow_add]; congr 1; omega
    have hdH0 : BtoF dH ≠ 0 := fun h =>
      hdH (by rw [show dH = 0 from BtoF_injective (by simpa using h)]; exact p.zero_mem)
    have hmul_eq : ∀ (x' dG' nH' fH pH pG pD nG' dH' fG : F),
        x' * fH = fG → fG * dG' = pG * nG' → fH * dH' = pH * nH' → pG = pH * pD →
        x' * (dG' * nH') * (fH * pH) = pD * nG' * dH' * (fH * pH) := by
      intro x' dG' nH' fH pH pG pD nG' dH' fG e1 e2 e3 e4
      calc x' * (dG' * nH') * (fH * pH) = (x' * fH * dG') * (pH * nH') := by ring
        _ = (pG * nG') * (fH * dH') := by rw [e1, e2, ← e3]
        _ = pD * nG' * dH' * (fH * pH) := by rw [e4]; ring
    simp only [map_mul, map_pow]
    rw [hmul_eq x (BtoF dG) (BtoF nH) (pstToF H) (BtoF (piB i) ^ viPoly i H)
      (BtoF (piB i) ^ viPoly i G) (BtoF (piB i) ^ (viPoly i G - viPoly i H))
      (BtoF nG) (BtoF dH) (pstToF G) hxeq hGeq hHeq hpow]
  refine le_antisymm ?_ hle
  rintro x ⟨a, b, hb, h⟩
  by_contra hneg
  have hlt : vi i x < 0 := lt_of_not_ge (by simpa [Ovi] using hneg)
  have hx0 : x ≠ 0 := fun h0 => by simp [h0, vi_zero] at hlt
  have hinv_pos : (1 : WithTop ℤ) ≤ vi i x⁻¹ := by
    cases hv : vi i x with
    | top => rw [hv] at hlt; simp at hlt
    | coe z =>
      rw [vi_inv_of_eq i hv]
      have hz : z < 0 := WithTop.coe_lt_coe.mp (hv ▸ hlt)
      exact WithTop.coe_le_coe.mpr (by omega)
  have hy_mem : x⁻¹ * (BtoF (piB i))⁻¹ ∈ Ovi i := by
    show (0 : WithTop ℤ) ≤ vi i (x⁻¹ * (BtoF (piB i))⁻¹)
    rw [vi_mul, vi_inv_of_eq i (vi_piB_same i)]
    cases hvi : vi i x⁻¹ with
    | top => exact le_top
    | coe w =>
      rw [hvi] at hinv_pos
      have hw : 1 ≤ w := WithTop.coe_le_coe.mp hinv_pos
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
  rcases hle hy_mem with ⟨c, d, hd, hcd⟩
  -- `x⁻¹ * piB⁻¹ = c / d` and `x = a / b` gives `b * d = a * c * piB ∈ p`, contradicting `b ∉ p, d ∉ p`!
  have hbd : b * d = a * c * piB i := BtoF_injective (by
    simp only [map_mul]
    have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have h2 : (BtoF (piB i))⁻¹ * BtoF (piB i) = 1 := inv_mul_cancel₀ hpiF0
    calc BtoF b * BtoF d
        = (x * x⁻¹) * ((BtoF (piB i))⁻¹ * BtoF (piB i)) * (BtoF b * BtoF d) := by rw [h1, h2]; ring
      _ = (x * BtoF b) * (x⁻¹ * (BtoF (piB i))⁻¹ * BtoF d) * BtoF (piB i) := by ring
      _ = BtoF a * BtoF c * BtoF (piB i) := by rw [h, hcd])
  exact p.primeCompl.mul_mem hb hd (hbd ▸ p.mul_mem_left _ hpi)

/-- Main local structure theorem: for EVERY prime ideal `p` of `B`, `LocSub p` is a PID (and hence
`Localization.AtPrime p` is a regular local PID)! -/
lemma isPIR_LocSub (p : Ideal Bring) [hp : p.IsPrime] : IsPrincipalIdealRing (LocSub p) := by
  by_cases hP : ∃ i : ℕ, piB i ∈ p
  · rcases hP with ⟨i, hpi⟩
    have hPne : ∀ j : ℕ, j ≠ i → piB j ∉ p := fun j hji hpj => by
      rcases Pseq_coprime_of_ne hji with ⟨u, v, huv⟩
      have h1 : pstToB (u.map C) * piB j + pstToB (v.map C) * piB i = 1 :=
        Subtype.ext (by
          show pstToR0 (u.map C) * pstToR0 ((Pseq j).map C) + pstToR0 (v.map C) * pstToR0 ((Pseq i).map C) = 1
          rw [← map_mul, ← map_mul, ← map_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
          rw [huv, Polynomial.map_one, map_one])
      exact p.primeCompl.one_mem (h1 ▸ p.add_mem (p.mul_mem_left _ hpj) (p.mul_mem_left _ hpi))
    have hQne : ∀ j : ℕ, j ≠ i → qiB j ∉ p := fun j hji hqj =>
      hPne j hji (hp.mem_of_pow_mem 2 (qiB_mul_ziB j ▸ p.mul_mem_right (ziB j) hqj))
    by_cases hqi : qiB i ∉ p
    · exact isPIR_LocSub_of_forall_qiB fun j => if hji : j = i then hji ▸ hqi else hQne j hji
    · push Not at hqi
      by_cases hzi : ziB i ∉ p
      · rw [LocSub_eq_Ovi i hpi hzi]; infer_instance
      · -- Wait: what if BOTH `qiB i ∈ p` AND `ziB i ∈ p`?! IMPOSSIBLE!!
        -- Look at `Q_i(s) = P_i^3 c₀ + Q_i'(a_i) (s - a_i) + (s - a_i)^2 R`, divide by `Q_i(s)`:
        -- `e_i := (s - a_i) / Q_i(s) ∈ B` has `1 = P_i c₀ z_i + Q_i'(a_i) e_i + (s - a_i) e_i R`!
        -- Since `s - a_i = e_i * Q_i(s) ∈ p` and `z_i ∈ p`, `Q_i'(a_i) e_i ≡ 1 (mod p)` while
        -- `e_i^2 * Q_i(s)` wait: `sTrunc i 0 - a_i = P_i^2`, so `u₀ = s - sTrunc i 0` has
        -- `w₀ = u₀ / Q_i(s) ∈ B`, and `s - a_i = u₀ + P_i^2 = Q_i(s) * (w₀ + z_i)`, so
        -- `e_i = w₀ + z_i ∈ B`, and `Q_i(s) = Q_i(a_i) + Q_i'(a_i)(u₀ + P_i^2) + (u₀ + P_i^2)^2 R`
        -- gives `1 = P_i c₀ z_i + Q_i'(a_i)(w₀ + z_i) + (u₀ + P_i^2)(w₀ + z_i) R`!
        -- Here `v_i(w₀) ≥ 1`, so `w₀^2 / z_i` ... wait: `v_i(u₀) = 2 + 1! = 3`, so
        -- `u₀^2 / Q_i(s)^3 ∈ B`, and `w₀^2 = (u₀^2 / Q_i(s)^3) * Q_i(s) ∈ p`, so `w₀ ∈ p`!!
        -- THEREFORE `w₀ + z_i ∈ p`, SO `1 ∈ p`!! CONTRADICTION!!
        push Not at hzi
        exfalso
        let u₀ : Polynomial Ps := C X - (sTrunc i 0).map C
        let w₀R : R0 := C (algebraMap Ps Ks (Qseq i))⁻¹ * pstToR0 u₀
        have hqw₀ : (qiB i).1 * w₀R = pstToR0 u₀ := by
          have hQ0 : algebraMap Ps Ks (Qseq i) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr i).ne_zero
          have hc : (qiB i).1 = C (algebraMap Ps Ks (Qseq i)) := by simp [qiB, pstToB, pstToR0]
          rw [hc]; simp only [w₀R, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]
        have hu₀_ne : u₀ ≠ 0 := fun h => by
          have := congrArg (fun q : Polynomial Ps => (q.coeff 0).coeff 1) (sub_eq_zero.mp h)
          simp at this
        have hvu₀ : (3 : WithTop ℤ) ≤ vi i (pstToF u₀) := by
          rw [vi_pstToF i hu₀_ne]
          exact WithTop.coe_le_coe.mpr (by exact_mod_cast viPoly_sub_sTrunc_ge i 0)
        have hvw₀ : (1 : WithTop ℤ) ≤ vi i (algebraMap R0 F w₀R) := by
          have hv := congrArg (fun x : R0 => vi i (algebraMap R0 F x)) hqw₀
          rw [map_mul, vi_mul] at hv
          change vi i (BtoF (qiB i)) + vi i (algebraMap R0 F w₀R) = vi i (pstToF u₀) at hv
          rw [vi_qiB_same] at hv
          cases h1 : vi i (algebraMap R0 F w₀R) with
          | top => exact le_top
          | coe z =>
            rw [h1] at hv; change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = _ at hv; rw [← WithTop.coe_add] at hv
            rw [← hv] at hvu₀
            exact WithTop.coe_le_coe.mpr (by have h3 : (3 : ℤ) ≤ 2 + z := WithTop.coe_le_coe.mp hvu₀; omega)
        have hw₀_mem : w₀R ∈ Bring := fun j => by
          by_cases hji : j = i
          · subst hji; exact le_trans (show ((0 : ℤ) : WithTop ℤ) ≤ ((1 : ℤ) : WithTop ℤ) from WithTop.coe_le_coe.mpr (by omega)) hvw₀
          · have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqw₀
            rw [map_mul, vi_mul] at hv
            change vi j (BtoF (qiB i)) + vi j (algebraMap R0 F w₀R) = vi j (pstToF u₀) at hv
            rw [vi_qiB_ne hji, zero_add] at hv
            rw [hv]; exact (pstToB u₀).2 j
        let w₀B : Bring := ⟨w₀R, hw₀_mem⟩
        -- `w₀B ^ 2 = qiB i * yB` where `yR = Q_i(s)⁻³ * u₀² ∈ B` (since `2 * 3 - 6 = 0`)!
        let yR : R0 := C (algebraMap Ps Ks (Qseq i) ^ 3)⁻¹ * pstToR0 (u₀ ^ 2)
        have hqy : (qiB i).1 * yR = w₀R ^ 2 := by
          have hQ0 : algebraMap Ps Ks (Qseq i) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr i).ne_zero
          have hc : (qiB i).1 = C (algebraMap Ps Ks (Qseq i)) := by simp [qiB, pstToB, pstToR0]
          simp only [yR, w₀R, hc, map_pow]
          have : C (algebraMap Ps Ks (Qseq i)) * C ((algebraMap Ps Ks (Qseq i) ^ 3)⁻¹) =
              C ((algebraMap Ps Ks (Qseq i))⁻¹) ^ 2 := by
            rw [← C_mul, ← C_pow]; congr 1; have : ∀ z : Ks, z ≠ 0 → z * (z ^ 3)⁻¹ = z⁻¹ ^ 2 := fun z hz => by field_simp [hz]
            exact this _ hQ0
          rw [← mul_assoc, this]; ring
        have hy_mem : yR ∈ Bring := fun j => by
          have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqy
          rw [map_mul, vi_mul, map_pow, vi_pow] at hv
          change vi j (BtoF (qiB i)) + vi j (algebraMap R0 F yR) =
            2 • vi j (algebraMap R0 F w₀R) at hv
          by_cases hji : j = i
          · subst hji; rw [vi_qiB_same] at hv
            cases h1 : vi j (algebraMap R0 F yR) with
            | top => exact le_top
            | coe z =>
              cases h2 : vi j (algebraMap R0 F w₀R) with
              | top => rw [h1, h2, two_nsmul] at hv; simp at hv
              | coe w =>
                rw [h2] at hvw₀; have hw1 : 1 ≤ w := WithTop.coe_le_coe.mp hvw₀
                rw [h1, h2] at hv
                rw [two_nsmul] at hv
                change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = (w : WithTop ℤ) + (w : WithTop ℤ) at hv
                rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
                exact WithTop.coe_le_coe.mpr (by omega)
          · rw [vi_qiB_ne hji, zero_add, ← vi_pow, ← map_pow] at hv
            rw [hv]; exact (pow_mem w₀B.2 2) j
        have hw₀_p : w₀B ∈ p := hp.mem_of_pow_mem 2
          (show w₀B ^ 2 ∈ p from (Subtype.ext hqy : qiB i * ⟨yR, hy_mem⟩ = w₀B ^ 2) ▸
            p.mul_mem_right _ hqi)
        -- Now `eB = w₀B + ziB i ∈ p` satisfies `qiB i * eB = C X - (aseq i).map C`!
        let eB : Bring := w₀B + ziB i
        have heB_p : eB ∈ p := p.add_mem hw₀_p hzi
        have hqe : (qiB i).1 * eB.1 = pstToR0 (C X - (aseq i).map C) := by
          change (qiB i).1 * (w₀R + (ziB i).1) = _
          rw [mul_add, hqw₀]; change _ + (qiB i).1 * ziR0 i = _; rw [qi_mul_ziR0]
          have hs0 : sTrunc i 0 = aseq i + Pseq i ^ 2 := by
            simp [sTrunc, betaTrunc, one_comp]
          change pstToR0 u₀ + pstToR0 ((Pseq i).map C) ^ 2 = pstToR0 (C X - (aseq i).map C)
          rw [← map_pow, ← map_add]; congr 1
          simp only [u₀, hs0, Polynomial.map_add, Polynomial.map_pow]; ring
        -- Expand `C (Qseq i) = ((Qseq i).comp (aseq i)).map C + (C X - (aseq i).map C) * R`!
        have hQtay : ∃ R : Polynomial Ps,
            C (Qseq i) - ((Qseq i).comp (aseq i)).map C =
              (C X - (aseq i).map C) * R := by
          have : ∀ q : Ps, C X - (aseq i).map C ∣ C q - (q.comp (aseq i)).map C := fun q => by
            induction q using Polynomial.induction_on' with
            | add q₁ q₂ ih₁ ih₂ =>
              have : C (q₁ + q₂) - ((q₁ + q₂).comp (aseq i)).map C =
                  (C q₁ - (q₁.comp (aseq i)).map C) + (C q₂ - (q₂.comp (aseq i)).map C) := by
                simp only [map_add, add_comp, Polynomial.map_add]; ring
              rw [this]; exact dvd_add ih₁ ih₂
            | monomial n b =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comp, pow_comp, X_comp, C_comp,
                Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
              have : C (C b) * C X ^ n - C (C b) * (aseq i).map C ^ n =
                  C (C b) * (C X ^ n - (aseq i).map C ^ n) := by ring
              rw [this]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _
          exact this (Qseq i)
        rcases hQtay with ⟨R, hR⟩
        rcases Pseq_Qa i with ⟨c₀, hc₀⟩
        -- Divide `C (Qseq i) = P_i^3 * c₀ + (C X - a_i) * R` by `qiB i` -> `1 = piB * c₀ * ziB + eB * R ∈ p`!!
        have hone : (1 : Bring) = piB i * pstToB (c₀.map C) * ziB i + eB * pstToB R := by
          apply Subtype.ext
          apply mul_left_cancel₀ (show (qiB i).1 ≠ 0 from fun h => qiB_ne_zero i (Subtype.ext h))
          change (qiB i).1 * 1 =
            (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * (ziB i).1 + eB.1 * pstToR0 R)
          calc (qiB i).1 * 1 = pstToR0 (C (Qseq i)) := mul_one _
            _ = pstToR0 (((Qseq i).comp (aseq i)).map C + (C X - (aseq i).map C) * R) := by
                congr 1; exact eq_add_of_sub_eq' hR
            _ = (piB i).1 ^ 2 * ((piB i).1 * pstToR0 (c₀.map C)) +
                  pstToR0 (C X - (aseq i).map C) * pstToR0 R := by
                rw [hc₀, map_add, map_mul, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
                change (piB i).1 ^ 3 * _ + _ = _; ring
            _ = (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * (ziB i).1 + eB.1 * pstToR0 R) := by
                change _ = (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * ziR0 i + eB.1 * pstToR0 R); rw [show (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * ziR0 i + eB.1 * pstToR0 R) = ((qiB i).1 * ziR0 i) * ((piB i).1 * pstToR0 (c₀.map C)) + ((qiB i).1 * eB.1) * pstToR0 R by ring, qi_mul_ziR0, hqe]
        exact p.primeCompl.one_mem (hone ▸ p.add_mem (p.mul_mem_left _ hzi) (p.mul_mem_right _ heB_p))
  · push Not at hP
    have hq : ∀ j : ℕ, qiB j ∉ p := fun j hqj =>
      hP j (hp.mem_of_pow_mem 2 (qiB_mul_ziB j ▸ p.mul_mem_right (ziB j) hqj))
    exact isPIR_LocSub_of_forall_qiB hq

/-- Every localization of `B` at a prime ideal is a PID! -/
instance instPIRLocAtPrimeB (p : Ideal Bring) [p.IsPrime] :
    IsPrincipalIdealRing (Localization.AtPrime p) := by
  have : IsPrincipalIdealRing (LocSub p) := isPIR_LocSub p
  exact IsPrincipalIdealRing.of_surjective (locAtPrimeEquivLocSub p).symm.toRingHom
    (locAtPrimeEquivLocSub p).symm.surjective

/-- Every nonzero prime ideal of `B` is maximal (`Ring.DimensionLEOne Bring`). -/
lemma ringKrullDim_LocSub_le_one (p : Ideal Bring) [p.IsPrime] :
    ∀ q : Ideal Bring, q.IsPrime → q ≠ ⊥ → q ≤ p → q = p := by
  intro q hq hq0 hqp
  -- Pull back along `Localization.AtPrime p`, which is a PID and domain (hence `DimensionLEOne`)!
  have : IsDomain (Localization.AtPrime p) :=
    (locAtPrimeEquivLocSub p).toMulEquiv.isDomain (LocSub p)
  let qL : Ideal (Localization.AtPrime p) := Ideal.map (algebraMap Bring (Localization.AtPrime p)) q
  let pL : Ideal (Localization.AtPrime p) := Ideal.map (algebraMap Bring (Localization.AtPrime p)) p
  have hdisj_q : Disjoint (p.primeCompl : Set Bring) (q : Set Bring) :=
    Set.disjoint_left.mpr fun _ hxp hxq => hxp (hqp hxq)
  have hdisj_p : Disjoint (p.primeCompl : Set Bring) (p : Set Bring) :=
    Set.disjoint_left.mpr fun _ hxp hxp' => hxp hxp'
  have hqLp : qL.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ q hq hdisj_q
  have hpLp : pL.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ p ‹_› hdisj_p
  have hqL0 : qL ≠ ⊥ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hq0 with ⟨x, hxq, hx0⟩
    intro hbot
    have hmem : algebraMap Bring (Localization.AtPrime p) x ∈ qL := Ideal.mem_map_of_mem _ hxq
    rw [hbot, Ideal.mem_bot] at hmem
    rcases (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp hmem with ⟨s, hs⟩
    exact hx0 ((mul_eq_zero.mp hs).resolve_left (fun hs0 => s.2 (hs0 ▸ p.zero_mem)))
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime p)
      (M := p.primeCompl)
      (fun s (hs : s ∉ p) => mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ p.zero_mem))
  have hqL_max : qL.IsMaximal := Ideal.isMaximal_def.mpr ⟨hqLp.ne_top, fun J hqJ => by
    rcases Submodule.IsPrincipal.principal qL with ⟨a, ha⟩
    rcases Submodule.IsPrincipal.principal J with ⟨b, hb⟩
    have ha0 : a ≠ 0 := fun h => hqL0 (by simp [ha, h])
    have hab : a ∈ J := (le_of_lt hqJ) (by rw [ha]; exact Ideal.subset_span rfl)
    rw [hb, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hab
    rcases hab with ⟨c, rfl⟩
    have hbc : b * c ∈ qL := by rw [ha]; exact Ideal.subset_span rfl
    rcases hqLp.mem_or_mem hbc with hbQ | hcQ
    · exact False.elim ((ne_of_lt hqJ) (le_antisymm (le_of_lt hqJ)
        (by rw [hb, Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hbQ)))
    · rw [ha, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hcQ
      rcases hcQ with ⟨d, hd⟩
      have h1 : b * c * (d * b - 1) = 0 := by
        calc b * c * (d * b - 1) = b * (b * c * d) - b * c := by ring
          _ = b * c - b * c := by rw [← hd]
          _ = 0 := sub_self _
      have hdb : d * b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha0)
      rw [Ideal.eq_top_iff_one, hb, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
      exact ⟨d, by rw [mul_comm, hdb]⟩⟩
  have hqLpL : qL = pL := hqL_max.eq_of_le hpLp.ne_top (Ideal.map_mono hqp)
  have h1 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) hq hdisj_q
  have h2 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) ‹p.IsPrime› hdisj_p
  change Ideal.comap _ qL = q at h1; change Ideal.comap _ pL = p at h2
  exact h1.symm.trans ((congrArg (Ideal.comap (algebraMap Bring (Localization.AtPrime p))) hqLpL).trans h2)

/-- Finite character of maximal ideals of `B`: every nonzero `b ∈ B` lies in finitely many maximal
ideals of `B`! -/
lemma finite_maximal_ideals_of_mem {b : Bring} (hb : b ≠ 0) :
    {m : Ideal Bring | m.IsMaximal ∧ b ∈ m}.Finite := by
  -- Classify each maximal ideal `m` containing `b` into:
  -- `T₁`: `∀ j, qiB j ∉ m`, so `m = (m R0) ∩ B` for a prime `m R0` of the PID `R0` containing `b.1`!
  -- `T₂`: `∃ i, qiB i ∈ m`, in which case `piB i ∈ m` and `ziB i ∉ m`, so `LocSub m = Ovi i`,
  --       so `m = {x ∈ B | 0 < vi i (BtoF x)}` AND `0 < vi i (BtoF b)`!
  let T₁ : Set (Ideal Bring) :=
    {m | m.IsMaximal ∧ b ∈ m ∧ ∀ j : ℕ, qiB j ∉ m}
  let T₂ : Set (Ideal Bring) :=
    {m | m.IsMaximal ∧ b ∈ m ∧ ∃ i : ℕ, qiB i ∈ m}
  have hT₁ : T₁.Finite := by
    -- Inject `T₁` into `{r : Associated.Quot R0 | r prime ∧ r ∣ b.1}` = normalizedFactors of `b.1`!
    have hb1 : b.1 ≠ 0 := fun h => hb (Subtype.ext h)
    let factors : Finset R0 := (UniqueFactorizationMonoid.normalizedFactors b.1).toFinset
    have hmap : ∀ m : T₁, ∃ f ∈ factors, m.1 = Ideal.comap Bring.subtype (Ideal.span {f}) := by
      rintro ⟨m, hm_max, hbm, hqm⟩
      have : m.IsPrime := hm_max.isPrime
      let mR : Ideal R0 := Ideal.map Bring.subtype m
      -- Show `mR ≠ ⊤`: map `R0` into `LocSub m` and observe `mR` lands in non-units!
      have hmR_ne_top : mR ≠ ⊤ := by
        intro htop
        have h1mR : (1 : R0) ∈ mR := htop ▸ Submodule.mem_top
        -- Simpler: define the ideal `{f ∈ R0 | algebraMap R0 F f ∈ nonunits (LocSub m)}`!
        let J : Ideal R0 :=
          { carrier := {f : R0 | ∃ (a c : Bring), a ∈ m ∧ c ∉ m ∧ algebraMap R0 F f * BtoF c = BtoF a}
            zero_mem' := ⟨0, 1, m.zero_mem, m.primeCompl.one_mem, by simp⟩
            add_mem' := by
              rintro f₁ f₂ ⟨a₁, c₁, ha₁, hc₁, h₁⟩ ⟨a₂, c₂, ha₂, hc₂, h₂⟩
              refine ⟨a₁ * c₂ + a₂ * c₁, c₁ * c₂,
                m.add_mem (m.mul_mem_right _ ha₁) (m.mul_mem_right _ ha₂),
                m.primeCompl.mul_mem hc₁ hc₂, ?_⟩
              simp only [map_add, map_mul]
              calc (algebraMap R0 F f₁ + algebraMap R0 F f₂) * (BtoF c₁ * BtoF c₂)
                  = (algebraMap R0 F f₁ * BtoF c₁) * BtoF c₂ +
                      (algebraMap R0 F f₂ * BtoF c₂) * BtoF c₁ := by ring
                _ = BtoF a₁ * BtoF c₂ + BtoF a₂ * BtoF c₁ := by rw [h₁, h₂]
            smul_mem' := by
              rintro r f ⟨a, c, ha, hc, h⟩
              rcases R0_le_LocSub_of_forall_qiB hqm r with ⟨ar, cr, hcr, hr⟩
              refine ⟨ar * a, cr * c, m.mul_mem_left _ ha, m.primeCompl.mul_mem hcr hc, ?_⟩
              simp only [smul_eq_mul, map_mul]
              calc algebraMap R0 F r * algebraMap R0 F f * (BtoF cr * BtoF c)
                  = (algebraMap R0 F r * BtoF cr) * (algebraMap R0 F f * BtoF c) := by ring
                _ = BtoF ar * BtoF a := by rw [hr, h] }
        have hleJ : mR ≤ J := Ideal.map_le_iff_le_comap.mpr fun a ha =>
          ⟨a, 1, ha, m.primeCompl.one_mem, by simp; rfl⟩
        rcases hleJ h1mR with ⟨a, c, ha, hc, hac⟩
        simp only [map_one, one_mul] at hac
        exact hc (BtoF_injective hac.symm ▸ ha)
      rcases Ideal.exists_le_maximal mR hmR_ne_top with ⟨MR, hMR_max, hmR_le⟩
      rcases (Submodule.IsPrincipal.principal MR) with ⟨g, hg⟩
      have hg' : MR = Ideal.span ({g} : Set R0) := hg
      have hg0 : g ≠ 0 := fun h0 => by
        have : b.1 ∈ MR := hmR_le (Ideal.mem_map_of_mem Bring.subtype hbm)
        rw [hg', h0, Ideal.span_singleton_zero, Ideal.mem_bot] at this; exact hb1 this
      have hg_prime : Prime g :=
        (Ideal.span_singleton_prime hg0).mp (hg' ▸ hMR_max.isPrime)
      have hgb : g ∣ b.1 :=
        Ideal.mem_span_singleton.mp (hg' ▸ hmR_le (Ideal.mem_map_of_mem Bring.subtype hbm))
      rcases (UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb1 hg_prime.irreducible hgb)
        with ⟨f, hf_nf, hassoc⟩
      have hf_mem : f ∈ factors := Multiset.mem_toFinset.mpr hf_nf
      have hspan : Ideal.span ({f} : Set R0) = MR := by
        rw [hg']; exact Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm
      have hcomap_ne_top : Ideal.comap Bring.subtype MR ≠ ⊤ := fun ht =>
        hMR_max.ne_top ((Ideal.eq_top_iff_one MR).mpr ((by have h1 : (1 : Bring) ∈ _ := ht ▸ Submodule.mem_top; exact h1)))
      have hm_le : m ≤ Ideal.comap Bring.subtype MR := Ideal.map_le_iff_le_comap.mp hmR_le
      exact ⟨f, hf_mem, hspan.symm ▸ hm_max.eq_of_le hcomap_ne_top hm_le⟩
    choose fn hfn_mem hfn_eq using hmap
    let fn' : T₁ → factors := fun m => ⟨fn m, hfn_mem m⟩
    have hinj : Function.Injective fn' := fun m₁ m₂ h =>
      Subtype.ext ((hfn_eq m₁).trans ((congrArg (fun x : factors =>
        Ideal.comap Bring.subtype (Ideal.span ({x.1} : Set R0))) h).trans (hfn_eq m₂).symm))
    exact Finite.of_injective fn' hinj
  have hT₂ : T₂.Finite := by
    rcases R0_clear_denom b.1 with ⟨Gb, db, hdb, hbd⟩
    have hGb : Gb ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hbd
      exact mul_ne_zero (fun h => hb (Subtype.ext h))
        (fun h => hdb (C_injective (by rw [C_0]; exact pstToR0_injective (by rw [map_zero]; exact h)))) (by rwa [mul_comm])
    let Spos : Set ℕ := {i : ℕ | 0 < viPoly i Gb}
    have : Finite Spos := (finite_viPoly_pos hGb).to_subtype
    let qIdeal : ℕ → Ideal Bring := fun i =>
      { carrier := {x : Bring | (1 : WithTop ℤ) ≤ vi i (BtoF x)}
        zero_mem' := by simp [vi_zero]
        add_mem' := fun {x y} hx hy => by
          change (1 : WithTop ℤ) ≤ vi i (BtoF (x + y)); rw [map_add]; exact le_trans (le_min hx hy) (vi_add_ge i _ _)
        smul_mem' := fun r x hx => by
          change (1 : WithTop ℤ) ≤ vi i (BtoF (r * x)); rw [map_mul, vi_mul]
          have hr : (0 : WithTop ℤ) ≤ vi i (BtoF r) := r.2 i
          calc (1 : WithTop ℤ) = 0 + 1 := rfl
            _ ≤ vi i (BtoF r) + vi i (BtoF x) := add_le_add hr hx }
    have hmap2 : ∀ m : T₂, ∃ i ∈ Spos, m.1 = qIdeal i := by
      rintro ⟨m, hm_max, hbm, i, hqi⟩
      have : m.IsPrime := hm_max.isPrime
      have hpi : piB i ∈ m := ‹m.IsPrime›.mem_of_pow_mem 2
        (qiB_mul_ziB i ▸ m.mul_mem_right (ziB i) hqi)
      -- Show `ziB i ∉ m` by the exact same argument as in `isPIR_LocSub`, or observe `LocSub m = Ovi i`!
      have hzi : ziB i ∉ m := by
        intro hzi
        -- If `ziB i ∈ m` and `qiB i ∈ m`, we deduce `LocSub m` contradicts `1 ∉ m`!
        let u₀ : Polynomial Ps := C X - (sTrunc i 0).map C
        let w₀R : R0 := C (algebraMap Ps Ks (Qseq i))⁻¹ * pstToR0 u₀
        have hQ0 : algebraMap Ps Ks (Qseq i) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr i).ne_zero
        have hc : (qiB i).1 = C (algebraMap Ps Ks (Qseq i)) := by simp [qiB, pstToB, pstToR0]
        have hqw₀ : (qiB i).1 * w₀R = pstToR0 u₀ := by
          rw [hc]; simp only [w₀R, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]
        have hu₀_ne : u₀ ≠ 0 := fun h => by
          have := congrArg (fun q : Polynomial Ps => (q.coeff 0).coeff 1) (sub_eq_zero.mp h)
          simp at this
        have hvw₀ : (1 : WithTop ℤ) ≤ vi i (algebraMap R0 F w₀R) := by
          have hvu₀ : (3 : WithTop ℤ) ≤ vi i (pstToF u₀) := by
            rw [vi_pstToF i hu₀_ne]
            exact WithTop.coe_le_coe.mpr (by exact_mod_cast viPoly_sub_sTrunc_ge i 0)
          have hv := congrArg (fun x : R0 => vi i (algebraMap R0 F x)) hqw₀
          rw [map_mul, vi_mul] at hv
          change vi i (BtoF (qiB i)) + vi i (algebraMap R0 F w₀R) = vi i (pstToF u₀) at hv
          rw [vi_qiB_same] at hv
          cases h1 : vi i (algebraMap R0 F w₀R) with
          | top => exact le_top
          | coe z =>
            rw [h1] at hv; change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = _ at hv; rw [← WithTop.coe_add] at hv; rw [← hv] at hvu₀
            exact WithTop.coe_le_coe.mpr (by have h3 : (3 : ℤ) ≤ 2 + z := WithTop.coe_le_coe.mp hvu₀; omega)
        have hw₀_mem : w₀R ∈ Bring := fun j => by
          by_cases hji : j = i
          · subst hji; exact le_trans (show ((0 : ℤ) : WithTop ℤ) ≤ ((1 : ℤ) : WithTop ℤ) from WithTop.coe_le_coe.mpr (by omega)) hvw₀
          · have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqw₀
            rw [map_mul, vi_mul] at hv
            change vi j (BtoF (qiB i)) + vi j (algebraMap R0 F w₀R) = vi j (pstToF u₀) at hv
            rw [vi_qiB_ne hji, zero_add] at hv; rw [hv]; exact (pstToB u₀).2 j
        let w₀B : Bring := ⟨w₀R, hw₀_mem⟩
        let yR : R0 := C (algebraMap Ps Ks (Qseq i) ^ 3)⁻¹ * pstToR0 (u₀ ^ 2)
        have hqy : (qiB i).1 * yR = w₀R ^ 2 := by
          simp only [yR, w₀R, hc, map_pow]
          have : C (algebraMap Ps Ks (Qseq i)) * C ((algebraMap Ps Ks (Qseq i) ^ 3)⁻¹) =
              C ((algebraMap Ps Ks (Qseq i))⁻¹) ^ 2 := by
            rw [← C_mul, ← C_pow]; congr 1; have : ∀ z : Ks, z ≠ 0 → z * (z ^ 3)⁻¹ = z⁻¹ ^ 2 := fun z hz => by field_simp [hz]
            exact this _ hQ0
          rw [← mul_assoc, this]; ring
        have hy_mem : yR ∈ Bring := fun j => by
          have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqy
          rw [map_mul, vi_mul, map_pow, vi_pow] at hv
          change vi j (BtoF (qiB i)) + vi j (algebraMap R0 F yR) = 2 • vi j (algebraMap R0 F w₀R) at hv
          by_cases hji : j = i
          · subst hji; rw [vi_qiB_same] at hv
            cases h1 : vi j (algebraMap R0 F yR) with
            | top => exact le_top
            | coe z =>
              cases h2 : vi j (algebraMap R0 F w₀R) with
              | top => rw [h1, h2, two_nsmul] at hv; simp at hv
              | coe w =>
                rw [h2] at hvw₀; have hw1 := WithTop.coe_le_coe.mp hvw₀
                rw [h1, h2] at hv
                rw [two_nsmul] at hv
                change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = (w : WithTop ℤ) + (w : WithTop ℤ) at hv
                rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
                exact WithTop.coe_le_coe.mpr (by omega)
          · rw [vi_qiB_ne hji, zero_add, ← vi_pow, ← map_pow] at hv; rw [hv]; exact (pow_mem w₀B.2 2) j
        have hw₀_m : w₀B ∈ m := ‹m.IsPrime›.mem_of_pow_mem 2
          ((Subtype.ext hqy : qiB i * ⟨yR, hy_mem⟩ = w₀B ^ 2) ▸ m.mul_mem_right _ hqi)
        let eB : Bring := w₀B + ziB i
        have hqe : (qiB i).1 * eB.1 = pstToR0 (C X - (aseq i).map C) := by
          change (qiB i).1 * (w₀R + (ziB i).1) = _
          rw [mul_add, hqw₀]; change _ + (qiB i).1 * ziR0 i = _; rw [qi_mul_ziR0]; change pstToR0 u₀ + pstToR0 ((Pseq i).map C) ^ 2 = _; rw [← map_pow, ← map_add]; congr 1
          have hs0 : sTrunc i 0 = aseq i + Pseq i ^ 2 := by simp [sTrunc, betaTrunc, one_comp]
          simp only [u₀, hs0, Polynomial.map_add, Polynomial.map_pow]; ring
        have hdiv : C X - (aseq i).map C ∣ C (Qseq i) - ((Qseq i).comp (aseq i)).map C := by
          induction (Qseq i) using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            have : C (q₁ + q₂) - ((q₁ + q₂).comp (aseq i)).map C =
                (C q₁ - (q₁.comp (aseq i)).map C) + (C q₂ - (q₂.comp (aseq i)).map C) := by
              simp only [map_add, add_comp, Polynomial.map_add]; ring
            rw [this]; exact dvd_add ih₁ ih₂
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comp, pow_comp, X_comp, C_comp,
              Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
            have : C (C c) * C X ^ n - C (C c) * (aseq i).map C ^ n =
                C (C c) * (C X ^ n - (aseq i).map C ^ n) := by ring
            rw [this]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _
        rcases hdiv with ⟨R, hR⟩
        rcases Pseq_Qa i with ⟨c₀, hc₀⟩
        have hone : (1 : Bring) = piB i * pstToB (c₀.map C) * ziB i + eB * pstToB R := by
          apply Subtype.ext
          apply mul_left_cancel₀ (show (qiB i).1 ≠ 0 from fun h => qiB_ne_zero i (Subtype.ext h))
          calc (qiB i).1 * 1 = pstToR0 (C (Qseq i)) := mul_one _
            _ = pstToR0 (((Qseq i).comp (aseq i)).map C + (C X - (aseq i).map C) * R) := by
                congr 1; exact eq_add_of_sub_eq' hR
            _ = (piB i).1 ^ 2 * ((piB i).1 * pstToR0 (c₀.map C)) +
                  pstToR0 (C X - (aseq i).map C) * pstToR0 R := by
                rw [hc₀, map_add, map_mul, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
                change (piB i).1 ^ 3 * _ + _ = _; ring
            _ = (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * (ziB i).1 + eB.1 * pstToR0 R) := by
                change _ = (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * ziR0 i + eB.1 * pstToR0 R); rw [show (qiB i).1 * ((piB i).1 * pstToR0 (c₀.map C) * ziR0 i + eB.1 * pstToR0 R) = ((qiB i).1 * ziR0 i) * ((piB i).1 * pstToR0 (c₀.map C)) + ((qiB i).1 * eB.1) * pstToR0 R by ring, qi_mul_ziR0, hqe]
        exact m.primeCompl.one_mem
          (hone ▸ m.add_mem (m.mul_mem_left _ hzi) (m.mul_mem_right _ (m.add_mem hw₀_m hzi)))
      have hloc : LocSub m = Ovi i := LocSub_eq_Ovi i hpi hzi
      have hmeq : m = qIdeal i := by
        have hq_ne_top : qIdeal i ≠ ⊤ := fun ht => by
          have : (1 : WithTop ℤ) ≤ vi i (BtoF 1) := (by have h1 : (1 : Bring) ∈ _ := ht ▸ Submodule.mem_top; exact h1)
          rw [map_one, vi_one] at this; have h10 := WithTop.coe_le_coe.mp this; omega
        refine hm_max.eq_of_le hq_ne_top fun x hxm => ?_
        show (1 : WithTop ℤ) ≤ vi i (BtoF x)
        by_contra hlt
        have hv0 : vi i (BtoF x) = 0 := by
          have h0 : (0 : WithTop ℤ) ≤ vi i (BtoF x) := x.2 i
          cases hv : vi i (BtoF x) with
          | top => exact False.elim (hlt (by rw [hv]; exact le_top))
          | coe z =>
            rw [hv] at h0 hlt
            have hz0 := WithTop.coe_le_coe.mp h0
            have hz1 : ¬ 1 ≤ z := fun h => hlt (WithTop.coe_le_coe.mpr h)
            exact congrArg (fun w : ℤ => (w : WithTop ℤ)) (by omega)
        have hx0 : BtoF x ≠ 0 := (vi_ne_top_iff i _).mp (by rw [hv0]; simp)
        have hinv : (BtoF x)⁻¹ ∈ LocSub m := by
          rw [hloc]; show (0 : WithTop ℤ) ≤ vi i (BtoF x)⁻¹; rw [vi_inv_of_eq i hv0]; simp
        rcases hinv with ⟨a, c, hc, hac⟩
        have hceq : c = x * a := BtoF_injective (by
          rw [map_mul, ← hac, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul])
        exact hc (hceq ▸ m.mul_mem_right a hxm)
      have hiS : i ∈ Spos := by
        show 0 < viPoly i Gb
        have hvb : (1 : WithTop ℤ) ≤ vi i (BtoF b) := by
          have hb' : b ∈ qIdeal i := hmeq ▸ hbm
          exact hb'
        have hrat := congrArg (fun r : R0 => vi i (algebraMap R0 F r)) hbd
        rw [map_mul, vi_mul] at hrat
        change vi i (pstToF (C db)) + vi i (BtoF b) = vi i (pstToF Gb) at hrat
        rw [vi_pstToF i (C_ne_zero.mpr hdb), vi_pstToF i hGb] at hrat
        have : (1 : WithTop ℤ) ≤ ((viPoly i Gb : ℤ) : WithTop ℤ) := by
          rw [← hrat]
          calc (1 : WithTop ℤ) = 0 + 1 := rfl
            _ ≤ ((viPoly i (C db) : ℤ) : WithTop ℤ) + vi i (BtoF b) :=
                add_le_add (WithTop.coe_le_coe.mpr (Nat.cast_nonneg _)) hvb
        have hz := WithTop.coe_le_coe.mp this
        omega
      exact ⟨i, hiS, hmeq⟩
    choose idx hidx_mem hidx_eq using hmap2
    let idx' : T₂ → Spos := fun m => ⟨idx m, hidx_mem m⟩
    have hinj : Function.Injective idx' := fun m₁ m₂ h =>
      Subtype.ext ((hidx_eq m₁).trans ((congrArg (fun s : Spos => qIdeal s.1) h).trans (hidx_eq m₂).symm))
    exact Finite.of_injective idx' hinj
  refine (hT₁.union hT₂).subset fun m ⟨hm, hbm⟩ => ?_
  by_cases h : ∃ i : ℕ, qiB i ∈ m
  · exact Or.inr ⟨hm, hbm, h⟩
  · push Not at h; exact Or.inl ⟨hm, hbm, h⟩

/-- `B` is Noetherian! (Local-to-global: every localization is a PID and every nonzero element lies
in finitely many maximal ideals.) -/
instance instIsNoetherianRingB : IsNoetherianRing Bring := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hI with ⟨b, hbI, hb0⟩
  let S : Finset (Ideal Bring) := (finite_maximal_ideals_of_mem hb0).toFinset
  -- For each `m ∈ S`, pick `g m ∈ I` generating `I · B_m` (since `B_m` is a PID!).
  have hgen : ∀ (m : Ideal Bring) [m.IsPrime], m.IsMaximal →
      ∃ g ∈ I, Ideal.map (algebraMap Bring (Localization.AtPrime m)) I ≤
        Ideal.span {algebraMap Bring (Localization.AtPrime m) g} := by
    intro m _ hm
    rcases Submodule.IsPrincipal.principal
      (Ideal.map (algebraMap Bring (Localization.AtPrime m)) I) with ⟨z, hz⟩
    rcases IsLocalization.mk'_surjective m.primeCompl z with ⟨⟨g, s⟩, rfl⟩
    -- `mk' g s ∈ I B_m` implies `g = s * mk' g s ∈ I B_m`, so `g * t ∈ I` for some `t ∉ m`!
    have hz_mem : IsLocalization.mk' (Localization.AtPrime m) g s ∈
        Ideal.map (algebraMap Bring (Localization.AtPrime m)) I := by
      rw [hz]; exact Ideal.mem_span_singleton_self _
    rcases (IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)).mp hz_mem
      with ⟨⟨⟨g', hg'I⟩, t⟩, hgt⟩
    have hgt' : algebraMap Bring (Localization.AtPrime m) g' =
        IsLocalization.mk' (Localization.AtPrime m) g s *
          algebraMap Bring (Localization.AtPrime m) t.1 := hgt.symm
    refine ⟨g', hg'I, ?_⟩
    rw [hz, Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff]
    change IsLocalization.mk' (Localization.AtPrime m) g s ∈
      Ideal.span {algebraMap Bring (Localization.AtPrime m) g'}
    rw [Ideal.mem_span_singleton]
    have hu : IsUnit (algebraMap Bring (Localization.AtPrime m) t.1) :=
      IsLocalization.map_units _ t
    refine ⟨(hu.unit⁻¹).1, ?_⟩
    symm; rw [hgt', mul_assoc, hu.mul_val_inv, mul_one]
  choose gfn hg_mem hg_le using fun (m : S) =>
    let hm := ((finite_maximal_ideals_of_mem hb0).mem_toFinset.mp m.2).1
    @hgen m.1 hm.isPrime hm
  let genSet : Finset Bring := insert b (Finset.univ.image gfn)
  let J : Ideal Bring := Ideal.span (genSet : Set Bring)
  have hJI : J ≤ I := by
    rw [Ideal.span_le]; intro x hx
    simp only [genSet, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx
    rcases hx with rfl | ⟨m, rfl⟩
    · exact hbI
    · exact hg_mem m
  suffices hIJ : I ≤ J from ⟨genSet, le_antisymm hJI hIJ⟩
  -- Local-to-global: if `x ∈ I`, `{r ∈ B | r * x ∈ J}` is contained in no maximal ideal, hence `= ⊤`!
  intro x hxI
  let ann : Ideal Bring := Submodule.colon J ({x} : Set Bring)
  suffices hann : ann = ⊤ by
    have h1 : (1 : Bring) ∈ ann := hann ▸ Submodule.mem_top
    simpa [ann, Submodule.mem_colon_singleton] using h1
  by_contra hne
  rcases Ideal.exists_le_maximal ann hne with ⟨m, hm_max, hann_le⟩
  have : m.IsPrime := hm_max.isPrime
  by_cases hbm : b ∈ m
  · have hmS : m ∈ S := (finite_maximal_ideals_of_mem hb0).mem_toFinset.mpr ⟨hm_max, hbm⟩
    have hx_loc : algebraMap Bring (Localization.AtPrime m) x ∈
        Ideal.span {algebraMap Bring (Localization.AtPrime m) (gfn ⟨m, hmS⟩)} :=
      hg_le ⟨m, hmS⟩ (Ideal.mem_map_of_mem _ hxI)
    rw [Ideal.mem_span_singleton] at hx_loc
    rcases hx_loc with ⟨q, hq⟩
    rcases IsLocalization.mk'_surjective m.primeCompl q with ⟨⟨a, s⟩, rfl⟩
    have hmul : algebraMap Bring (Localization.AtPrime m) (s.1 * x) =
        algebraMap Bring (Localization.AtPrime m) (a * gfn ⟨m, hmS⟩) := by
      rw [map_mul, hq, map_mul, ← mul_assoc, mul_comm (algebraMap _ _ s.1) (algebraMap _ _ (gfn _)),
        mul_assoc, IsLocalization.mk'_spec', mul_comm]
    rcases (IsLocalization.eq_iff_exists m.primeCompl _).mp hmul with ⟨t, ht⟩
    have hts : t.1 * s.1 ∈ ann := by
      rw [Submodule.mem_colon_singleton]
      have hgJ : gfn ⟨m, hmS⟩ ∈ J := Ideal.subset_span (by simp [genSet])
      have : (t.1 * s.1) • x = (t.1 * a) * gfn ⟨m, hmS⟩ := by
        simpa [smul_eq_mul, mul_assoc] using ht
      rw [this]; exact J.mul_mem_left _ hgJ
    exact m.primeCompl.mul_mem t.2 s.2 (hann_le hts)
  · have hb_ann : b ∈ ann := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact J.mul_mem_left x (Ideal.subset_span (by simp [genSet]))
    exact hbm (hann_le hb_ann)

/-- `B` is a regular Noetherian domain of Krull dimension `≤ 1`! -/
instance instIsRegularRingB : IsRegularRing Bring := by
  refine ⟨fun p hp => ?_⟩
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime p)
      (M := p.primeCompl)
      (fun s (hs : s ∉ p) => mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ p.zero_mem))
  infer_instance

lemma ringKrullDim_B_le_one : ringKrullDim Bring ≤ 1 := by
  have hmax : ∀ (p : Ideal Bring), p ≠ ⊥ → p.IsPrime → p.IsMaximal :=
    fun p hp0 hp => Ideal.isMaximal_def.mpr ⟨hp.ne_top, fun I hpI => by
      by_contra hItop
      rcases Ideal.exists_le_maximal I hItop with ⟨m, hm, hIm⟩
      have : m.IsPrime := hm.isPrime
      have hpm : p = m := ringKrullDim_LocSub_le_one m p hp hp0 (le_trans (le_of_lt hpI) hIm)
      exact (ne_of_lt hpI) (le_antisymm (le_of_lt hpI) (hpm ▸ hIm))⟩
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l => ?_
  change (l.length : WithBot ℕ∞) ≤ 1
  by_contra hlt
  have hge : 2 ≤ l.length := by
    cases h : l.length with
    | zero => exact False.elim (hlt (by rw [h]; exact WithBot.coe_le_coe.mpr bot_le))
    | succ k =>
      cases k with
      | zero => exact False.elim (hlt (by rw [h]; exact le_rfl))
      | succ m => omega
  have h01 : (l 0).asIdeal < (l ⟨1, by omega⟩).asIdeal := l.step ⟨0, by omega⟩
  have h12 : (l ⟨1, by omega⟩).asIdeal < (l ⟨2, by omega⟩).asIdeal := l.step ⟨1, by omega⟩
  have h1ne : (l ⟨1, by omega⟩).asIdeal ≠ ⊥ := fun hb => not_lt_bot (hb ▸ h01)
  have h1m := hmax _ h1ne (l ⟨1, by omega⟩).isPrime
  exact (ne_of_lt h12) (h1m.eq_of_le (l ⟨2, by omega⟩).isPrime.ne_top (le_of_lt h12))

lemma isCoprime_qiB_ziB (j : ℕ) : IsCoprime (qiB j) (ziB j) := by
  by_contra hnc
  have hne : Ideal.span ({qiB j, ziB j} : Set Bring) ≠ ⊤ := fun ht =>
    hnc (by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at ht
      rcases ht with ⟨a, b, hab⟩
      exact ⟨a, b, hab⟩)
  rcases Ideal.exists_le_maximal _ hne with ⟨m, hm_max, hle⟩
  have : m.IsPrime := hm_max.isPrime
  have hqm : qiB j ∈ m := hle (Ideal.subset_span (by simp))
  have hzm : ziB j ∈ m := hle (Ideal.subset_span (by simp))
  have hfim := finite_maximal_ideals_of_mem (qiB_ne_zero j)
  -- Already excluded: replicate via `LocSub m` — if `qiB j ∈ m` and `ziB j ∈ m`, derive `1 ∈ m`!
  have hpm : piB j ∈ m := ‹m.IsPrime›.mem_of_pow_mem 2 (qiB_mul_ziB j ▸ m.mul_mem_right _ hqm)
  let u₀ : Polynomial Ps := C X - (sTrunc j 0).map C
  have hQ0 : algebraMap Ps Ks (Qseq j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr j).ne_zero
  have hc : (qiB j).1 = C (algebraMap Ps Ks (Qseq j)) := by simp [qiB, pstToB, pstToR0]
  let w₀R : R0 := C (algebraMap Ps Ks (Qseq j))⁻¹ * pstToR0 u₀
  have hqw₀ : (qiB j).1 * w₀R = pstToR0 u₀ := by
    rw [hc]; simp only [w₀R, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hQ0, C_1, one_mul]
  have hu₀_ne : u₀ ≠ 0 := fun h => by
    have := congrArg (fun q : Polynomial Ps => (q.coeff 0).coeff 1) (sub_eq_zero.mp h); simp at this
  have hvw₀ : (1 : WithTop ℤ) ≤ vi j (algebraMap R0 F w₀R) := by
    have hvu₀ : (3 : WithTop ℤ) ≤ vi j (pstToF u₀) := by
      rw [vi_pstToF j hu₀_ne]; exact WithTop.coe_le_coe.mpr (by exact_mod_cast viPoly_sub_sTrunc_ge j 0)
    have hv := congrArg (fun x : R0 => vi j (algebraMap R0 F x)) hqw₀
    rw [map_mul, vi_mul] at hv
    change vi j (BtoF (qiB j)) + vi j (algebraMap R0 F w₀R) = vi j (pstToF u₀) at hv
    rw [vi_qiB_same] at hv
    cases h1 : vi j (algebraMap R0 F w₀R) with
    | top => exact le_top
    | coe z =>
      rw [h1] at hv; change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = _ at hv
      rw [← WithTop.coe_add] at hv; rw [← hv] at hvu₀
      exact WithTop.coe_le_coe.mpr (by have h3 : (3 : ℤ) ≤ 2 + z := WithTop.coe_le_coe.mp hvu₀; omega)
  have hw₀_mem : w₀R ∈ Bring := fun k => by
    by_cases hkj : k = j
    · subst hkj; exact le_trans (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)) hvw₀
    · have hv := congrArg (fun x : R0 => vi k (algebraMap R0 F x)) hqw₀
      rw [map_mul, vi_mul] at hv
      change vi k (BtoF (qiB j)) + vi k (algebraMap R0 F w₀R) = vi k (pstToF u₀) at hv
      rw [vi_qiB_ne hkj, zero_add] at hv; rw [hv]; exact (pstToB u₀).2 k
  let w₀B : Bring := ⟨w₀R, hw₀_mem⟩
  let yR : R0 := C (algebraMap Ps Ks (Qseq j) ^ 3)⁻¹ * pstToR0 (u₀ ^ 2)
  have hqy : (qiB j).1 * yR = w₀R ^ 2 := by
    simp only [yR, w₀R, hc, map_pow]
    have : C (algebraMap Ps Ks (Qseq j)) * C ((algebraMap Ps Ks (Qseq j) ^ 3)⁻¹) =
        C ((algebraMap Ps Ks (Qseq j))⁻¹) ^ 2 := by
      rw [← C_mul, ← C_pow]; congr 1
      exact (fun z (hz : z ≠ 0) => by field_simp [hz]) _ hQ0
    rw [← mul_assoc, this]; ring
  have hy_mem : yR ∈ Bring := fun k => by
    have hv := congrArg (fun x : R0 => vi k (algebraMap R0 F x)) hqy
    rw [map_mul, vi_mul, map_pow, vi_pow] at hv
    change vi k (BtoF (qiB j)) + vi k (algebraMap R0 F yR) = 2 • vi k (algebraMap R0 F w₀R) at hv
    by_cases hkj : k = j
    · subst hkj; rw [vi_qiB_same] at hv
      cases h1 : vi k (algebraMap R0 F yR) with
      | top => exact le_top
      | coe z =>
        cases h2 : vi k (algebraMap R0 F w₀R) with
        | top => rw [h1, h2, two_nsmul] at hv; simp at hv
        | coe w =>
          rw [h2] at hvw₀; have hw1 := WithTop.coe_le_coe.mp hvw₀
          rw [h1, h2, two_nsmul] at hv
          change ((2 : ℤ) : WithTop ℤ) + (z : WithTop ℤ) = (w : WithTop ℤ) + (w : WithTop ℤ) at hv
          rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv
          exact WithTop.coe_le_coe.mpr (by omega)
    · rw [vi_qiB_ne hkj, zero_add, ← vi_pow, ← map_pow] at hv; rw [hv]; exact (pow_mem w₀B.2 2) k
  have hw₀_m : w₀B ∈ m := ‹m.IsPrime›.mem_of_pow_mem 2
    ((Subtype.ext hqy : qiB j * ⟨yR, hy_mem⟩ = w₀B ^ 2) ▸ m.mul_mem_right _ hqm)
  let eB : Bring := w₀B + ziB j
  have hqe : (qiB j).1 * eB.1 = pstToR0 (C X - (aseq j).map C) := by
    change (qiB j).1 * (w₀R + (ziB j).1) = _
    rw [mul_add, hqw₀]; change _ + (qiB j).1 * ziR0 j = _; rw [qi_mul_ziR0]
    change pstToR0 u₀ + pstToR0 ((Pseq j).map C) ^ 2 = _; rw [← map_pow, ← map_add]; congr 1
    have hs0 : sTrunc j 0 = aseq j + Pseq j ^ 2 := by simp [sTrunc, betaTrunc, one_comp]
    simp only [u₀, hs0, Polynomial.map_add, Polynomial.map_pow]; ring
  have hdiv : C X - (aseq j).map C ∣ C (Qseq j) - ((Qseq j).comp (aseq j)).map C := by
    induction (Qseq j) using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have : C (q₁ + q₂) - ((q₁ + q₂).comp (aseq j)).map C =
          (C q₁ - (q₁.comp (aseq j)).map C) + (C q₂ - (q₂.comp (aseq j)).map C) := by
        simp only [map_add, add_comp, Polynomial.map_add]; ring
      rw [this]; exact dvd_add ih₁ ih₂
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, X_comp, C_comp,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow]
      have : C (C c) * C X ^ n - C (C c) * (aseq j).map C ^ n =
          C (C c) * (C X ^ n - (aseq j).map C ^ n) := by ring
      rw [this]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _
  rcases hdiv with ⟨R, hR⟩
  rcases Pseq_Qa j with ⟨c₀, hc₀⟩
  have hone : (1 : Bring) = piB j * pstToB (c₀.map C) * ziB j + eB * pstToB R := by
    apply Subtype.ext
    apply mul_left_cancel₀ (show (qiB j).1 ≠ 0 from fun h => qiB_ne_zero j (Subtype.ext h))
    calc (qiB j).1 * 1 = pstToR0 (C (Qseq j)) := mul_one _
      _ = pstToR0 (((Qseq j).comp (aseq j)).map C + (C X - (aseq j).map C) * R) := by
          congr 1; exact eq_add_of_sub_eq' hR
      _ = (piB j).1 ^ 2 * ((piB j).1 * pstToR0 (c₀.map C)) +
            pstToR0 (C X - (aseq j).map C) * pstToR0 R := by
          rw [hc₀, map_add, map_mul, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow]
          change (piB j).1 ^ 3 * _ + _ = _; ring
      _ = ((qiB j).1 * ziR0 j) * ((piB j).1 * pstToR0 (c₀.map C)) + ((qiB j).1 * eB.1) * pstToR0 R := by
          rw [qi_mul_ziR0, hqe]
      _ = (qiB j).1 * ((piB j).1 * pstToR0 (c₀.map C) * (ziB j).1 + eB.1 * pstToR0 R) := by
          change _ = (qiB j).1 * ((piB j).1 * pstToR0 (c₀.map C) * ziR0 j + eB.1 * pstToR0 R); ring
  have _ := hpm; have _ := hfim
  exact m.primeCompl.one_mem
    (hone ▸ m.add_mem (m.mul_mem_left _ hzm) (m.mul_mem_right _ (m.add_mem hw₀_m hzm)))

/-! ### Section 3: The counterexample `A := LaurentPolynomial Bring` -/

abbrev Aring : Type := LaurentPolynomial Bring

instance instIsRegularRingA : IsRegularRing Aring := by
  have : IsNoetherianRing (Polynomial Bring) := Polynomial.isNoetherianRing
  have : IsNoetherianRing Aring :=
    IsLocalization.isNoetherianRing (Submonoid.powers (X : Polynomial Bring)) Aring inferInstance
  have : IsRegularRing (Polynomial Bring) := inferInstance
  refine ⟨fun P hP => ?_⟩
  let Q : Ideal (Polynomial Bring) := Ideal.comap (algebraMap (Polynomial Bring) Aring) P
  have : Q.IsPrime := hP.comap _
  have : IsLocalization.AtPrime (Localization.AtPrime P) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (X : Polynomial Bring)) (Localization.AtPrime P) P
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    isRegularRing_iff.mp inferInstance Q
  exact @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime Q) _ _ (Localization.AtPrime P) _
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime P)).toRingEquiv

lemma ringKrullDim_A_lt_top : ringKrullDim Aring < ⊤ := by
  have hloc : ringKrullDim Aring ≤ ringKrullDim (Polynomial Bring) :=
    Order.krullDim_le_of_strictMono
      (fun P : PrimeSpectrum Aring =>
        (⟨Ideal.comap (algebraMap (Polynomial Bring) Aring) P.asIdeal, P.isPrime.comap _⟩ :
          PrimeSpectrum (Polynomial Bring)))
      (fun P₁ P₂ hlt => lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) fun heq =>
        (ne_of_lt hlt) (PrimeSpectrum.ext (by
          rw [← IsLocalization.map_under (Submonoid.powers (X : Polynomial Bring)) Aring P₁.asIdeal,
            ← IsLocalization.map_under (Submonoid.powers (X : Polynomial Bring)) Aring P₂.asIdeal]
          exact congrArg (Ideal.map (algebraMap (Polynomial Bring) Aring))
            (congrArg PrimeSpectrum.asIdeal heq))))
  have hpoly : ringKrullDim (Polynomial Bring) ≤ 2 * ringKrullDim Bring + 1 :=
    Polynomial.ringKrullDim_le
  have hB : ringKrullDim Bring ≤ 1 := ringKrullDim_B_le_one
  calc ringKrullDim Aring ≤ ringKrullDim (Polynomial Bring) := hloc
    _ ≤ 2 * ringKrullDim Bring + 1 := hpoly
    _ ≤ 2 * 1 + 1 := by gcongr
    _ < ⊤ := WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3)

/-- `Aˣ` is cyclic (generated by `T 1`), hence finitely generated! -/
lemma groupFG_units_A : Group.FG Aringˣ := by
  let tUnit : Aringˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩
  refine ⟨{tUnit}, le_antisymm le_top ?_⟩
  intro u _
  -- Write `u` and `u⁻¹` as `T (-m) * p` and `T (-n) * q` with `p, q ∈ B[X]`, so `p * q = X^(m+n)`!
  rcases IsLocalization.surj (Submonoid.powers (X : Polynomial Bring)) (u : Aring)
    with ⟨⟨p, _, m, rfl⟩, hp⟩
  rcases IsLocalization.surj (Submonoid.powers (X : Polynomial Bring)) ((u⁻¹ : Aringˣ) : Aring)
    with ⟨⟨q, _, n, rfl⟩, hq⟩
  have hpq : p * q = X ^ (m + n) := by
    apply IsLocalization.injective Aring (show Submonoid.powers (X : Polynomial Bring) ≤
        nonZeroDivisors (Polynomial Bring) from Submonoid.powers_le.mpr
          (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
    dsimp only at hp hq; rw [map_mul, ← hp, ← hq, pow_add, map_mul, map_pow, map_pow]
    have huu : (u : Aring) * ((u⁻¹ : Aringˣ) : Aring) = 1 := congrArg Units.val (mul_inv_cancel u)
    calc (u : Aring) * (algebraMap _ Aring X) ^ m *
          (((u⁻¹ : Aringˣ) : Aring) * (algebraMap _ Aring X) ^ n)
        = ((u : Aring) * ((u⁻¹ : Aringˣ) : Aring)) *
            ((algebraMap _ Aring X) ^ m * (algebraMap _ Aring X) ^ n) := by ring
      _ = (algebraMap _ Aring X) ^ m * (algebraMap _ Aring X) ^ n := by rw [huu, one_mul]
  -- Since `B` is an integral domain and `p * q = X^(m+n)`, `p = c * X^a` with `c ∈ Bˣ = {1}`!
  have hp_mono : ∃ a : ℕ, p = X ^ a := by
    have hXmn : (X : Polynomial Bring) ^ (m + n) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hp0 : p ≠ 0 := fun h => hXmn (by rw [← hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hXmn (by rw [← hpq, h, mul_zero])
    let a := p.natDegree
    let b := q.natDegree
    have hab : a + b = m + n := by
      have := congrArg Polynomial.natDegree hpq
      rw [Polynomial.natDegree_mul hp0 hq0, Polynomial.natDegree_X_pow] at this
      exact this
    -- Lowest nonzero term of `p`: if `p` had any nonzero coeff at `k < a`, then lowest of `p` +
    -- lowest of `q` `< a + b = m + n`, giving `(p * q).coeff (k₀ + l₀) ≠ 0`, contradiction!
    have hsupp_p : ∀ k < a, p.coeff k = 0 := by
      by_contra hne; push Not at hne
      let k₀ := Nat.find hne
      have hk₀ : k₀ < a ∧ p.coeff k₀ ≠ 0 := Nat.find_spec hne
      have hk_min : ∀ j < k₀, p.coeff j = 0 := fun j hj => by
        by_contra h; exact Nat.find_min hne hj ⟨lt_trans hj hk₀.1, h⟩
      have hex_q : ∃ l, q.coeff l ≠ 0 := ⟨b, Polynomial.leadingCoeff_ne_zero.mpr hq0⟩
      let l₀ := Nat.find hex_q
      have hl₀ : q.coeff l₀ ≠ 0 := Nat.find_spec hex_q
      have hl_min : ∀ j < l₀, q.coeff j = 0 := fun j hj => by
        by_contra h; exact Nat.find_min hex_q hj h
      have hl_le : l₀ ≤ b := Polynomial.le_natDegree_of_ne_zero hl₀
      have hprod_coeff : (p * q).coeff (k₀ + l₀) = p.coeff k₀ * q.coeff l₀ := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (k₀, l₀)]
        · rintro ⟨i, j⟩ hij hne'
          have hij' : i + j = k₀ + l₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          by_cases hik : i < k₀
          · simp [hk_min i hik]
          · have hjl : j < l₀ := by
              have : k₀ ≠ i := fun h => hne' (Prod.ext h.symm (by omega))
              omega
            simp [hl_min j hjl]
        · intro h; exact False.elim (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
      have hzero : (p * q).coeff (k₀ + l₀) = 0 := by
        rw [hpq, Polynomial.coeff_X_pow]; exact if_neg (by omega)
      exact mul_ne_zero hk₀.2 hl₀ (hprod_coeff.symm.trans hzero)
    have hlc_unit : IsUnit p.leadingCoeff := by
      have := congrArg Polynomial.leadingCoeff hpq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow] at this
      exact IsUnit.of_mul_eq_one _ this
    rcases hlc_unit with ⟨cu, hcu⟩
    have hcu1 : (cu : Bring) = 1 := congrArg Units.val (Bring_units_eq_one cu)
    refine ⟨a, Polynomial.ext fun k => ?_⟩
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy k a with hlt | rfl | hgt
    · rw [if_neg (ne_of_lt hlt)]; exact hsupp_p k hlt
    · rw [if_pos rfl]; change p.leadingCoeff = 1; rw [← hcu, hcu1]
    · rw [if_neg (ne_of_gt hgt)]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  rcases hp_mono with ⟨a, rfl⟩
  have hX : algebraMap (Polynomial Bring) Aring X = LaurentPolynomial.T 1 :=
    Polynomial.toLaurent_X
  have hTp : ∀ k : ℕ, (LaurentPolynomial.T 1 : Aring) ^ k = LaurentPolynomial.T (k : ℤ) :=
    fun k => by rw [LaurentPolynomial.T_pow, mul_one]
  rw [map_pow, map_pow, hX, hTp, hTp] at hp
  have hu_eq : u = tUnit ^ ((a : ℤ) - (m : ℤ)) := by
    apply Units.ext
    have hpow_z : ∀ z : ℤ, ((tUnit ^ z : Aringˣ) : Aring) = LaurentPolynomial.T z := fun z => by
      cases z with
      | ofNat k =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
        change (LaurentPolynomial.T 1 : Aring) ^ k = _; rw [LaurentPolynomial.T_pow, mul_one]
      | negSucc k =>
        simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
        have : ((tUnit⁻¹ : Aringˣ) : Aring) = LaurentPolynomial.T (-1) := rfl
        rw [this, LaurentPolynomial.T_pow]; congr 1; omega
    rw [hpow_z]
    have h1 : (u : Aring) * LaurentPolynomial.T (m : ℤ) = LaurentPolynomial.T (a : ℤ) := by
      simpa using hp
    calc (u : Aring) = (u : Aring) * LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [mul_assoc, ← LaurentPolynomial.T_add]; simp
      _ = LaurentPolynomial.T ((a : ℤ) - (m : ℤ)) := by
          rw [h1, ← LaurentPolynomial.T_add]; ring_nf
  simp only [Finset.coe_singleton]
  rw [hu_eq]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton tUnit)) _

end BuildAring

/-! ### Section 4: Bass lattice-index homomorphism on `K₁(A)` and disproof of `mo-331526` -/

section BassHom


/-- Given a PID subring `R` with fraction field `F` and a finitely generated `R`-submodule
`L ⊆ V` of a finite-dimensional `F`-vector space `V` with `span F L = ⊤`, any `R`-basis of `L`
maps to an `F`-basis of `V`. -/
lemma isFBasis_of_subring_basis {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
    [IsFractionRing R F] {V : Type} [AddCommGroup V] [Module F V]
    [Module R V] [IsScalarTower R F V]
    (L : Submodule R V) (hspan : Submodule.span F (L : Set V) = ⊤)
    {ι : Type} [Fintype ι] (b : Module.Basis ι R L) :
    LinearIndependent F (fun k : ι => (b k : V)) ∧
      Submodule.span F (Set.range fun k : ι => (b k : V)) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    choose pair hspec using fun k : ι => IsLocalization.surj (nonZeroDivisors R) (g k)
    let num : ι → R := fun k => (pair k).1
    let den : ι → nonZeroDivisors R := fun k => (pair k).2
    let D : R := ∏ k : ι, (den k : R)
    have hD : algebraMap R F D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
        (Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2)
    let coeff : ι → R := fun k => num k * ∏ l ∈ Finset.univ.erase k, (den l : R)
    have hcoeff : ∀ k : ι, algebraMap R F (coeff k) = algebraMap R F D * g k := fun k => by
      have hDeq : D = (den k : R) * ∏ l ∈ Finset.univ.erase k, (den l : R) :=
        (Finset.mul_prod_erase Finset.univ (fun l => (den l : R)) (Finset.mem_univ k)).symm
      have hsk : algebraMap R F (num k) = g k * algebraMap R F (den k : R) := (hspec k).symm
      simp only [coeff, map_mul, hsk, hDeq]; ring
    have hlinR : ∑ k : ι, coeff k • b k = 0 := by
      apply Subtype.ext
      push_cast
      have : ∑ k : ι, coeff k • (b k : V) = algebraMap R F D • ∑ k : ι, g k • (b k : V) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [← algebraMap_smul F (coeff k), hcoeff k, mul_smul]
      rw [this, hg, smul_zero]
    intro k
    have hc0 : coeff k = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeff hlinR k
    have : algebraMap R F D * g k = 0 := by rw [← hcoeff k, hc0, map_zero]
    exact (mul_eq_zero.mp this).resolve_left hD
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro v hv
    have hrepr := b.sum_repr ⟨v, hv⟩
    have hv_eq : v = ∑ k : ι, algebraMap R F (b.repr ⟨v, hv⟩ k) • (b k : V) := by
      have := congrArg Subtype.val hrepr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
      refine this.symm.trans (Finset.sum_congr rfl fun k _ => (algebraMap_smul F _ _).symm)
    rw [hv_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Reindex a finite `R`-basis of a spanning f.g. submodule `L ⊆ V` to `Fin (Module.finrank F V)`. -/
lemma exists_fin_lattice_basis {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra R F] [IsFractionRing R F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Module R V] [IsScalarTower R F V]
    (L : Submodule R V) (hfg : L.FG) (hspan : Submodule.span F (L : Set V) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank F V)) R L,
      ∃ bF : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ k, bF k = (b k : V) := by
  have : Module.Finite R L := Module.Finite.iff_fg.mpr hfg
  have : Module.IsTorsionFree R L := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right; apply Subtype.ext
      have h1 : algebraMap R F r • (x : V) = 0 := by
        rw [algebraMap_smul]; exact congrArg Subtype.val hrx
      have hrF : algebraMap R F r ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
      exact (smul_eq_zero.mp h1).resolve_left hrF
  have : Module.Free R L := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex R L
  let b₀ : Module.Basis ι R L := Module.Free.chooseBasis R L
  have : Finite ι := Module.Finite.finite_basis b₀
  have : Fintype ι := Fintype.ofFinite ι
  rcases isFBasis_of_subring_basis L hspan b₀ with ⟨hli, hsp⟩
  let bF₀ : Module.Basis ι F V := Module.Basis.mk hli hsp.ge
  have hcard : Fintype.card ι = Module.finrank F V := (Module.finrank_eq_card_basis bF₀).symm
  let e : ι ≃ Fin (Module.finrank F V) := Fintype.equivFinOfCardEq hcard
  refine ⟨b₀.reindex e, bF₀.reindex e, fun k => ?_⟩
  simp [bF₀, Module.Basis.reindex_apply]

/-- Extract the `ZMod 2` parity of `vi i x` for `x ≠ 0`. -/
noncomputable def viMod2 (i : ℕ) (x : F) : ZMod 2 :=
  (vi i x).recTopCoe 0 (fun z : ℤ => (z : ZMod 2))

lemma viMod2_of_eq (i : ℕ) {x : F} {z : ℤ} (h : vi i x = (z : WithTop ℤ)) :
    viMod2 i x = (z : ZMod 2) := by simp [viMod2, h, WithTop.recTopCoe_coe]

lemma viMod2_one (i : ℕ) : viMod2 i 1 = 0 := viMod2_of_eq i (vi_one i)

lemma viMod2_mul (i : ℕ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    viMod2 i (x * y) = viMod2 i x + viMod2 i y := by
  cases hvx : vi i x with
  | top => exact False.elim ((vi_ne_top_iff i x).mpr hx hvx)
  | coe zx =>
    cases hvy : vi i y with
    | top => exact False.elim ((vi_ne_top_iff i y).mpr hy hvy)
    | coe zy =>
      have hvxy : vi i (x * y) = ((zx + zy : ℤ) : WithTop ℤ) := by
        rw [vi_mul, hvx, hvy, ← WithTop.coe_add]
      rw [viMod2_of_eq i hvx, viMod2_of_eq i hvy, viMod2_of_eq i hvxy, Int.cast_add]

lemma viMod2_R0_unit (i : ℕ) (u : R0ˣ) : viMod2 i (algebraMap R0 F (u : R0)) = 0 := by
  rcases vi_R0_unit_even i u with ⟨k, hk⟩
  rw [viMod2_of_eq i hk]; push_cast
  have : (2 : ZMod 2) = 0 := rfl
  simp [this]

lemma viMod2_Ovi_unit (i : ℕ) (u : (Ovi i)ˣ) : viMod2 i (u : Ovi i).1 = 0 := by
  have hv : vi i (u : Ovi i).1 = ((0 : ℤ) : WithTop ℤ) := (isUnit_Ovi_iff i (u : Ovi i)).mp u.isUnit
  simpa using viMod2_of_eq i hv

/-- A pair of spanning f.g. `R0`- and `O`-lattices in a finite-dimensional `F`-space `V`. -/
structure LatticePairGen (O : Type) [CommRing O] [Algebra O F]
    (V : Type) [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module O V] [IsScalarTower O F V] where
  LR : Submodule R0 V
  LO : Submodule O V
  fgR : LR.FG
  fgO : LO.FG
  spanR : Submodule.span F (LR : Set V) = ⊤
  spanO : Submodule.span F (LO : Set V) = ⊤

abbrev LatticePair (i : ℕ) (V : Type) [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module (Ovi i) V] [IsScalarTower (Ovi i) F V] : Type :=
  LatticePairGen (Ovi i) V

/-- Parity of the relative determinant `v_i(det(toMatrix cF bF)) mod 2` of a `LatticePair`. -/
lemma latticeParity_eq_of_bases (i : ℕ) {V : Type} [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module (Ovi i) V] [IsScalarTower (Ovi i) F V] [FiniteDimensional F V] (P : LatticePair i V)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : Module.Basis ι R0 P.LR) (bF₁ bF₂ : Module.Basis ι F V)
    (hb₁ : ∀ k, bF₁ k = (b₁ k : V)) (hb₂ : ∀ k, bF₂ k = (b₂ k : V))
    (c₁ c₂ : Module.Basis ι (Ovi i) P.LO) (cF₁ cF₂ : Module.Basis ι F V)
    (hc₁ : ∀ k, cF₁ k = (c₁ k : V)) (hc₂ : ∀ k, cF₂ k = (c₂ k : V)) :
    viMod2 i (cF₁.toMatrix bF₁).det = viMod2 i (cF₂.toMatrix bF₂).det := by
  have hmul : cF₁.toMatrix bF₁ =
      (cF₁.toMatrix cF₂) * (cF₂.toMatrix bF₂) * (bF₂.toMatrix bF₁) := by
    simp [Module.Basis.toMatrix_mul_toMatrix]
  have hU : cF₁.toMatrix cF₂ = (c₁.toMatrix c₂).map (algebraMap (Ovi i) F) := by
    ext a b
    have hrepr : cF₂ b = ∑ k, algebraMap (Ovi i) F (c₁.repr (c₂ b) k) • cF₁ k := by
      rw [hc₂ b]
      have := congrArg Subtype.val (c₁.sum_repr (c₂ b))
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
      rw [← this]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc₁ k, algebraMap_smul]
    have := congrArg (fun v => cF₁.repr v a) hrepr
    rw [map_sum, Finsupp.finsetSum_apply] at this
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply] at this
    simpa [Module.Basis.toMatrix_apply] using this
  have hW : bF₂.toMatrix bF₁ = (b₂.toMatrix b₁).map (algebraMap R0 F) := by
    ext a b
    have hrepr : bF₁ b = ∑ k, algebraMap R0 F (b₂.repr (b₁ b) k) • bF₂ k := by
      rw [hb₁ b]
      have := congrArg Subtype.val (b₂.sum_repr (b₁ b))
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
      rw [← this]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hb₂ k, algebraMap_smul]
    have := congrArg (fun v => bF₂.repr v a) hrepr
    rw [map_sum, Finsupp.finsetSum_apply] at this
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply] at this
    simpa [Module.Basis.toMatrix_apply] using this
  have huO : IsUnit (c₁.toMatrix c₂).det := by
    refine IsUnit.of_mul_eq_one (c₂.toMatrix c₁).det ?_
    simp [← Matrix.det_mul]
  have huR : IsUnit (b₂.toMatrix b₁).det := by
    refine IsUnit.of_mul_eq_one (b₁.toMatrix b₂).det ?_
    simp [← Matrix.det_mul]
  have hdU : (cF₁.toMatrix cF₂).det = algebraMap (Ovi i) F (c₁.toMatrix c₂).det := by
    rw [hU]; exact (RingHom.map_det (algebraMap (Ovi i) F) (c₁.toMatrix c₂)).symm
  have hdW : (bF₂.toMatrix bF₁).det = algebraMap R0 F (b₂.toMatrix b₁).det := by
    rw [hW]; exact (RingHom.map_det (algebraMap R0 F) (b₂.toMatrix b₁)).symm
  have hne1 : (cF₁.toMatrix cF₂).det ≠ 0 := by
    rw [hdU]; exact fun h => huO.ne_zero (Subtype.ext h)
  have hne2 : (cF₂.toMatrix bF₂).det ≠ 0 :=
    (IsUnit.of_mul_eq_one (bF₂.toMatrix cF₂).det (by simp [← Matrix.det_mul])).ne_zero
  have hne3 : (bF₂.toMatrix bF₁).det ≠ 0 := by
    rw [hdW]; exact (map_ne_zero_iff _ (IsFractionRing.injective R0 F)).mpr huR.ne_zero
  rw [hmul, Matrix.det_mul, Matrix.det_mul, viMod2_mul i (mul_ne_zero hne1 hne2) hne3,
    viMod2_mul i hne1 hne2, hdU, hdW]
  rcases huO with ⟨uO, huO'⟩
  rcases huR with ⟨uR, huR'⟩
  rw [← huO', ← huR']
  change viMod2 i (uO : Ovi i).1 + _ + _ = _
  rw [viMod2_Ovi_unit i uO, viMod2_R0_unit i uR, zero_add, add_zero]

noncomputable def latticeParity (i : ℕ) {V : Type} [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module (Ovi i) V] [IsScalarTower (Ovi i) F V] [FiniteDimensional F V] (P : LatticePair i V) : ZMod 2 :=
  let cF : Module.Basis (Fin (Module.finrank F V)) F V :=
    Classical.choose (Classical.choose_spec
      (exists_fin_lattice_basis (R := Ovi i) P.LO P.fgO P.spanO))
  let bF : Module.Basis (Fin (Module.finrank F V)) F V :=
    Classical.choose (Classical.choose_spec
      (exists_fin_lattice_basis (R := R0) P.LR P.fgR P.spanR))
  viMod2 i (cF.toMatrix bF).det

lemma latticeParity_spec (i : ℕ) {V : Type} [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module (Ovi i) V] [IsScalarTower (Ovi i) F V] [FiniteDimensional F V] (P : LatticePair i V)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R0 P.LR) (bF : Module.Basis ι F V) (hb : ∀ k, bF k = (b k : V))
    (c : Module.Basis ι (Ovi i) P.LO) (cF : Module.Basis ι F V) (hc : ∀ k, cF k = (c k : V)) :
    latticeParity i P = viMod2 i (cF.toMatrix bF).det := by
  let b₀ := Classical.choose (exists_fin_lattice_basis (R := R0) P.LR P.fgR P.spanR)
  let bF₀ := Classical.choose (Classical.choose_spec (exists_fin_lattice_basis (R := R0) P.LR P.fgR P.spanR))
  have hb₀s : ∀ k, bF₀ k = (b₀ k : V) :=
    Classical.choose_spec (Classical.choose_spec (exists_fin_lattice_basis (R := R0) P.LR P.fgR P.spanR))
  let c₀ := Classical.choose (exists_fin_lattice_basis (R := Ovi i) P.LO P.fgO P.spanO)
  let cF₀ := Classical.choose (Classical.choose_spec (exists_fin_lattice_basis (R := Ovi i) P.LO P.fgO P.spanO))
  have hc₀s : ∀ k, cF₀ k = (c₀ k : V) :=
    Classical.choose_spec (Classical.choose_spec (exists_fin_lattice_basis (R := Ovi i) P.LO P.fgO P.spanO))
  have hcard : Fintype.card ι = Module.finrank F V := (Module.finrank_eq_card_basis bF).symm
  let e : ι ≃ Fin (Module.finrank F V) := Fintype.equivFinOfCardEq hcard
  unfold latticeParity
  rw [latticeParity_eq_of_bases i P b₀ (b.reindex e) bF₀ (bF.reindex e) hb₀s
    (fun k => by simp [Module.Basis.reindex_apply, hb]) c₀ (c.reindex e) cF₀ (cF.reindex e) hc₀s (fun k => by simp [Module.Basis.reindex_apply, hc])]
  have hmat : (cF.reindex e).toMatrix (bF.reindex e) = Matrix.reindex e e (cF.toMatrix bF) := by
    ext x y; simp [Module.Basis.toMatrix_apply]
  rw [hmat, Matrix.det_reindex_self]

/-- Short exact sequence additivity of `latticeParity`! -/
lemma latticeParity_exact (i : ℕ)
    {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module F V₁] [Module R0 V₁] [IsScalarTower R0 F V₁] [Module (Ovi i) V₁] [IsScalarTower (Ovi i) F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [Module R0 V₂] [IsScalarTower R0 F V₂] [Module (Ovi i) V₂] [IsScalarTower (Ovi i) F V₂] [FiniteDimensional F V₂]
    [AddCommGroup V₃] [Module F V₃] [Module R0 V₃] [IsScalarTower R0 F V₃] [Module (Ovi i) V₃] [IsScalarTower (Ovi i) F V₃] [FiniteDimensional F V₃]
    (P₁ : LatticePair i V₁) (P₂ : LatticePair i V₂) (P₃ : LatticePair i V₃)
    (f : V₁ →ₗ[F] V₂) (g : V₂ →ₗ[F] V₃)
    (hf : Function.Injective f) (_ : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (hfR : ∀ x : V₁, f x ∈ P₂.LR ↔ x ∈ P₁.LR)
    (hgR : ∀ z ∈ P₃.LR, ∃ y ∈ P₂.LR, g y = z)
    (hgR' : ∀ y ∈ P₂.LR, g y ∈ P₃.LR)
    (hfO : ∀ x : V₁, f x ∈ P₂.LO ↔ x ∈ P₁.LO)
    (hgO : ∀ z ∈ P₃.LO, ∃ y ∈ P₂.LO, g y = z)
    (hgO' : ∀ y ∈ P₂.LO, g y ∈ P₃.LO) :
    latticeParity i P₂ = latticeParity i P₁ + latticeParity i P₃ := by
  rcases exists_fin_lattice_basis (R := R0) P₁.LR P₁.fgR P₁.spanR with ⟨b₁, bF₁, hb₁⟩
  rcases exists_fin_lattice_basis (R := R0) P₃.LR P₃.fgR P₃.spanR with ⟨b₃, bF₃, hb₃⟩
  rcases exists_fin_lattice_basis (R := Ovi i) P₁.LO P₁.fgO P₁.spanO with ⟨c₁, cF₁, hc₁⟩
  rcases exists_fin_lattice_basis (R := Ovi i) P₃.LO P₃.fgO P₃.spanO with ⟨c₃, cF₃, hc₃⟩
  -- Helper constructing split basis on `Sum ι₁ ι₃` for any subring `R`!
  have mkSumBasis : ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
      [Module R V₁] [IsScalarTower R F V₁] [Module R V₂] [IsScalarTower R F V₂]
      [Module R V₃] [IsScalarTower R F V₃]
      (L₁ : Submodule R V₁) (L₂ : Submodule R V₂) (L₃ : Submodule R V₃)
      (hfx : ∀ x, f x ∈ L₂ ↔ x ∈ L₁)
      (hgz : ∀ z ∈ L₃, ∃ y ∈ L₂, g y = z)
      (hgy : ∀ y ∈ L₂, g y ∈ L₃)
      {ι₁ ι₃ : Type} [Fintype ι₁] [Fintype ι₃]
      (u₁ : Module.Basis ι₁ R L₁) (u₃ : Module.Basis ι₃ R L₃),
      ∃ (lift : ι₃ → L₂) (u₂ : Module.Basis (ι₁ ⊕ ι₃) R L₂),
        (∀ k, g (lift k : V₂) = (u₃ k : V₃)) ∧
        (∀ a, (u₂ (Sum.inl a) : V₂) = f (u₁ a : V₁)) ∧
        (∀ b, (u₂ (Sum.inr b) : V₂) = (lift b : V₂)) := by
    intro R _ _ _ _ _ _ _ _ _ L₁ L₂ L₃ hfx hgz hgy ι₁ ι₃ _ _ u₁ u₃
    choose lft hlft_mem hlft_g using fun k : ι₃ => hgz (u₃ k : V₃) (u₃ k).2
    let v : ι₁ ⊕ ι₃ → L₂ := Sum.elim
      (fun a => ⟨f (u₁ a : V₁), (hfx _).mpr (u₁ a).2⟩)
      (fun b => ⟨lft b, hlft_mem b⟩)
    have hfg_zero : ∀ x : V₁, g (f x) = 0 := fun x =>
      LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f x)
    have hli : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]; intro α hα
      rw [Fintype.sum_sum_type] at hα
      have hval := congrArg (fun w : L₂ => g (w : V₂)) hα
      simp only [ZeroMemClass.coe_zero,
        map_zero, v, Sum.elim_inl, Sum.elim_inr] at hval
      have hval' : ∑ b : ι₃, α (Sum.inr b) • u₃ b = 0 := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
        have h1 : ∀ a : ι₁, g (α (Sum.inl a) • f (u₁ a : V₁)) = 0 := fun a => by
          rw [← algebraMap_smul F, map_smul, hfg_zero, smul_zero]
        have h2 : ∀ b : ι₃, g (α (Sum.inr b) • lft b) = α (Sum.inr b) • (u₃ b : V₃) := fun b => by
          rw [← algebraMap_smul F, map_smul, hlft_g b, algebraMap_smul]
        simpa [h1, h2] using hval
      have hinr : ∀ b : ι₃, α (Sum.inr b) = 0 :=
        Fintype.linearIndependent_iff.mp u₃.linearIndependent _ hval'
      have hα' : ∑ a : ι₁, α (Sum.inl a) • u₁ a = 0 := by
        apply Subtype.ext
        apply hf
        have := congrArg Subtype.val hα
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          v, Sum.elim_inl, Sum.elim_inr, hinr, zero_smul, Finset.sum_const_zero, add_zero] at this

        rw [ZeroMemClass.coe_zero, map_zero, ← this, AddSubmonoidClass.coe_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [SetLike.val_smul, ← algebraMap_smul F, map_smul, algebraMap_smul]
      have hinl : ∀ a : ι₁, α (Sum.inl a) = 0 :=
        Fintype.linearIndependent_iff.mp u₁.linearIndependent _ hα'
      rintro (a | b)
      · exact hinl a
      · exact hinr b
    have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
      rintro ⟨y, hy⟩ _
      let gy : L₃ := ⟨g y, hgy y hy⟩
      let y' : L₂ := ⟨y, hy⟩ - ∑ b : ι₃, u₃.repr gy b • v (Sum.inr b)
      have hgy' : g (y' : V₂) = 0 := by
        simp only [y', Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
          map_sub, map_sum, v, Sum.elim_inr]
        have h2 : ∑ b : ι₃, g (u₃.repr gy b • lft b) = g y := by
          have : ∑ b : ι₃, g (u₃.repr gy b • lft b) = ∑ b : ι₃, u₃.repr gy b • (u₃ b : V₃) :=
            Finset.sum_congr rfl fun b _ => by
              rw [← algebraMap_smul F, map_smul, hlft_g b, algebraMap_smul]
          rw [this]
          have hsr := congrArg Subtype.val (u₃.sum_repr gy)
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hsr
        rw [h2, sub_self]
      rcases hex ▸ LinearMap.mem_ker.mpr hgy' with ⟨x, hfx_eq⟩
      have hx1 : x ∈ L₁ := (hfx x).mp (hfx_eq.symm ▸ y'.2)
      have hy'_eq : y' = ∑ a : ι₁, u₁.repr ⟨x, hx1⟩ a • v (Sum.inl a) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, v, Sum.elim_inl, ← hfx_eq]
        have := congrArg (fun w : L₁ => f (w : V₁)) (u₁.sum_repr ⟨x, hx1⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum] at this
        rw [← this]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← algebraMap_smul F, map_smul, algebraMap_smul]
      have htot : (⟨y, hy⟩ : L₂) = y' + ∑ b : ι₃, u₃.repr gy b • v (Sum.inr b) := by simp [y']
      rw [htot, hy'_eq]
      exact Submodule.add_mem _
        (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
        (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩))
    exact ⟨fun b => ⟨lft b, hlft_mem b⟩, Module.Basis.mk hli hsp, hlft_g,
      fun a => by simp [v], fun b => by simp [v]⟩
  rcases mkSumBasis P₁.LR P₂.LR P₃.LR hfR hgR hgR' b₁ b₃ with ⟨lb, b₂, hlb_g, hb₂_l, hb₂_r⟩
  rcases mkSumBasis P₁.LO P₂.LO P₃.LO hfO hgO hgO' c₁ c₃ with ⟨lc, c₂, hlc_g, hc₂_l, hc₂_r⟩
  rcases isFBasis_of_subring_basis P₂.LR P₂.spanR b₂ with ⟨hlib, hspb⟩
  rcases isFBasis_of_subring_basis P₂.LO P₂.spanO c₂ with ⟨hlic, hspc⟩
  let bF₂ := Module.Basis.mk hlib hspb.ge
  let cF₂ := Module.Basis.mk hlic hspc.ge
  rw [latticeParity_spec i P₂ b₂ bF₂ (fun _ => by simp [bF₂]) c₂ cF₂ (fun _ => by simp [cF₂]),
    latticeParity_spec i P₁ b₁ bF₁ hb₁ c₁ cF₁ hc₁,
    latticeParity_spec i P₃ b₃ bF₃ hb₃ c₃ cF₃ hc₃]
  -- Identify the 4 blocks of `cF₂.toMatrix bF₂`!
  let M := cF₂.toMatrix bF₂
  have hfg0 : ∀ x : V₁, g (f x) = 0 := fun x =>
    LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f x)
  have h11 : ∀ a₁ a₂, M (Sum.inl a₁) (Sum.inl a₂) = (cF₁.toMatrix bF₁) a₁ a₂ := by
    intro a₁ a₂
    have hrep : bF₂ (Sum.inl a₂) = ∑ a, (cF₁.repr (bF₁ a₂) a) • cF₂ (Sum.inl a) := by
      simp only [bF₂, cF₂, Module.Basis.mk_apply, hb₂_l, hc₂_l, ← hb₁, ← hc₁, ← map_smul, ← map_sum,
        cF₁.sum_repr]
    have := congrArg (fun w => cF₂.repr w (Sum.inl a₁)) hrep
    simpa [M, Module.Basis.toMatrix_apply, map_sum, map_smul, Finsupp.single_apply] using this
  have h21 : ∀ b a, M (Sum.inr b) (Sum.inl a) = 0 := by
    intro b a
    have hrep : bF₂ (Sum.inl a) = ∑ k, (cF₁.repr (bF₁ a) k) • cF₂ (Sum.inl k) := by
      simp only [bF₂, cF₂, Module.Basis.mk_apply, hb₂_l, hc₂_l, ← hb₁, ← hc₁, ← map_smul, ← map_sum,
        cF₁.sum_repr]
    have := congrArg (fun w => cF₂.repr w (Sum.inr b)) hrep
    simpa [M, Module.Basis.toMatrix_apply, map_sum, map_smul, Finsupp.single_apply] using this
  have h22 : ∀ d₁ d₂, M (Sum.inr d₁) (Sum.inr d₂) = (cF₃.toMatrix bF₃) d₁ d₂ := by
    intro d₁ d₂
    have hsum := cF₂.sum_repr (bF₂ (Sum.inr d₂))
    rw [Fintype.sum_sum_type] at hsum
    have hgsum := congrArg g hsum
    simp only [map_add, map_sum, map_smul, bF₂, cF₂, Module.Basis.mk_apply, hb₂_r, hc₂_l, hc₂_r,
      hfg0, smul_zero, Finset.sum_const_zero, zero_add, hlb_g, hlc_g, ← hb₃, ← hc₃] at hgsum
    have := congrArg (fun w => cF₃.repr w d₁) hgsum
    rw [map_sum, Finsupp.finsetSum_apply] at this
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    have hbeq : bF₂ (Sum.inr d₂) = (lb d₂ : V₂) := (Module.Basis.mk_apply hlib hspb.ge (Sum.inr d₂)).trans (hb₂_r d₂)
    simp only [M, Module.Basis.toMatrix_apply, hbeq]
    exact this
  have hblocks : M = Matrix.fromBlocks (cF₁.toMatrix bF₁)
      (fun a d => M (Sum.inl a) (Sum.inr d)) 0 (cF₃.toMatrix bF₃) := by
    ext (a | d) (a' | d')
    · exact h11 a a'
    · rfl
    · exact h21 d a'
    · exact h22 d d'
  have hdet : M.det = (cF₁.toMatrix bF₁).det * (cF₃.toMatrix bF₃).det := by
    rw [hblocks]; exact Matrix.det_fromBlocks_zero₂₁ (cF₁.toMatrix bF₁) _ (cF₃.toMatrix bF₃)
  rw [hdet, viMod2_mul i (IsUnit.of_mul_eq_one (bF₁.toMatrix cF₁).det (by simp [← Matrix.det_mul])).ne_zero
    (IsUnit.of_mul_eq_one (bF₃.toMatrix cF₃).det (by simp [← Matrix.det_mul])).ne_zero]

/-! ### Polynomial matrix cokernel lattices `cokerPair i M` -/

/-- `R`-linear action of a polynomial matrix `M ∈ M_r(R[X])` on `Fin r → R[X]`. -/
noncomputable def polyMatMap {R : Type} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial R)) :
    (Fin r → Polynomial R) →ₗ[R] (Fin r → Polynomial R) where
  toFun v a := ∑ b : Fin r, M a b * v b
  map_add' v w := by ext a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext a; simp [smul_eq_mul, Finset.mul_sum]

/-- Push a polynomial matrix `M ∈ M_r(B[X])` along a ring hom `φ : B →+* R`. -/
noncomputable def mapPolyMat {R : Type} [CommRing R] {r : ℕ} (φ : Bring →+* R)
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : Matrix (Fin r) (Fin r) (Polynomial R) :=
  fun a b => (M a b).map φ

/-- A polynomial matrix `M ∈ M_r(B[X])` is `X`-invertible if `M * M' = M' * M = X^L • 1` for some
`M' ∈ M_r(B[X])` and `L : ℕ`. -/
def IsXInv {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial Bring)) : Prop :=
  ∃ (L : ℕ) (M' : Matrix ι ι (Polynomial Bring)),
    M * M' = (X ^ L : Polynomial Bring) • (1 : Matrix ι ι (Polynomial Bring)) ∧
    M' * M = (X ^ L : Polynomial Bring) • (1 : Matrix ι ι (Polynomial Bring))

lemma mapPolyMat_mul {R : Type} [CommRing R] {r : ℕ} (φ : Bring →+* R)
    (M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial Bring)) :
    mapPolyMat φ (M₁ * M₂) = mapPolyMat φ M₁ * mapPolyMat φ M₂ := by
  ext a b; simp [mapPolyMat, Matrix.mul_apply, Polynomial.map_sum, Polynomial.map_mul]

lemma polyMatMap_comp {R : Type} [CommRing R] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial R)) (v : Fin r → Polynomial R) :
    polyMatMap M₁ (polyMatMap M₂ v) = polyMatMap (M₁ * M₂) v := by
  funext a; simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma polyMatMap_Xpow {R : Type} [CommRing R] {r : ℕ} (L : ℕ) (v : Fin r → Polynomial R) :
    polyMatMap ((X ^ L : Polynomial R) • (1 : Matrix (Fin r) (Fin r) (Polynomial R))) v =
      fun a => X ^ L * v a := by
  ext a; simp [polyMatMap, Matrix.one_apply]

/-- Cokernel `F`-space `(Fin r → F[X]) ⧸ range (polyMatMap (mapPolyMat BtoF M))`. -/
abbrev CokerSpace {r : ℕ} (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : Type :=
  (Fin r → Polynomial F) ⧸ LinearMap.range (polyMatMap (mapPolyMat BtoF M))

noncomputable local instance instModOviCoker (i : ℕ) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : Module (Ovi i) (CokerSpace M) :=
  Submodule.Quotient.module' _

local instance instTowerOviCoker (i : ℕ) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : IsScalarTower (Ovi i) F (CokerSpace M) :=
  Submodule.Quotient.isScalarTower _ _

noncomputable local instance instModR0Coker {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : Module R0 (CokerSpace M) :=
  Submodule.Quotient.module' _

local instance instTowerR0Coker {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) : IsScalarTower R0 F (CokerSpace M) :=
  Submodule.Quotient.isScalarTower _ _

/-- Canonical lattice projection `(Fin r → R[X]) →ₗ[R] CokerSpace M`. -/
noncomputable def cokerProj {R : Type} [CommRing R] [Algebra R F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) :
    (Fin r → Polynomial R) →ₗ[R] CokerSpace M where
  toFun v := Submodule.Quotient.mk (fun a => (v a).map (algebraMap R F))
  map_add' v w := by
    rw [← Submodule.Quotient.mk_add]; congr 1; ext a; simp [Polynomial.map_add]
  map_smul' c v := by
    let q : CokerSpace M := Submodule.Quotient.mk (fun a => (v a).map (algebraMap R F))
    change Submodule.Quotient.mk _ = c • q
    rw [← algebraMap_smul F c q]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk (algebraMap R F c • fun a => (v a).map (algebraMap R F))
    congr 1; ext a n
    simp [Polynomial.coeff_map, Algebra.smul_def]

/-- Exact kernel characterization: for `R ⊆ F` (injective `algebraMap`) and `M` `X`-invertible
over `B`, `cokerProj M v = 0 ↔ v ∈ range (polyMatMap (mapPolyMat φ M))`! -/
lemma cokerProj_eq_zero_iff {R : Type} [CommRing R] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F))
    (φ : Bring →+* R) (hφ : (algebraMap R F).comp φ = BtoF)
    {r : ℕ} {M : Matrix (Fin r) (Fin r) (Polynomial Bring)} (hM : IsXInv M)
    (v : Fin r → Polynomial R) :
    cokerProj (R := R) M v = 0 ↔ v ∈ LinearMap.range (polyMatMap (mapPolyMat φ M)) := by
  have hmap_eq : ∀ N : Matrix (Fin r) (Fin r) (Polynomial Bring),
      mapPolyMat BtoF N = fun a b => (mapPolyMat φ N a b).map (algebraMap R F) := fun N => by
    ext a b n; simp [mapPolyMat, ← hφ]
  constructor
  · intro h0
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨w, hw⟩
    rcases hM with ⟨L, M', _, hM'M⟩
    -- Apply `M'` to `M w = v`: `(X^L) * w a = (M' v) a`, so all coeffs of `w a` lie in `range (algebraMap R F)`!
    let uR : Fin r → Polynomial R := polyMatMap (mapPolyMat φ M') v
    have hXLw : ∀ a : Fin r, X ^ L * w a = (uR a).map (algebraMap R F) := by
      have h1 := congrArg (polyMatMap (mapPolyMat BtoF M')) hw
      rw [polyMatMap_comp, ← mapPolyMat_mul, hM'M] at h1
      have hsm : mapPolyMat BtoF ((X ^ L : Polynomial Bring) • 1) =
          (X ^ L : Polynomial F) • (1 : Matrix (Fin r) (Fin r) (Polynomial F)) := by
        ext a b; simp [mapPolyMat, Matrix.one_apply, apply_ite (Polynomial.map BtoF : Polynomial Bring → Polynomial F)]
      rw [hsm, polyMatMap_Xpow] at h1
      intro a
      have ha := congrFun h1 a
      rw [ha]; simp [uR, polyMatMap, hmap_eq, Polynomial.map_sum, Polynomial.map_mul]
    have hw_in_R : ∀ (a : Fin r) (n : ℕ), ∃ c : R, algebraMap R F c = (w a).coeff n := fun a n =>
      ⟨(uR a).coeff (L + n), by
        have := congrArg (fun p : Polynomial F => p.coeff (n + L)) (hXLw a)
        rw [Polynomial.coeff_X_pow_mul, add_comm n L] at this
        simpa using this.symm⟩
    choose cfn hcfn using hw_in_R
    let wR : Fin r → Polynomial R := fun a =>
      ∑ n ∈ (w a).support, Polynomial.monomial n (cfn a n)
    have hwR_map : ∀ a, (wR a).map (algebraMap R F) = w a := fun a => by
      ext n
      simp only [wR, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq']
      split_ifs with hn
      · exact hcfn a n
      · simp [Polynomial.notMem_support_iff.mp hn]
    refine ⟨wR, ?_⟩
    ext a n; apply hinj
    have := congrArg (fun f : Fin r → Polynomial F => (f a).coeff n) hw
    simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, hmap_eq, ← hwR_map,
      ← Polynomial.map_mul, ← Polynomial.map_sum, Polynomial.coeff_map] at this
    exact this
  · rintro ⟨w, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨fun a => (w a).map (algebraMap R F), ?_⟩
    ext a; simp [polyMatMap, hmap_eq, Polynomial.map_sum, Polynomial.map_mul]

/-- Every `v ∈ Fin r → R[X]` is congruent modulo `range (polyMatMap M_R)` to a vector of degrees `< L`. -/
lemma coker_fg_and_span {R : Type} [CommRing R] [Algebra R F]
    (φ : Bring →+* R) (hφ : (algebraMap R F).comp φ = BtoF)
    {r : ℕ} {M : Matrix (Fin r) (Fin r) (Polynomial Bring)} (hM : IsXInv M) :
    (LinearMap.range (cokerProj (R := R) M)).FG ∧
      Submodule.span F (LinearMap.range (cokerProj (R := R) M) : Set (CokerSpace M)) = ⊤ := by
  rcases hM with ⟨L, M', hMM', _⟩
  let gen : Fin r × Fin L → CokerSpace M := fun ⟨a, k⟩ =>
    cokerProj (R := R) M (Pi.single a (X ^ (k : ℕ)))
  have hXpow_zero : ∀ (S : Type) [CommRing S] [Algebra S F]
      (ψ : Bring →+* S) (hψ : (algebraMap S F).comp ψ = BtoF)
      (a : Fin r) (m : ℕ), L ≤ m →
      cokerProj (R := S) M (Pi.single a (X ^ m)) = 0 := by
    intro S _ _ ψ hψ a m hm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let v : Fin r → Polynomial F := Pi.single a (X ^ (m - L))
    refine ⟨polyMatMap (mapPolyMat BtoF M') v, ?_⟩
    rw [polyMatMap_comp, ← mapPolyMat_mul, hMM']
    have hsm : mapPolyMat BtoF ((X ^ L : Polynomial Bring) • 1) =
        (X ^ L : Polynomial F) • (1 : Matrix (Fin r) (Fin r) (Polynomial F)) := by
      ext i j; simp [mapPolyMat, Matrix.one_apply, apply_ite (Polynomial.map BtoF : Polynomial Bring → Polynomial F)]
    rw [hsm, polyMatMap_Xpow]
    ext i
    by_cases hia : i = a
    · subst hia; simp [v, ← pow_add, Nat.add_sub_of_le hm]
    · simp [v, Pi.single_eq_of_ne hia]
  have hle : LinearMap.range (cokerProj (R := R) M) ≤ Submodule.span R (Set.range gen) := by
    rintro _ ⟨v, rfl⟩
    have hv : v = ∑ a : Fin r, Pi.single a (v a) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    induction (v a) using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Pi.single_add, map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | monomial m c =>
      have hsc : (Pi.single a (Polynomial.monomial m c) : Fin r → Polynomial R) =
          c • Pi.single a (X ^ m) := by
        ext i; by_cases hia : i = a
        · subst hia; simp [← C_mul_X_pow_eq_monomial, Algebra.smul_def]
        · simp [Pi.single_eq_of_ne hia]
      rw [hsc, map_smul]
      by_cases hm : m < L
      · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(a, ⟨m, hm⟩), rfl⟩)
      · rw [hXpow_zero R φ hφ a m (le_of_not_gt hm), smul_zero]; exact Submodule.zero_mem _
  have hge : Submodule.span R (Set.range gen) ≤ LinearMap.range (cokerProj (R := R) M) := by
    rw [Submodule.span_le]; rintro _ ⟨⟨a, k⟩, rfl⟩; exact ⟨_, rfl⟩
  refine ⟨⟨Finset.univ.image gen, by simpa using le_antisymm hge hle⟩, ?_⟩
  rw [eq_top_iff]
  intro q _
  rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
  have hv : v = ∑ a : Fin r, Pi.single a (v a) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  have hmk : ∀ w : Fin r → Polynomial F,
      (Submodule.Quotient.mk w : CokerSpace M) = cokerProj (R := F) M w := fun w => by
    apply congrArg Submodule.Quotient.mk; ext a; simp
  rw [hmk]
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  induction (v a) using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [Pi.single_add, map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | monomial m c =>
    have hsc : (Pi.single a (Polynomial.monomial m c) : Fin r → Polynomial F) =
        c • Pi.single a (X ^ m) := by
      ext i; by_cases hia : i = a
      · subst hia; simp [← C_mul_X_pow_eq_monomial, Algebra.smul_def]
      · simp [Pi.single_eq_of_ne hia]
    rw [hsc, map_smul]
    by_cases hm : m < L
    · refine Submodule.smul_mem _ c (Submodule.subset_span ⟨Pi.single a (X ^ m), ?_⟩)
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; ext i; by_cases hia : i = a
      · subst hia; simp
      · simp [Pi.single_eq_of_ne hia]
    · rw [hXpow_zero F BtoF rfl a m (le_of_not_gt hm), smul_zero]; exact Submodule.zero_mem _

lemma finiteDim_CokerSpace {r : ℕ} {M : Matrix (Fin r) (Fin r) (Polynomial Bring)} (hM : IsXInv M) :
    FiniteDimensional F (CokerSpace M) := by
  rcases coker_fg_and_span (R := R0) Bring.subtype rfl hM with ⟨⟨s, hs⟩, hsp⟩
  refine Module.finite_def.mpr ⟨s, ?_⟩
  rw [← hsp, ← hs]
  apply le_antisymm (Submodule.span_mono (Submodule.subset_span))
  rw [Submodule.span_le]; intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a y _ hy => rw [← algebraMap_smul F]; exact Submodule.smul_mem _ _ hy

noncomputable def BtoOvi (i : ℕ) : Bring →+* Ovi i where
  toFun b := ⟨BtoF b, b.2 i⟩
  map_zero' := Subtype.ext (map_zero BtoF)
  map_one' := Subtype.ext (map_one BtoF)
  map_add' a b := Subtype.ext (map_add BtoF a b)
  map_mul' a b := Subtype.ext (map_mul BtoF a b)

noncomputable def cokerPair (i : ℕ) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) (hM : IsXInv M) :
    LatticePair i (CokerSpace M) :=
  letI : FiniteDimensional F (CokerSpace M) := finiteDim_CokerSpace hM
  { LR := LinearMap.range (cokerProj (R := R0) M)
    LO := LinearMap.range (cokerProj (R := Ovi i) M)
    fgR := (coker_fg_and_span (R := R0) Bring.subtype rfl hM).1
    fgO := (coker_fg_and_span (R := Ovi i) (BtoOvi i) rfl hM).1
    spanR := (coker_fg_and_span (R := R0) Bring.subtype rfl hM).2
    spanO := (coker_fg_and_span (R := Ovi i) (BtoOvi i) rfl hM).2 }

noncomputable def matParity (i : ℕ) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)) (hM : IsXInv M) : ZMod 2 :=
  @latticeParity i (CokerSpace M) _ _ _ _ _ _ (finiteDim_CokerSpace hM) (cokerPair i M hM)

lemma isXInv_mul {r : ℕ} {M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial Bring)}
    (h₁ : IsXInv M₁) (h₂ : IsXInv M₂) : IsXInv (M₁ * M₂) := by
  rcases h₁ with ⟨L₁, N₁, h1a, h1b⟩
  rcases h₂ with ⟨L₂, N₂, h2a, h2b⟩
  refine ⟨L₁ + L₂, N₂ * N₁, ?_, ?_⟩
  · calc M₁ * M₂ * (N₂ * N₁) = M₁ * (M₂ * N₂) * N₁ := by simp only [Matrix.mul_assoc]
      _ = (X ^ L₂ : Polynomial Bring) • (M₁ * N₁) := by rw [h2a]; simp
      _ = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by rw [h1a, smul_smul, pow_add, mul_comm]
  · calc N₂ * N₁ * (M₁ * M₂) = N₂ * (N₁ * M₁) * M₂ := by simp only [Matrix.mul_assoc]
      _ = (X ^ L₁ : Polynomial Bring) • (N₂ * M₂) := by rw [h1b]; simp
      _ = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by rw [h2b, smul_smul, pow_add]

/-- Multiplicativity: `matParity i (M₁ * M₂) = matParity i M₁ + matParity i M₂`! -/
lemma matParity_mul (i : ℕ) {r : ℕ}
    {M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial Bring)}
    (h₁ : IsXInv M₁) (h₂ : IsXInv M₂) :
    matParity i (M₁ * M₂) (isXInv_mul h₁ h₂) = matParity i M₁ h₁ + matParity i M₂ h₂ := by
  have : FiniteDimensional F (CokerSpace M₁) := finiteDim_CokerSpace h₁
  have : FiniteDimensional F (CokerSpace M₂) := finiteDim_CokerSpace h₂
  have : FiniteDimensional F (CokerSpace (M₁ * M₂)) := finiteDim_CokerSpace (isXInv_mul h₁ h₂)
  -- `M₁` is injective on `Fin r → S[X]` for any domain `S`!
  have hM₁_inj : ∀ {S : Type} [CommRing S] [IsDomain S] (ψ : Bring →+* S),
      Function.Injective (polyMatMap (mapPolyMat ψ M₁)) := by
    intro S _ _ ψ v₁ v₂ heq
    rcases h₁ with ⟨L₁, N₁, _, hN₁M₁⟩
    have h := congrArg (polyMatMap (mapPolyMat ψ N₁)) heq
    rw [polyMatMap_comp, polyMatMap_comp, ← mapPolyMat_mul, hN₁M₁] at h
    have hsm : mapPolyMat ψ ((X ^ L₁ : Polynomial Bring) • 1) =
        (X ^ L₁ : Polynomial S) • (1 : Matrix (Fin r) (Fin r) (Polynomial S)) := by
      ext a b; simp [mapPolyMat, Matrix.one_apply, apply_ite (Polynomial.map ψ)]
    rw [hsm, polyMatMap_Xpow, polyMatMap_Xpow] at h
    funext a
    exact mul_left_cancel₀ (pow_ne_zero L₁ (Polynomial.X_ne_zero (R := S))) (congrFun h a)
  let f : CokerSpace M₂ →ₗ[F] CokerSpace (M₁ * M₂) :=
    Submodule.mapQ _ _ (polyMatMap (mapPolyMat BtoF M₁)) (by
      rintro _ ⟨w, rfl⟩
      exact ⟨w, by rw [polyMatMap_comp, mapPolyMat_mul]⟩)
  let g : CokerSpace (M₁ * M₂) →ₗ[F] CokerSpace M₁ :=
    Submodule.mapQ _ _ LinearMap.id (by
      rintro _ ⟨w, rfl⟩
      exact ⟨polyMatMap (mapPolyMat BtoF M₂) w, by rw [polyMatMap_comp, mapPolyMat_mul]; rfl⟩)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp hq with ⟨w, hw⟩
    rw [mapPolyMat_mul, ← polyMatMap_comp] at hw
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, hM₁_inj BtoF hw⟩
  have hg_surj : Function.Surjective g := fun q => by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hex : LinearMap.range f = LinearMap.ker g := by
    ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    constructor
    · rintro ⟨q₂, hq₂⟩
      rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨v₂, rfl⟩
      rw [LinearMap.mem_ker, ← hq₂]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v₂, rfl⟩
    · intro hker
      rcases (Submodule.Quotient.mk_eq_zero _).mp hker with ⟨v₂, rfl⟩
      exact ⟨Submodule.Quotient.mk v₂, rfl⟩
  -- Lattice exactness for any subring `R ⊆ F`!
  have hlat : ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
      (hinj : Function.Injective (algebraMap R F))
      (ψ : Bring →+* R) (hψ : (algebraMap R F).comp ψ = BtoF),
      (∀ x : CokerSpace M₂, f x ∈ LinearMap.range (cokerProj (R := R) (M₁ * M₂)) ↔
        x ∈ LinearMap.range (cokerProj (R := R) M₂)) ∧
      (∀ z ∈ LinearMap.range (cokerProj (R := R) M₁),
        ∃ y ∈ LinearMap.range (cokerProj (R := R) (M₁ * M₂)), g y = z) ∧
      (∀ y ∈ LinearMap.range (cokerProj (R := R) (M₁ * M₂)),
        g y ∈ LinearMap.range (cokerProj (R := R) M₁)) := by
    intro R _ _ _ hinj ψ hψ
    have hmap_comm : ∀ v : Fin r → Polynomial R,
        f (cokerProj (R := R) M₂ v) = cokerProj (R := R) (M₁ * M₂) (polyMatMap (mapPolyMat ψ M₁) v) := by
      intro v; apply congrArg Submodule.Quotient.mk
      ext a; simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
        Polynomial.map_mul, mapPolyMat, Polynomial.map_map, hψ]
    refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨w, hw⟩
      have hgx : g (f x) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f x)
      rw [← hw] at hgx
      have hw0 : cokerProj (R := R) M₁ w = 0 := hgx
      rcases (cokerProj_eq_zero_iff hinj ψ hψ h₁ w).mp hw0 with ⟨v, rfl⟩
      rw [← hmap_comm v] at hw
      exact ⟨v, hf_inj hw⟩
    · rintro ⟨v, rfl⟩; exact ⟨_, (hmap_comm v).symm⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨cokerProj (R := R) (M₁ * M₂) v, ⟨v, rfl⟩, rfl⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩
  rcases hlat (IsFractionRing.injective R0 F) Bring.subtype rfl with ⟨hfR, hgR, hgR'⟩
  rcases hlat Subtype.val_injective (BtoOvi i) rfl with ⟨hfO, hgO, hgO'⟩
  rw [add_comm]
  exact latticeParity_exact i (cokerPair i M₂ h₂) (cokerPair i (M₁ * M₂) (isXInv_mul h₁ h₂))
    (cokerPair i M₁ h₁) f g hf_inj hg_surj hex hfR hgR hgR' hfO hgO hgO'

/-- Scalar matrix `X^N • 1_r` has `matParity = 0`! -/
lemma isXInv_Xpow (r N : ℕ) :
    IsXInv ((X ^ N : Polynomial Bring) • (1 : Matrix (Fin r) (Fin r) (Polynomial Bring))) :=
  ⟨N, 1, by simp, by simp⟩

lemma matParity_Xpow (i r N : ℕ) :
    matParity i ((X ^ N : Polynomial Bring) • (1 : Matrix (Fin r) (Fin r) (Polynomial Bring)))
      (isXInv_Xpow r N) = 0 := by
  let M := (X ^ N : Polynomial Bring) • (1 : Matrix (Fin r) (Fin r) (Polynomial Bring))
  have hM : IsXInv M := isXInv_Xpow r N
  have : FiniteDimensional F (CokerSpace M) := finiteDim_CokerSpace hM
  -- Explicit simultaneous basis `Pi.single a (X ^ k)` for `(a, k) : Fin r × Fin N` over `R0`, `Ovi i`, and `F`!
  have mkB : ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
      (hinj : Function.Injective (algebraMap R F))
      (ψ : Bring →+* R) (hψ : (algebraMap R F).comp ψ = BtoF),
      ∃ b : Module.Basis (Fin r × Fin N) R (LinearMap.range (cokerProj (R := R) M)),
        ∀ p : Fin r × Fin N, (b p : CokerSpace M) =
          Submodule.Quotient.mk (Pi.single p.1 (X ^ (p.2 : ℕ))) := by
    intro R _ _ _ hinj ψ hψ
    let v : Fin r × Fin N → LinearMap.range (cokerProj (R := R) M) := fun p =>
      ⟨cokerProj (R := R) M (Pi.single p.1 (X ^ (p.2 : ℕ))), _, rfl⟩
    have hli : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]; intro α hα
      have h0 : cokerProj (R := R) M
          (∑ p : Fin r × Fin N, α p • (Pi.single p.1 (X ^ (p.2 : ℕ)) : Fin r → Polynomial R)) = 0 := by
        simpa [v, map_sum, map_smul] using congrArg Subtype.val hα
      rcases (cokerProj_eq_zero_iff hinj ψ hψ hM _).mp h0 with ⟨w, hw⟩
      have hsm : mapPolyMat ψ M = (X ^ N : Polynomial R) • 1 := by
        ext a b; simp [M, mapPolyMat, Matrix.one_apply, apply_ite (Polynomial.map ψ)]
      rw [hsm, polyMatMap_Xpow] at hw
      intro ⟨a, k⟩
      have hc := congrArg (fun f : Fin r → Polynomial R => (f a).coeff (k : ℕ)) hw
      have hlhs : (X ^ N * w a).coeff (k : ℕ) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']; exact if_neg (not_le_of_gt k.2)
      rw [hlhs] at hc
      have hc' : ∑ b : Fin r × Fin N, (if a = b.1 then α b • (X : Polynomial R) ^ (b.2 : ℕ) else 0).coeff (k : ℕ) = 0 := by
        simpa [Finset.sum_apply, Polynomial.finsetSum_coeff, Pi.single_apply] using hc.symm
      rw [Finset.sum_eq_single (a, k)] at hc'
      · simpa [Polynomial.coeff_X_pow] using hc'
      · rintro ⟨a', k'⟩ _ hne
        by_cases ha : a = a'
        · subst ha
          have hk : (k : ℕ) ≠ (k' : ℕ) := fun h => hne (Prod.ext rfl (Fin.ext h.symm))
          rw [if_pos rfl, Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg hk, smul_zero]
        · rw [if_neg ha, Polynomial.coeff_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
      rintro ⟨_, u, rfl⟩ _
      -- Replace each `u a` by `u a %ₘ X^N`!
      let u' : Fin r → Polynomial R := fun a =>
        ∑ k : Fin N, C ((u a).coeff k) * X ^ (k : ℕ)
      have hdiff : cokerProj (R := R) M u = cokerProj (R := R) M u' := by
        rw [← sub_eq_zero, ← map_sub, cokerProj_eq_zero_iff hinj ψ hψ hM]
        have hsm : mapPolyMat ψ M = (X ^ N : Polynomial R) • 1 := by
          ext a b; simp [M, mapPolyMat, Matrix.one_apply, apply_ite (Polynomial.map ψ)]
        rw [hsm]
        have hdvd : ∀ a : Fin r, ∃ q : Polynomial R, X ^ N * q = u a - u' a := fun a => by
          refine ⟨∑ m ∈ (u a).support.filter (fun m => N ≤ m),
            Polynomial.monomial (m - N) ((u a).coeff m), ?_⟩
          ext m
          simp only [Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub, u',
            Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          split_ifs with hNm
          · have hr : (∑ x : Fin N, if m = (x : ℕ) then (u a).coeff x else 0) = 0 :=
              Finset.sum_eq_zero fun x _ => if_neg (by omega)
            rw [hr, sub_zero]
            by_cases hum : (u a).coeff m = 0
            · rw [hum]; refine Finset.sum_eq_zero fun x hx => ?_
              have hx1 : (u a).coeff x ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hx).1
              have hx2 : N ≤ x := (Finset.mem_filter.mp hx).2
              exact if_neg (fun h => hx1 (by rwa [show x = m by omega]))
            · symm; rw [Finset.sum_eq_single m]
              · simp
              · intro x hx hxm; exact if_neg (by have := (Finset.mem_filter.mp hx).2; omega)
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hum, hNm⟩))
          · have hlt : m < N := lt_of_not_ge hNm
            symm; rw [Finset.sum_eq_single (⟨m, hlt⟩ : Fin N)]
            · simp
            · intro x _ hxm; exact if_neg (fun h => hxm (Fin.ext h.symm))
            · intro h; exact False.elim (h (Finset.mem_univ _))
        choose qf hqf using hdvd
        exact ⟨qf, by rw [polyMatMap_Xpow]; funext a; exact hqf a⟩
      have heq : (⟨cokerProj (R := R) M u, u, rfl⟩ : LinearMap.range (cokerProj (R := R) M)) =
          ∑ p : Fin r × Fin N, (u p.1).coeff (p.2 : ℕ) • v p := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, v, ← map_smul, ← map_sum, hdiff]
        apply congrArg (cokerProj (R := R) M); ext a n; simp [u', Fintype.sum_prod_type, Finset.sum_apply, Pi.single_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [heq]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    refine ⟨Module.Basis.mk hli hsp, fun p => ?_⟩
    rw [Module.Basis.mk_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    apply congrArg Submodule.Quotient.mk; funext a; by_cases hap : a = p.1
    · subst hap; simp
    · simp [Pi.single_eq_of_ne hap]
  rcases mkB (IsFractionRing.injective R0 F) Bring.subtype rfl with ⟨bR, hbR⟩
  rcases mkB Subtype.val_injective (BtoOvi i) rfl with ⟨cO, hcO⟩
  rcases isFBasis_of_subring_basis (cokerPair i M hM).LR (cokerPair i M hM).spanR bR with ⟨hliF, hspF⟩
  let bF := Module.Basis.mk hliF hspF.ge
  have hbF : ∀ p, bF p = (bR p : CokerSpace M) := fun p => by rw [show bF p = (bR p : CokerSpace M) from Module.Basis.mk_apply hliF hspF.ge p]
  have hcF : ∀ p, bF p = (cO p : CokerSpace M) := fun p => by rw [hbF p, hbR p, hcO p]
  change latticeParity i (cokerPair i M hM) = 0
  rw [latticeParity_spec i (cokerPair i M hM) bR bF hbF cO bF hcF,
    Module.Basis.toMatrix_self, Matrix.det_one, viMod2_one]

/-- Block upper-triangular additivity of `matParity` (handles BOTH stabilization `M ⊕ X^N` AND
upper-triangular unipotent matrices in one single lemma!!)! -/
lemma isXInv_fromBlocks_zero₂₁ {r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin r₁) (Fin r₁) (Polynomial Bring)}
    (B₁₂ : Matrix (Fin r₁) (Fin r₂) (Polynomial Bring))
    {A₂ : Matrix (Fin r₂) (Fin r₂) (Polynomial Bring)}
    (h₁ : IsXInv A₁) (h₂ : IsXInv A₂) :
    IsXInv (Matrix.fromBlocks A₁ B₁₂ 0 A₂) := by
  rcases h₁ with ⟨L₁, N₁, h1a, h1b⟩
  rcases h₂ with ⟨L₂, N₂, h2a, h2b⟩
  refine ⟨L₁ + L₂, Matrix.fromBlocks ((X ^ L₂ : Polynomial Bring) • N₁) (-(N₁ * B₁₂ * N₂))
      0 ((X ^ L₁ : Polynomial Bring) • N₂), ?_, ?_⟩
  · have h11 : A₁ * ((X ^ L₂ : Polynomial Bring) • N₁) = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by
      rw [Matrix.mul_smul, h1a, smul_smul, pow_add, mul_comm]
    have h22 : A₂ * ((X ^ L₁ : Polynomial Bring) • N₂) = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by
      rw [Matrix.mul_smul, h2a, smul_smul, pow_add]
    have h12 : A₁ * -(N₁ * B₁₂ * N₂) + B₁₂ * ((X ^ L₁ : Polynomial Bring) • N₂) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1a, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, neg_add_cancel]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, h11, h12, h22, smul_zero]
  · have h11 : ((X ^ L₂ : Polynomial Bring) • N₁) * A₁ = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by
      rw [Matrix.smul_mul, h1b, smul_smul, pow_add, mul_comm]
    have h22 : ((X ^ L₁ : Polynomial Bring) • N₂) * A₂ = (X ^ (L₁ + L₂) : Polynomial Bring) • 1 := by
      rw [Matrix.smul_mul, h2b, smul_smul, pow_add]
    have h12 : ((X ^ L₂ : Polynomial Bring) • N₁) * B₁₂ + -(N₁ * B₁₂ * N₂) * A₂ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc (N₁ * B₁₂) N₂ A₂, h2b, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, add_neg_cancel]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, h11, h12, h22, smul_zero]

/-- Reindex invariance of `matParity` along `e : Fin r₁ ≃ Fin r₂`. -/
lemma isXInv_reindex {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) {M : Matrix ι₁ ι₁ (Polynomial Bring)} (hM : IsXInv M) :
    IsXInv (Matrix.reindex e e M) := by
  rcases hM with ⟨L, M', ha, hb⟩
  refine ⟨L, Matrix.reindex e e M', ?_, ?_⟩
  · refine Matrix.ext fun x y => ?_
    have hxy := congrFun (congrFun ha (e.symm x)) (e.symm y)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hxy ⊢
    rw [← e.symm.sum_comp (fun j => M (e.symm x) j * M' j (e.symm y))] at hxy
    simpa [e.symm.injective.eq_iff] using hxy
  · refine Matrix.ext fun x y => ?_
    have hxy := congrFun (congrFun hb (e.symm x)) (e.symm y)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hxy ⊢
    rw [← e.symm.sum_comp (fun j => M' (e.symm x) j * M j (e.symm y))] at hxy
    simpa [e.symm.injective.eq_iff] using hxy

lemma matParity_reindex (i : ℕ) {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    {M : Matrix (Fin r₁) (Fin r₁) (Polynomial Bring)} (hM : IsXInv M) :
    matParity i (Matrix.reindex e e M) (isXInv_reindex e hM) =
      matParity i M hM := by
  let M₂ := Matrix.reindex e e M
  have hM₂ : IsXInv M₂ := isXInv_reindex e hM
  have : FiniteDimensional F (CokerSpace M) := finiteDim_CokerSpace hM
  have : FiniteDimensional F (CokerSpace M₂) := finiteDim_CokerSpace hM₂
  let φF : (Fin r₁ → Polynomial F) ≃ₗ[F] (Fin r₂ → Polynomial F) :=
    { toFun := fun v x => v (e.symm x)
      invFun := fun w y => w (e y)
      left_inv := fun v => by ext y; simp
      right_inv := fun w => by ext x; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap_range : Submodule.map (φF : (Fin r₁ → Polynomial F) →ₗ[F] _)
      (LinearMap.range (polyMatMap (mapPolyMat BtoF M))) =
      LinearMap.range (polyMatMap (mapPolyMat BtoF M₂)) := by
    ext w; constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨φF u, ?_⟩; ext x; simp [φF, polyMatMap, M₂, mapPolyMat, ← e.sum_comp]
    · rintro ⟨u, rfl⟩
      refine ⟨polyMatMap (mapPolyMat BtoF M) (φF.symm u), ⟨φF.symm u, rfl⟩, ?_⟩
      ext x; simp [φF, polyMatMap, M₂, mapPolyMat, ← e.sum_comp]
  let eqv : CokerSpace M ≃ₗ[F] CokerSpace M₂ :=
    Submodule.Quotient.equiv _ _ φF hmap_range
  rcases exists_fin_lattice_basis (R := R0) (cokerPair i M hM).LR (cokerPair i M hM).fgR
    (cokerPair i M hM).spanR with ⟨bR, bF, hb⟩
  rcases exists_fin_lattice_basis (R := Ovi i) (cokerPair i M hM).LO (cokerPair i M hM).fgO
    (cokerPair i M hM).spanO with ⟨cO, cF, hc⟩
  have hLR : ∀ x : CokerSpace M, eqv x ∈ (cokerPair i M₂ hM₂).LR ↔ x ∈ (cokerPair i M hM).LR := by
    intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨v, rfl⟩
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun y => w (e y), eqv.injective (by simpa [eqv, φF, cokerProj] using hw)⟩
    · rintro ⟨w, hw⟩
      refine ⟨fun y => w (e.symm y), ?_⟩
      exact congrArg eqv hw
  have hLO : ∀ x : CokerSpace M, eqv x ∈ (cokerPair i M₂ hM₂).LO ↔ x ∈ (cokerPair i M hM).LO := by
    intro x; rcases Submodule.Quotient.mk_surjective _ x with ⟨v, rfl⟩
    constructor
    · rintro ⟨w, hw⟩; refine ⟨fun y => w (e y), eqv.injective (by simpa [eqv, φF, cokerProj] using hw)⟩
    · rintro ⟨w, hw⟩; refine ⟨fun y => w (e.symm y), congrArg eqv hw⟩
  let eqvR : (cokerPair i M hM).LR ≃ₗ[R0] (cokerPair i M₂ hM₂).LR :=
    { toFun := fun x => ⟨eqv x.1, (hLR x.1).mpr x.2⟩
      invFun := fun y => ⟨eqv.symm y.1, (hLR _).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (eqv.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eqv.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eqv x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        change eqv (r • x.1) = r • eqv x.1
        rw [← algebraMap_smul F r x.1, ← algebraMap_smul F r (eqv x.1), map_smul]) }
  let eqvO : (cokerPair i M hM).LO ≃ₗ[Ovi i] (cokerPair i M₂ hM₂).LO :=
    { toFun := fun x => ⟨eqv x.1, (hLO x.1).mpr x.2⟩
      invFun := fun y => ⟨eqv.symm y.1, (hLO _).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (eqv.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eqv.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eqv x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        show eqv (algebraMap (Ovi i) F r • x.1) = algebraMap (Ovi i) F r • eqv x.1
        exact map_smul eqv _ _) }
  change latticeParity i (cokerPair i M₂ hM₂) = latticeParity i (cokerPair i M hM)
  rw [latticeParity_spec i (cokerPair i M hM) bR bF hb cO cF hc,
    latticeParity_spec i (cokerPair i M₂ hM₂) (bR.map eqvR) (bF.map eqv)
      (fun k => by simp [eqvR, hb]) (cO.map eqvO) (cF.map eqv) (fun k => by simp [eqvO, hc])]
  congr 1; congr 1; ext a b; simp [Module.Basis.toMatrix_apply]

lemma matParity_fromBlocks_zero₂₁ (i : ℕ) {r₁ r₂ : ℕ}
    {A₁ : Matrix (Fin r₁) (Fin r₁) (Polynomial Bring)}
    (B₁₂ : Matrix (Fin r₁) (Fin r₂) (Polynomial Bring))
    {A₂ : Matrix (Fin r₂) (Fin r₂) (Polynomial Bring)}
    (h₁ : IsXInv A₁) (h₂ : IsXInv A₂) :
    matParity i (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁₂ 0 A₂))
      (isXInv_reindex finSumFinEquiv (isXInv_fromBlocks_zero₂₁ B₁₂ h₁ h₂)) =
      matParity i A₁ h₁ + matParity i A₂ h₂ := by
  let M := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁₂ 0 A₂)
  have hM : IsXInv M := isXInv_reindex finSumFinEquiv (isXInv_fromBlocks_zero₂₁ B₁₂ h₁ h₂)
  have : FiniteDimensional F (CokerSpace A₁) := finiteDim_CokerSpace h₁
  have : FiniteDimensional F (CokerSpace A₂) := finiteDim_CokerSpace h₂
  have : FiniteDimensional F (CokerSpace M) := finiteDim_CokerSpace hM
  let inlF : (Fin r₁ → Polynomial F) →ₗ[F] (Fin (r₁ + r₂) → Polynomial F) :=
    { toFun := fun v k => match finSumFinEquiv.symm k with | Sum.inl a => v a | Sum.inr _ => 0
      map_add' := fun v w => by funext k; rcases h : finSumFinEquiv.symm k with a | b <;> simp [h]
      map_smul' := fun c v => by funext k; rcases h : finSumFinEquiv.symm k with a | b <;> simp [h] }
  let sndF : (Fin (r₁ + r₂) → Polynomial F) →ₗ[F] (Fin r₂ → Polynomial F) :=
    { toFun := fun w b => w (finSumFinEquiv (Sum.inr b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinl_comm : ∀ u : Fin r₁ → Polynomial F,
      inlF (polyMatMap (mapPolyMat BtoF A₁) u) = polyMatMap (mapPolyMat BtoF M) (inlF u) := by
    intro u; ext k
    simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, inlF, M, mapPolyMat,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Equiv.symm_apply_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rcases hk : finSumFinEquiv.symm k with a | b
    · simp [Matrix.reindex_apply, hk]
    · simp [Matrix.reindex_apply, hk]
  have hsnd_comm : ∀ w : Fin (r₁ + r₂) → Polynomial F,
      sndF (polyMatMap (mapPolyMat BtoF M) w) = polyMatMap (mapPolyMat BtoF A₂) (sndF w) := by
    intro w; ext b
    simp [sndF, polyMatMap, M, mapPolyMat, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  let f : CokerSpace A₁ →ₗ[F] CokerSpace M :=
    Submodule.mapQ _ _ inlF (by rintro _ ⟨u, rfl⟩; exact ⟨inlF u, (hinl_comm u).symm⟩)
  let g : CokerSpace M →ₗ[F] CokerSpace A₂ :=
    Submodule.mapQ _ _ sndF (by rintro _ ⟨w, rfl⟩; exact ⟨sndF w, (hsnd_comm w).symm⟩)
  have hA₂_inj : Function.Injective (polyMatMap (mapPolyMat BtoF A₂)) := by
    intro v₁ v₂ heq
    rcases h₂ with ⟨L₂, N₂, _, hN₂⟩
    have h := congrArg (polyMatMap (mapPolyMat BtoF N₂)) heq
    rw [polyMatMap_comp, polyMatMap_comp, ← mapPolyMat_mul, hN₂] at h
    have hsm : mapPolyMat BtoF ((X ^ L₂ : Polynomial Bring) • (1 : Matrix (Fin r₂) (Fin r₂) (Polynomial Bring))) =
        (X ^ L₂ : Polynomial F) • (1 : Matrix (Fin r₂) (Fin r₂) (Polynomial F)) := by
      refine Matrix.ext fun a b => ?_; by_cases hab : a = b <;> simp [hab, mapPolyMat]
    rw [hsm, polyMatMap_Xpow, polyMatMap_Xpow] at h
    funext b; exact mul_left_cancel₀ (pow_ne_zero L₂ Polynomial.X_ne_zero) (congrFun h b)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp hq with ⟨w, hw⟩
    have hsnd : sndF (polyMatMap (mapPolyMat BtoF M) w) = 0 := by
      rw [hw]; ext b; simp [sndF, inlF]
    rw [hsnd_comm] at hsnd
    have hw2 : sndF w = 0 := hA₂_inj (by simpa using hsnd)
    have hweq : w = inlF (fun a => w (finSumFinEquiv (Sum.inl a))) := by
      ext k; rcases hk : finSumFinEquiv.symm k with a | b
      · simp [inlF, ← finSumFinEquiv.eq_symm_apply.mp hk.symm]
      · have := congrFun hw2 b
        simp [sndF] at this
        simp [inlF, ← finSumFinEquiv.eq_symm_apply.mp hk.symm, this]
    rw [hweq, ← hinl_comm] at hw
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun a => w (finSumFinEquiv (Sum.inl a)), ?_⟩
    funext a
    have := congrFun hw (finSumFinEquiv (Sum.inl a))
    simpa [inlF] using this
  have hg_surj : Function.Surjective g := fun q => by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    refine ⟨Submodule.Quotient.mk (fun k =>
      match finSumFinEquiv.symm k with | Sum.inl _ => 0 | Sum.inr b => v b), ?_⟩
    apply congrArg Submodule.Quotient.mk; ext b; simp [sndF]
  have hex : LinearMap.range f = LinearMap.ker g := by
    ext q; rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
    constructor
    · rintro ⟨q₁, hq₁⟩
      rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← hq₁]
      apply (Submodule.Quotient.mk_eq_zero _).mpr; refine ⟨0, ?_⟩
      ext b; simp [sndF, inlF, polyMatMap]
    · intro hker
      rcases (Submodule.Quotient.mk_eq_zero _).mp hker with ⟨u₂, hu₂⟩
      let u : Fin (r₁ + r₂) → Polynomial F := fun k =>
        match finSumFinEquiv.symm k with | Sum.inl _ => 0 | Sum.inr b => u₂ b
      let w' := w - polyMatMap (mapPolyMat BtoF M) u
      have hw'_snd : ∀ b, w' (finSumFinEquiv (Sum.inr b)) = 0 := fun b => by
        change sndF w b - sndF (polyMatMap (mapPolyMat BtoF M) u) b = 0
        rw [hsnd_comm]
        have : sndF u = u₂ := by ext c; simp [sndF, u]
        rw [this, hu₂, sub_self]
      have hw'_inl : w' = inlF (fun a => w' (finSumFinEquiv (Sum.inl a))) := by
        ext k; rcases hk : finSumFinEquiv.symm k with a | b
        · simp [inlF, ← finSumFinEquiv.eq_symm_apply.mp hk.symm]
        · have hk' : finSumFinEquiv (Sum.inr b) = k := finSumFinEquiv.eq_symm_apply.mp hk.symm
          simp only [inlF, LinearMap.coe_mk, AddHom.coe_mk, hk]; rw [← hk', hw'_snd b]
      refine ⟨Submodule.Quotient.mk (fun a => w' (finSumFinEquiv (Sum.inl a))), ?_⟩
      change Submodule.Quotient.mk (inlF _) = Submodule.Quotient.mk w
      rw [← hw'_inl, Submodule.Quotient.eq]
      exact ⟨-u, by simp [w', map_neg]⟩
  have hlat : ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra R F]
      (hinj : Function.Injective (algebraMap R F))
      (ψ : Bring →+* R) (hψ : (algebraMap R F).comp ψ = BtoF),
      (∀ x, f x ∈ LinearMap.range (cokerProj (R := R) M) ↔
        x ∈ LinearMap.range (cokerProj (R := R) A₁)) ∧
      (∀ z ∈ LinearMap.range (cokerProj (R := R) A₂),
        ∃ y ∈ LinearMap.range (cokerProj (R := R) M), g y = z) ∧
      (∀ y ∈ LinearMap.range (cokerProj (R := R) M),
        g y ∈ LinearMap.range (cokerProj (R := R) A₂)) := by
    intro R _ _ _ hinj ψ hψ
    refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨w, hw⟩
      have hgw : cokerProj (R := R) A₂ (fun b => w (finSumFinEquiv (Sum.inr b))) = 0 := by
        change g (cokerProj (R := R) M w) = 0
        rw [hw]; exact LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f x)
      rcases (cokerProj_eq_zero_iff hinj ψ hψ h₂ _).mp hgw with ⟨u₂, hu₂⟩
      let u : Fin (r₁ + r₂) → Polynomial R := fun k =>
        match finSumFinEquiv.symm k with | Sum.inl _ => 0 | Sum.inr b => u₂ b
      let w' := w - polyMatMap (mapPolyMat ψ M) u
      have hw'_eq : cokerProj (R := R) M w' = cokerProj (R := R) M w := by
        rw [map_sub, sub_eq_self, cokerProj_eq_zero_iff hinj ψ hψ hM]; exact ⟨u, rfl⟩
      have hw'_r : ∀ b, w' (finSumFinEquiv (Sum.inr b)) = 0 := fun b => by
        have hu₂b : polyMatMap (mapPolyMat ψ A₂) u₂ b = w (finSumFinEquiv (Sum.inr b)) := congrFun hu₂ b
        have hsum : polyMatMap (mapPolyMat ψ M) u (finSumFinEquiv (Sum.inr b)) =
            polyMatMap (mapPolyMat ψ A₂) u₂ b := by
          simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, mapPolyMat, M,
            Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply]
          rw [← finSumFinEquiv.sum_comp]
          simp [u, Fintype.sum_sum_type]
        show w (finSumFinEquiv (Sum.inr b)) - polyMatMap (mapPolyMat ψ M) u (finSumFinEquiv (Sum.inr b)) = 0
        rw [hsum, hu₂b, sub_self]
      let v₁ : Fin r₁ → Polynomial R := fun a => w' (finSumFinEquiv (Sum.inl a))
      have hfv₁ : f (cokerProj (R := R) A₁ v₁) = cokerProj (R := R) M w' := by
        apply congrArg Submodule.Quotient.mk; ext k
        rcases hk : finSumFinEquiv.symm k with a | b
        · have hk' : finSumFinEquiv (Sum.inl a) = k := finSumFinEquiv.eq_symm_apply.mp hk.symm
          simp only [inlF, LinearMap.coe_mk, AddHom.coe_mk, hk, v₁, hk']
        · have hk' : finSumFinEquiv (Sum.inr b) = k := finSumFinEquiv.eq_symm_apply.mp hk.symm
          simp only [inlF, LinearMap.coe_mk, AddHom.coe_mk, hk]; rw [← hk', hw'_r b, Polynomial.map_zero]
      exact ⟨v₁, hf_inj (by rw [hfv₁, hw'_eq, hw])⟩
    · rintro ⟨v₁, rfl⟩
      refine ⟨fun k => match finSumFinEquiv.symm k with | Sum.inl a => v₁ a | Sum.inr _ => 0, ?_⟩
      apply congrArg Submodule.Quotient.mk; ext k
      rcases hk : finSumFinEquiv.symm k with a | b <;> simp [inlF, hk]
    · rintro _ ⟨v₂, rfl⟩
      refine ⟨cokerProj (R := R) M (fun k =>
        match finSumFinEquiv.symm k with | Sum.inl _ => 0 | Sum.inr b => v₂ b), ⟨_, rfl⟩, ?_⟩
      apply congrArg Submodule.Quotient.mk; ext b; simp [sndF]
    · rintro _ ⟨w, rfl⟩; exact ⟨fun b => w (finSumFinEquiv (Sum.inr b)), rfl⟩
  rcases hlat (IsFractionRing.injective R0 F) Bring.subtype rfl with ⟨hfR, hgR, hgR'⟩
  rcases hlat Subtype.val_injective (BtoOvi i) rfl with ⟨hfO, hgO, hgO'⟩
  exact latticeParity_exact i (cokerPair i A₁ h₁) (cokerPair i M hM) (cokerPair i A₂ h₂)
    f g hf_inj hg_surj hex hfR hgR hgR' hfO hgO hgO'

/-- Upper-triangular matrix with `X^N` on the diagonal has `matParity = 0`! -/
lemma isXInv_upperTri_Xpow : ∀ {r : ℕ} (N : ℕ)
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring)),
    (∀ a : Fin r, M a a = X ^ N) →
    (∀ a b : Fin r, b < a → M a b = 0) →
    IsXInv M
  | 0, N, M, _, _ => ⟨0, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | r + 1, N, M, hdiag, htri => by
    let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) :=
      { toFun := fun s => Sum.casesOn s (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun s => by cases s with | inl a => exact congrArg Sum.inl (Subsingleton.elim _ _) | inr b => rfl
        right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
    let A₁ : Matrix (Fin 1) (Fin 1) (Polynomial Bring) := (X ^ N : Polynomial Bring) • 1
    let B₁₂ : Matrix (Fin 1) (Fin r) (Polynomial Bring) := fun _ b => M 0 b.succ
    let A₂ : Matrix (Fin r) (Fin r) (Polynomial Bring) := fun a b => M a.succ b.succ
    have hA₂ : IsXInv A₂ := isXInv_upperTri_Xpow N A₂
      (fun a => hdiag a.succ) (fun a b h => htri a.succ b.succ (Fin.succ_lt_succ_iff.mpr h))
    have hMeq : M = Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂) := by
      refine Matrix.ext fun x y => ?_
      rcases hx : e.symm x with a | a <;> rcases hy : e.symm y with b | b
      · have hx0 : x = 0 := by
          have := e.eq_symm_apply.mp hx.symm; fin_cases a; exact this.symm
        have hy0 : y = 0 := by
          have := e.eq_symm_apply.mp hy.symm; fin_cases b; exact this.symm
        subst hx0 hy0; have h0 : e.symm 0 = Sum.inl 0 := rfl; simp [Matrix.reindex_apply, h0, A₁, hdiag 0]
      · have hx0 : x = 0 := by
          have := e.eq_symm_apply.mp hx.symm; fin_cases a; exact this.symm
        have hys : y = b.succ := (e.eq_symm_apply.mp hy.symm).symm
        subst hx0 hys; have h0 : e.symm 0 = Sum.inl 0 := rfl; have hs : e.symm b.succ = Sum.inr b := rfl; rw [Matrix.reindex_apply, Matrix.submatrix_apply, h0, hs]; rfl
      · have hxs : x = a.succ := (e.eq_symm_apply.mp hx.symm).symm
        have hy0 : y = 0 := by
          have := e.eq_symm_apply.mp hy.symm; fin_cases b; exact this.symm
        subst hxs hy0; have h0 : e.symm 0 = Sum.inl 0 := rfl; have hs : e.symm a.succ = Sum.inr a := rfl; simp [Matrix.reindex_apply, h0, hs, htri a.succ 0 (Fin.succ_pos a)]
      · have hxs : x = a.succ := (e.eq_symm_apply.mp hx.symm).symm
        have hys : y = b.succ := (e.eq_symm_apply.mp hy.symm).symm
        subst hxs hys; have hsa : e.symm a.succ = Sum.inr a := rfl; have hsb : e.symm b.succ = Sum.inr b := rfl; rw [Matrix.reindex_apply, Matrix.submatrix_apply, hsa, hsb]; rfl
    rw [hMeq]
    exact isXInv_reindex e (isXInv_fromBlocks_zero₂₁ B₁₂ (isXInv_Xpow 1 N) hA₂)

lemma matParity_upperTri_Xpow (i : ℕ) : ∀ {r : ℕ} (N : ℕ)
    (M : Matrix (Fin r) (Fin r) (Polynomial Bring))
    (_ : ∀ a : Fin r, M a a = X ^ N)
    (_ : ∀ a b : Fin r, b < a → M a b = 0) (hM : IsXInv M),
    matParity i M hM = 0
  | 0, N, M, _, _, hM => by
    have : M = (X ^ N : Polynomial Bring) • 1 := Subsingleton.elim _ _
    subst this; exact matParity_Xpow i 0 N
  | r + 1, N, M, hdiag, htri, hM => by
    let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) :=
      { toFun := fun s => Sum.casesOn s (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun s => by cases s with | inl a => exact congrArg Sum.inl (Subsingleton.elim _ _) | inr b => rfl
        right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
    let A₁ : Matrix (Fin 1) (Fin 1) (Polynomial Bring) := (X ^ N : Polynomial Bring) • 1
    let B₁₂ : Matrix (Fin 1) (Fin r) (Polynomial Bring) := fun _ b => M 0 b.succ
    let A₂ : Matrix (Fin r) (Fin r) (Polynomial Bring) := fun a b => M a.succ b.succ
    have hA₂ : IsXInv A₂ := isXInv_upperTri_Xpow N A₂
      (fun a => hdiag a.succ) (fun a b h => htri a.succ b.succ (Fin.succ_lt_succ_iff.mpr h))
    have hMeq : M = Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂) := by
      refine Matrix.ext fun x y => ?_
      rcases hx : e.symm x with a | a <;> rcases hy : e.symm y with b | b
      · have hx0 : x = 0 := by have := e.eq_symm_apply.mp hx.symm; fin_cases a; exact this.symm
        have hy0 : y = 0 := by have := e.eq_symm_apply.mp hy.symm; fin_cases b; exact this.symm
        subst hx0 hy0; have h0 : e.symm 0 = Sum.inl 0 := rfl; simp [Matrix.reindex_apply, h0, A₁, hdiag 0]
      · have hx0 : x = 0 := by have := e.eq_symm_apply.mp hx.symm; fin_cases a; exact this.symm
        have hys : y = b.succ := (e.eq_symm_apply.mp hy.symm).symm
        subst hx0 hys; have h0 : e.symm 0 = Sum.inl 0 := rfl; have hs : e.symm b.succ = Sum.inr b := rfl; rw [Matrix.reindex_apply, Matrix.submatrix_apply, h0, hs]; rfl
      · have hxs : x = a.succ := (e.eq_symm_apply.mp hx.symm).symm
        have hy0 : y = 0 := by have := e.eq_symm_apply.mp hy.symm; fin_cases b; exact this.symm
        subst hxs hy0; have h0 : e.symm 0 = Sum.inl 0 := rfl; have hs : e.symm a.succ = Sum.inr a := rfl; simp [Matrix.reindex_apply, h0, hs, htri a.succ 0 (Fin.succ_pos a)]
      · have hxs : x = a.succ := (e.eq_symm_apply.mp hx.symm).symm
        have hys : y = b.succ := (e.eq_symm_apply.mp hy.symm).symm
        subst hxs hys; have hsa : e.symm a.succ = Sum.inr a := rfl; have hsb : e.symm b.succ = Sum.inr b := rfl; rw [Matrix.reindex_apply, Matrix.submatrix_apply, hsa, hsb]; rfl
    have hpar : matParity i M hM =
        matParity i (Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂))
          (isXInv_reindex e (isXInv_fromBlocks_zero₂₁ B₁₂ (isXInv_Xpow 1 N) hA₂)) := by
      congr 1
    rw [hpar, ← matParity_reindex i (e.symm.trans finSumFinEquiv)]
    have hre : Matrix.reindex (e.symm.trans finSumFinEquiv) (e.symm.trans finSumFinEquiv)
        (Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁₂ 0 A₂) := by
      refine Matrix.ext fun x y => ?_; simp
    have hpar2 : matParity i
        (Matrix.reindex (e.symm.trans finSumFinEquiv) (e.symm.trans finSumFinEquiv)
          (Matrix.reindex e e (Matrix.fromBlocks A₁ B₁₂ 0 A₂)))
        (isXInv_reindex (e.symm.trans finSumFinEquiv)
          (isXInv_reindex e (isXInv_fromBlocks_zero₂₁ B₁₂ (isXInv_Xpow 1 N) hA₂))) =
        matParity i (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ B₁₂ 0 A₂))
          (isXInv_reindex finSumFinEquiv (isXInv_fromBlocks_zero₂₁ B₁₂ (isXInv_Xpow 1 N) hA₂)) := by
      congr 1
    rw [hpar2, matParity_fromBlocks_zero₂₁ i B₁₂ (isXInv_Xpow 1 N) hA₂,
      matParity_Xpow i 1 N,
      matParity_upperTri_Xpow i N A₂ (fun a => hdiag a.succ)
        (fun a b h => htri a.succ b.succ (Fin.succ_lt_succ_iff.mpr h)) hA₂,
      add_zero]

/-! ### Extending `matParity` to `GLInf Aring` and `AlgebraicK Aring 1` -/

lemma exists_Xpow_lift {r : ℕ} (α : Matrix (Fin r) (Fin r) Aring) :
    ∃ (N : ℕ) (M : Matrix (Fin r) (Fin r) (Polynomial Bring)),
      ∀ a b, algebraMap (Polynomial Bring) Aring (M a b) =
        α a b * (algebraMap (Polynomial Bring) Aring X) ^ N := by
  choose pair hspec using fun (p : Fin r × Fin r) =>
    IsLocalization.surj (Submonoid.powers (X : Polynomial Bring)) (α p.1 p.2)
  have hexp : ∀ p : Fin r × Fin r, ∃ n : ℕ, (pair p).2.1 = X ^ n := fun p => by
    rcases (pair p).2.2 with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  choose nfn hnfn using hexp
  let N : ℕ := Finset.univ.sup nfn
  refine ⟨N, fun a b => (pair (a, b)).1 * X ^ (N - nfn (a, b)), fun a b => ?_⟩
  have hle : nfn (a, b) ≤ N := Finset.le_sup (f := nfn) (Finset.mem_univ (a, b))
  have hs := hspec (a, b)
  rw [hnfn (a, b), map_pow] at hs
  rw [map_mul, ← hs, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

lemma poly_mat_eq_of_toLaurent {r : ℕ} {M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial Bring)}
    (h : ∀ a b, algebraMap (Polynomial Bring) Aring (M₁ a b) =
      algebraMap (Polynomial Bring) Aring (M₂ a b)) : M₁ = M₂ := by
  have hinj : Function.Injective (algebraMap (Polynomial Bring) Aring) :=
    IsLocalization.injective Aring (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  exact Matrix.ext fun a b => hinj (h a b)

lemma isXInv_of_GL_lift {r : ℕ} (α : Matrix.GeneralLinearGroup (Fin r) Aring)
    (N : ℕ) (M : Matrix (Fin r) (Fin r) (Polynomial Bring))
    (hM : ∀ a b, algebraMap (Polynomial Bring) Aring (M a b) =
      α.1 a b * (algebraMap (Polynomial Bring) Aring X) ^ N) : IsXInv M := by
  rcases exists_Xpow_lift (α⁻¹).1 with ⟨N', M', hM'⟩
  have hmul1 : α.1 * (α⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel α)
  have hmul2 : (α⁻¹).1 * α.1 = 1 := congrArg Units.val (inv_mul_cancel α)
  refine ⟨N + N', M', poly_mat_eq_of_toLaurent fun a b => ?_, poly_mat_eq_of_toLaurent fun a b => ?_⟩
  · simp only [Matrix.mul_apply, map_sum, map_mul, hM, hM', Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, pow_add]
    have : (∑ j, α.1 a j * algebraMap (Polynomial Bring) Aring X ^ N *
          ((α⁻¹).1 j b * algebraMap (Polynomial Bring) Aring X ^ N')) =
        (∑ j, α.1 a j * (α⁻¹).1 j b) *
          (algebraMap (Polynomial Bring) Aring X ^ N * algebraMap (Polynomial Bring) Aring X ^ N') := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, show (∑ j, α.1 a j * (α⁻¹).1 j b) = (α.1 * (α⁻¹).1) a b from rfl, hmul1]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, one_mul, if_pos rfl]; simp only [map_mul, map_pow]
    · simp only [Matrix.one_apply_ne hab, if_neg hab, zero_mul, map_zero]
  · simp only [Matrix.mul_apply, map_sum, map_mul, hM, hM', Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, pow_add]
    have : (∑ j, (α⁻¹).1 a j * algebraMap (Polynomial Bring) Aring X ^ N' *
          (α.1 j b * algebraMap (Polynomial Bring) Aring X ^ N)) =
        (∑ j, (α⁻¹).1 a j * α.1 j b) *
          (algebraMap (Polynomial Bring) Aring X ^ N * algebraMap (Polynomial Bring) Aring X ^ N') := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, show (∑ j, (α⁻¹).1 a j * α.1 j b) = ((α⁻¹).1 * α.1) a b from rfl, hmul2]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, one_mul, if_pos rfl]; simp only [map_mul, map_pow]
    · simp only [Matrix.one_apply_ne hab, if_neg hab, zero_mul, map_zero]

noncomputable def glMatParity (i : ℕ) {r : ℕ}
    (α : Matrix.GeneralLinearGroup (Fin r) Aring) : ZMod 2 :=
  let hl := exists_Xpow_lift α.1
  let N := Classical.choose hl
  let M := Classical.choose (Classical.choose_spec hl)
  let hM := Classical.choose_spec (Classical.choose_spec hl)
  matParity i M (isXInv_of_GL_lift α N M hM)

lemma glMatParity_eq_of_lift (i : ℕ) {r : ℕ}
    (α : Matrix.GeneralLinearGroup (Fin r) Aring)
    (N : ℕ) (M : Matrix (Fin r) (Fin r) (Polynomial Bring))
    (hM : ∀ a b, algebraMap (Polynomial Bring) Aring (M a b) =
      α.1 a b * (algebraMap (Polynomial Bring) Aring X) ^ N) :
    glMatParity i α = matParity i M (isXInv_of_GL_lift α N M hM) := by
  let hl := exists_Xpow_lift α.1
  set N₀ := Classical.choose hl
  set M₀ := Classical.choose (Classical.choose_spec hl)
  have hM₀ := Classical.choose_spec (Classical.choose_spec hl)
  change matParity i M₀ (isXInv_of_GL_lift α N₀ M₀ hM₀) = matParity i M (isXInv_of_GL_lift α N M hM)
  have hcross : M₀ * ((X ^ N : Polynomial Bring) • 1) = M * ((X ^ N₀ : Polynomial Bring) • 1) :=
    poly_mat_eq_of_toLaurent fun a b => by
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      rw [hM₀ a b, hM a b]; ring
  have h1 := matParity_mul i (isXInv_of_GL_lift α N₀ M₀ hM₀) (isXInv_Xpow r N)
  have h2 := matParity_mul i (isXInv_of_GL_lift α N M hM) (isXInv_Xpow r N₀)
  rw [matParity_Xpow, add_zero] at h1 h2
  rw [← h1, ← h2]; congr 1

lemma glMatParity_mul (i : ℕ) {r : ℕ}
    (α β : Matrix.GeneralLinearGroup (Fin r) Aring) :
    glMatParity i (α * β) = glMatParity i α + glMatParity i β := by
  rcases exists_Xpow_lift α.1 with ⟨N₁, M₁, h₁⟩
  rcases exists_Xpow_lift β.1 with ⟨N₂, M₂, h₂⟩
  have h12 : ∀ a b, algebraMap (Polynomial Bring) Aring ((M₁ * M₂) a b) =
      (α * β).1 a b * (algebraMap (Polynomial Bring) Aring X) ^ (N₁ + N₂) := fun a b => by
    simp only [Matrix.mul_apply, map_sum, map_mul, h₁, h₂, pow_add, Units.val_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [glMatParity_eq_of_lift i α N₁ M₁ h₁, glMatParity_eq_of_lift i β N₂ M₂ h₂,
    glMatParity_eq_of_lift i (α * β) (N₁ + N₂) (M₁ * M₂) h12,
    matParity_mul i (isXInv_of_GL_lift α N₁ M₁ h₁) (isXInv_of_GL_lift β N₂ M₂ h₂)]

lemma glMatParity_stabilize (i : ℕ) {r d : ℕ}
    (α : Matrix.GeneralLinearGroup (Fin r) Aring)
    (α' : Matrix.GeneralLinearGroup (Fin (r + d)) Aring)
    (h : α'.1 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks α.1 0 0 1)) :
    glMatParity i α' = glMatParity i α := by
  rcases exists_Xpow_lift α.1 with ⟨N, M, hM⟩
  let M' := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks M 0 0 ((X ^ N : Polynomial Bring) • (1 : Matrix (Fin d) (Fin d) _)))
  have hM' : ∀ a b, algebraMap (Polynomial Bring) Aring (M' a b) =
      α'.1 a b * (algebraMap (Polynomial Bring) Aring X) ^ N := fun a b => by
    simp only [M', h, Matrix.reindex_apply]
    cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
      simp [ha, hb, hM, Matrix.one_apply, apply_ite (algebraMap (Polynomial Bring) Aring), map_pow]
  rw [glMatParity_eq_of_lift i α N M hM, glMatParity_eq_of_lift i α' N M' hM',
    matParity_fromBlocks_zero₂₁ i 0 (isXInv_of_GL_lift α N M hM) (isXInv_Xpow d N),
    matParity_Xpow, add_zero]

lemma isFinGL_iff_block (g : (ℕ →₀ Aring) ≃ₗ[Aring] (ℕ →₀ Aring)) (r : ℕ) :
    ((∀ i < r, ∀ j ≥ r, g (Finsupp.single i 1) j = 0) ∧
     (∀ i ≥ r, g (Finsupp.single i 1) = Finsupp.single i 1)) →
    ((∀ i < r, ∀ j ≥ r, g.symm (Finsupp.single i 1) j = 0) ∧
     (∀ i ≥ r, g.symm (Finsupp.single i 1) = Finsupp.single i 1)) := by
  rintro ⟨h1, h2⟩
  have hsymm2 : ∀ i ≥ r, g.symm (Finsupp.single i 1) = Finsupp.single i 1 := fun i hi =>
    g.injective (by rw [g.apply_symm_apply, h2 i hi])
  refine ⟨fun i hi j hj => ?_, hsymm2⟩
  let w := g.symm (Finsupp.single i 1)
  have hgw : g w = Finsupp.single i 1 := g.apply_symm_apply _
  have hdecomp : g w = ∑ k ∈ w.support, w k • g (Finsupp.single k 1) := by
    conv_lhs => rw [← Finsupp.sum_single w]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => by
      have : Finsupp.single k (w k) = w k • Finsupp.single k (1 : Aring) := by simp
      rw [this, map_smul]
  have heval := congrArg (fun f : ℕ →₀ Aring => f j) (hgw.symm.trans hdecomp)
  rw [Finsupp.single_eq_of_ne (by omega : j ≠ i), Finsupp.finsetSum_apply] at heval
  have hsum : (∑ k ∈ w.support, (w k • g (Finsupp.single k 1)) j) = w j := by
    by_cases hwj : j ∈ w.support
    · rw [Finset.sum_eq_single j]
      · simp [h2 j hj]
      · intro k _ hkj
        by_cases hkr : k < r
        · simp [h1 k hkr j hj]
        · simp [h2 k (by omega), Finsupp.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact False.elim (h hwj)
    · rw [Finsupp.notMem_support_iff.mp hwj]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun h => hwj (h ▸ hk)
      by_cases hkr : k < r
      · simp [h1 k hkr j hj]
      · simp [h2 k (by omega), Finsupp.single_eq_of_ne (Ne.symm hkj)]
  exact (heval.trans hsum).symm

lemma isFinGL_mono {g : (ℕ →₀ Aring) ≃ₗ[Aring] (ℕ →₀ Aring)} {r R : ℕ} (hrR : r ≤ R)
    (h : (∀ i < r, ∀ j ≥ r, g (Finsupp.single i 1) j = 0) ∧
         (∀ i ≥ r, g (Finsupp.single i 1) = Finsupp.single i 1)) :
    (∀ i < R, ∀ j ≥ R, g (Finsupp.single i 1) j = 0) ∧
    (∀ i ≥ R, g (Finsupp.single i 1) = Finsupp.single i 1) := by
  refine ⟨fun i hi j hj => ?_, fun i hi => h.2 i (le_trans hrR hi)⟩
  by_cases hir : i < r
  · exact h.1 i hir j (le_trans hrR hj)
  · rw [h.2 i (by omega), Finsupp.single_eq_of_ne (by omega)]

lemma mem_GLInf_isFinGL (g : OMA.S_mo_331526.GLInf Aring) :
    OMA.S_mo_331526.IsFinGL Aring g.1 := by
  refine Subgroup.closure_induction
    (fun x hx => hx)
    ⟨0, fun i hi => by omega, fun i _ => rfl⟩
    (fun x y _ _ ⟨rx, hx⟩ ⟨ry, hy⟩ => by
      let R := max rx ry
      rcases isFinGL_mono (le_max_left rx ry) hx with ⟨hx1, hx2⟩
      rcases isFinGL_mono (le_max_right rx ry) hy with ⟨hy1, hy2⟩
      refine ⟨R, fun i hi j hj => ?_, fun i hi => by
        change x (y (Finsupp.single i 1)) = _; rw [hy2 i hi, hx2 i hi]⟩
      change (x (y (Finsupp.single i 1))) j = 0
      let w := y (Finsupp.single i 1)
      have hdecomp : x w = ∑ k ∈ w.support, w k • x (Finsupp.single k 1) := by
        conv_lhs => rw [← Finsupp.sum_single w]
        simp only [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [show Finsupp.single k (w k) = w k • Finsupp.single k 1 by simp, map_smul]
      rw [hdecomp, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkR : k < R
      · simp [hx1 k hkR j hj]
      · simp [w, hy1 i hi k (by omega)])
    (fun x _ ⟨rx, hx⟩ => ⟨rx, isFinGL_iff_block x rx hx⟩)
    g.2

noncomputable def extractGL (g : OMA.S_mo_331526.GLInf Aring) (r : ℕ)
    (hr : (∀ i < r, ∀ j ≥ r, g.1 (Finsupp.single i 1) j = 0) ∧
          (∀ i ≥ r, g.1 (Finsupp.single i 1) = Finsupp.single i 1)) :
    Matrix.GeneralLinearGroup (Fin r) Aring := by
  let M : Matrix (Fin r) (Fin r) Aring := fun a b => g.1 (Finsupp.single b.1 1) a.1
  let N : Matrix (Fin r) (Fin r) Aring := fun a b => g.1.symm (Finsupp.single b.1 1) a.1
  have hmul : ∀ (u v : (ℕ →₀ Aring) ≃ₗ[Aring] (ℕ →₀ Aring)),
      (∀ i < r, ∀ j ≥ r, v (Finsupp.single i 1) j = 0) →
      ∀ a b : Fin r, (u (v (Finsupp.single b.1 1))) a.1 =
        ∑ k : Fin r, u (Finsupp.single k.1 1) a.1 * v (Finsupp.single b.1 1) k.1 := by
    intro u v hv a b
    let w := v (Finsupp.single b.1 1)
    have hsupp : w.support ⊆ Finset.range r := fun k hk => by
      by_contra hkr
      rw [Finset.mem_range] at hkr
      exact Finsupp.mem_support_iff.mp hk (hv b.1 b.2 k (by omega))
    have hw : w = ∑ k ∈ Finset.range r, w k • Finsupp.single k 1 := by
      conv_lhs => rw [← Finsupp.sum_single w]
      simp only [Finsupp.sum]
      rw [Finset.sum_subset hsupp (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])]
      refine Finset.sum_congr rfl fun k _ => by simp
    change (u w) a.1 = ∑ k : Fin r, u (Finsupp.single k.1 1) a.1 * w k.1
    nth_rw 1 [hw]; rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (w k • u (Finsupp.single k 1)) a.1)]
    refine Finset.sum_congr rfl fun k _ => by simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨M, N, ?_, ?_⟩
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, ← hmul g.1 g.1.symm (isFinGL_iff_block g.1 r hr).1 a b,
      LinearEquiv.apply_symm_apply, Matrix.one_apply, Finsupp.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm)
      rw [if_neg hne, if_neg hab]
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, ← hmul g.1.symm g.1 hr.1 a b,
      LinearEquiv.symm_apply_apply, Matrix.one_apply, Finsupp.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm)
      rw [if_neg hne, if_neg hab]

noncomputable def thetaGL (i : ℕ) : OMA.S_mo_331526.GLInf Aring →* Multiplicative (ZMod 2) := by
  have hval : ∀ (g : OMA.S_mo_331526.GLInf Aring) (r₁ r₂ : ℕ) h₁ h₂,
      glMatParity i (extractGL g r₁ h₁) = glMatParity i (extractGL g r₂ h₂) := by
    have hle : ∀ (g : OMA.S_mo_331526.GLInf Aring) (r d : ℕ) hr hrd,
        glMatParity i (extractGL g (r + d) hrd) = glMatParity i (extractGL g r hr) := by
      intro g r d hr hrd
      refine glMatParity_stabilize i (extractGL g r hr) (extractGL g (r + d) hrd) ?_
      refine Matrix.ext fun a b => ?_
      change g.1 (Finsupp.single b.1 1) a.1 = _
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases ha : finSumFinEquiv.symm a with a₁ | a₂ <;>
        rcases hb : finSumFinEquiv.symm b with b₁ | b₂
      · have ha' : a.1 = a₁.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm; subst this; simp
        have hb' : b.1 = b₁.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm; subst this; simp
        change g.1 (Finsupp.single b.1 1) a.1 = g.1 (Finsupp.single b₁.1 1) a₁.1
        rw [ha', hb']
      · have ha' : a.1 = a₁.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm; subst this; simp
        have hb' : b.1 = r + b₂.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm; subst this; simp
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [hr.2 b.1 (by omega), Finsupp.single_eq_of_ne (by omega)]
      · have ha' : a.1 = r + a₂.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm; subst this; simp
        have hb' : b.1 = b₁.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm; subst this; simp
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hr.1 b.1 (by omega) a.1 (by omega)
      · have ha' : a.1 = r + a₂.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm; subst this; simp
        have hb' : b.1 = r + b₂.1 := by
          have := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm; subst this; simp
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        rw [hr.2 b.1 (by omega), Finsupp.single_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; ext; omega
        · exfalso; apply h1; omega
        · rfl
    intro g r₁ r₂ h₁ h₂
    rcases le_total r₁ r₂ with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hle g r₁ d h₁ h₂).symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hle g r₂ d h₂ h₁
  refine
    { toFun := fun g =>
        let hg := mem_GLInf_isFinGL g
        Multiplicative.ofAdd (glMatParity i (extractGL g (Classical.choose hg) (Classical.choose_spec hg)))
      map_one' := ?_
      map_mul' := fun g₁ g₂ => ?_ }
  · have h0 : (∀ j < 0, ∀ k ≥ 0, (1 : OMA.S_mo_331526.GLInf Aring).1 (Finsupp.single j 1) k = 0) ∧
        (∀ j ≥ 0, (1 : OMA.S_mo_331526.GLInf Aring).1 (Finsupp.single j 1) = Finsupp.single j 1) :=
      ⟨fun _ hj => by omega, fun _ _ => rfl⟩
    dsimp only
    rw [hval 1 _ 0 _ h0,
      glMatParity_eq_of_lift i (extractGL 1 0 h0) 0 ((X ^ 0 : Polynomial Bring) • 1)
        (fun a => Fin.elim0 a),
      matParity_Xpow]; rfl
  · set hg₁ := mem_GLInf_isFinGL g₁
    set hg₂ := mem_GLInf_isFinGL g₂
    set hg12 := mem_GLInf_isFinGL (g₁ * g₂)
    let R := max (max (Classical.choose hg₁) (Classical.choose hg₂)) (Classical.choose hg12)
    have hR₁ := isFinGL_mono (le_trans (le_max_left (Classical.choose hg₁) (Classical.choose hg₂)) (le_max_left _ (Classical.choose hg12))) (Classical.choose_spec hg₁)
    have hR₂ := isFinGL_mono (le_trans (le_max_right (Classical.choose hg₁) (Classical.choose hg₂)) (le_max_left _ (Classical.choose hg12))) (Classical.choose_spec hg₂)
    have hR12 := isFinGL_mono (le_max_right (max (Classical.choose hg₁) (Classical.choose hg₂)) (Classical.choose hg12)) (Classical.choose_spec hg12)
    dsimp only
    rw [hval g₁ _ R _ hR₁, hval g₂ _ R _ hR₂, hval (g₁ * g₂) _ R _ hR12]
    have hmul_ext : extractGL (g₁ * g₂) R hR12 = extractGL g₁ R hR₁ * extractGL g₂ R hR₂ := by
      apply Units.ext; refine Matrix.ext fun a b => ?_
      change (g₁.1 (g₂.1 (Finsupp.single b.1 1))) a.1 =
        ∑ k : Fin R, g₁.1 (Finsupp.single k.1 1) a.1 * g₂.1 (Finsupp.single b.1 1) k.1
      let w := g₂.1 (Finsupp.single b.1 1)
      have hsupp : w.support ⊆ Finset.range R := fun k hk => by
        by_contra hkR; rw [Finset.mem_range] at hkR; exact Finsupp.mem_support_iff.mp hk (hR₂.1 b.1 b.2 k (by omega))
      have hw : w = ∑ k ∈ Finset.range R, w k • Finsupp.single k 1 := by
        conv_lhs => rw [← Finsupp.sum_single w]
        simp only [Finsupp.sum]
        rw [Finset.sum_subset hsupp (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])]
        refine Finset.sum_congr rfl fun k _ => by simp
      change (g₁.1 w) a.1 = _
      nth_rw 1 [hw]; rw [map_sum, Finsupp.finsetSum_apply]; simp only [map_smul]
      rw [← Fin.sum_univ_eq_sum_range (fun k => (w k • g₁.1 (Finsupp.single k 1)) a.1)]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, w, mul_comm]
    rw [hmul_ext, glMatParity_mul, ofAdd_add]

lemma thetaGL_eq (i : ℕ) (g : OMA.S_mo_331526.GLInf Aring) (r : ℕ) (hr) :
    Multiplicative.toAdd (thetaGL i g) = glMatParity i (extractGL g r hr) := by
  -- Use `extractGL` agreement via `glMatParity_stabilize`!
  set hg := mem_GLInf_isFinGL g
  set r₀ := Classical.choose hg
  have hr₀ := Classical.choose_spec hg
  change glMatParity i (extractGL g r₀ hr₀) = glMatParity i (extractGL g r hr)
  let R := max r₀ r
  have hR := isFinGL_mono (le_max_left r₀ r) hr₀
  have hstab : ∀ (s : ℕ) (hs) (hsR : s ≤ R),
      glMatParity i (extractGL g R hR) = glMatParity i (extractGL g s hs) := by
    intro s hs hsR
    have haux : ∀ (d : ℕ) (hR' : (∀ j < s + d, ∀ k ≥ s + d, g.1 (Finsupp.single j 1) k = 0) ∧
          (∀ j ≥ s + d, g.1 (Finsupp.single j 1) = Finsupp.single j 1)),
        glMatParity i (extractGL g (s + d) hR') = glMatParity i (extractGL g s hs) := fun d hR' => by
      refine glMatParity_stabilize i (extractGL g s hs) (extractGL g (s + d) hR') ?_
      refine Matrix.ext fun a b => ?_; change g.1 (Finsupp.single b.1 1) a.1 = _; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases ha : finSumFinEquiv.symm a with a₁ | a₂ <;>
        rcases hb : finSumFinEquiv.symm b with b₁ | b₂
      · have ha' := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm
        have hb' := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm
        subst ha' hb'; rfl
      · have ha' := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm
        have hb' := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm
        subst ha' hb'
        have hne : a₁.1 ≠ s + b₂.1 := by have := a₁.2; omega
        simp [hs.2 (s + b₂.1) (by omega), Finsupp.single_eq_of_ne hne]
      · have ha' := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm
        have hb' := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm
        subst ha' hb'; simp [hs.1 b₁.1 b₁.2 (s + a₂.1) (by omega)]
      · have ha' := (finSumFinEquiv.eq_symm_apply.mp ha.symm).symm
        have hb' := (finSumFinEquiv.eq_symm_apply.mp hb.symm).symm
        subst ha' hb'; simp [hs.2 (s + b₂.1) (by omega), Matrix.one_apply, Finsupp.single_apply, Fin.ext_iff, eq_comm]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsR
    have hcast : ∀ (k : ℕ) (hk : R = k) (h' : (∀ j < k, ∀ l ≥ k, g.1 (Finsupp.single j 1) l = 0) ∧ (∀ j ≥ k, g.1 (Finsupp.single j 1) = Finsupp.single j 1)),
        glMatParity i (extractGL g R hR) = glMatParity i (extractGL g k h') := by rintro _ rfl _; rfl
    exact (hcast (s + d) hd (hd ▸ hR)).trans (haux d (hd ▸ hR))
  rw [← hstab r₀ hr₀ (le_max_left r₀ r), hstab r hr (le_max_right r₀ r)]

/-- `thetaGL i` vanishes on `elementarySubgroup Aring`, hence descends to `AlgebraicK Aring 1`! -/
lemma elementarySubgroup_le_ker (i : ℕ) :
    OMA.S_mo_331526.elementarySubgroup Aring ≤ (thetaGL i).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro g ⟨r, σ, hdiag, hoff⟩
  change thetaGL i g = 1
  have hr : (∀ j < r, ∀ k ≥ r, g.1 (Finsupp.single j 1) k = 0) ∧
      (∀ j ≥ r, g.1 (Finsupp.single j 1) = Finsupp.single j 1) := by
    refine ⟨fun j hj k hk => ?_, fun j hj => ?_⟩
    · by_contra hne
      rcases hoff k j (by omega) hne with ⟨hkr, _, _⟩; omega
    · apply Finsupp.ext; intro k
      by_cases hkj : k = j
      · subst hkj; simpa [OMA.S_mo_331526.glEntry] using hdiag k
      · rw [Finsupp.single_eq_of_ne hkj]
        by_contra hne
        rcases hoff k j hkj hne with ⟨_, hjr, _⟩; omega
  suffices Multiplicative.toAdd (thetaGL i g) = 0 from
    Multiplicative.toAdd.injective this
  rw [thetaGL_eq i g r hr]
  let α := extractGL g r hr
  rcases exists_Xpow_lift α.1 with ⟨N, M, hM⟩
  rw [glMatParity_eq_of_lift i α N M hM]
  -- Reindex `M` by `σ`: `(reindex σ σ M)` is upper-triangular with `X^N` on the diagonal!
  rw [← matParity_reindex i σ (isXInv_of_GL_lift α N M hM)]
  have hinj : Function.Injective (algebraMap (Polynomial Bring) Aring) :=
    IsLocalization.injective Aring (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  apply matParity_upperTri_Xpow i N (Matrix.reindex σ σ M)
  · intro a; apply hinj
    simp only [Matrix.reindex_apply, map_pow]
    have hd : α.1 (σ.symm a) (σ.symm a) = 1 := hdiag (σ.symm a).1
    simp only [Matrix.submatrix_apply, hM]; rw [hd, one_mul]
  · intro a b hba; apply hinj
    simp only [Matrix.reindex_apply, map_zero]
    have h0 : α.1 (σ.symm a) (σ.symm b) = 0 := by
      by_contra hne
      have hab : (σ.symm a).1 ≠ (σ.symm b).1 := fun h =>
        (ne_of_lt hba) (by have := σ.symm.injective (Fin.ext h); exact this.symm)
      rcases hoff (σ.symm a).1 (σ.symm b).1 hab hne with ⟨_, _, hlt⟩
      simp only [Fin.eta, Equiv.apply_symm_apply] at hlt
      exact not_lt_of_gt hba hlt
    simp only [Matrix.submatrix_apply, hM]; rw [h0, zero_mul]

noncomputable def thetaK1 :
    OMA.S_mo_331526.AlgebraicK Aring 1 →* (ℕ → Multiplicative (ZMod 2)) :=
  MonoidHom.pi fun i : ℕ =>
    QuotientGroup.lift (OMA.S_mo_331526.elementarySubgroup Aring) (thetaGL i)
      (elementarySubgroup_le_ker i)

/-- Embed any `α : GL (Fin r) Aring` into `GLInf Aring`. -/
noncomputable def embedGL {r : ℕ} (α : Matrix.GeneralLinearGroup (Fin r) Aring) :
    OMA.S_mo_331526.GLInf Aring := by
  let linOf : Matrix (Fin r) (Fin r) Aring → ((ℕ →₀ Aring) →ₗ[Aring] (ℕ →₀ Aring)) := fun M =>
    Finsupp.lsum Aring fun j : ℕ =>
      LinearMap.toSpanSingleton Aring (ℕ →₀ Aring)
        (if hj : j < r then ∑ k : Fin r, Finsupp.single k.1 (M k ⟨j, hj⟩)
         else Finsupp.single j 1)
  have hsingle : ∀ (M : Matrix (Fin r) (Fin r) Aring) (j : ℕ),
      linOf M (Finsupp.single j 1) =
        if hj : j < r then ∑ k : Fin r, Finsupp.single k.1 (M k ⟨j, hj⟩)
        else Finsupp.single j 1 := fun M j => by simp [linOf]
  have hcomp : ∀ M N : Matrix (Fin r) (Fin r) Aring,
      M * N = 1 → (linOf M).comp (linOf N) = LinearMap.id := fun M N hMN => by
    apply Finsupp.lhom_ext'; intro j; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change linOf M (linOf N (Finsupp.single j 1)) = Finsupp.single j 1
    rw [hsingle N j]
    split_ifs with hj
    · simp only [map_sum]
      have h1 : ∀ k : Fin r, linOf M (Finsupp.single k.1 (N k ⟨j, hj⟩)) =
          ∑ a : Fin r, Finsupp.single a.1 (M a k * N k ⟨j, hj⟩) := fun k => by
        rw [show Finsupp.single k.1 (N k ⟨j, hj⟩) = N k ⟨j, hj⟩ • Finsupp.single k.1 1 by simp,
          map_smul, hsingle M k.1, dif_pos k.2, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ a : Fin r, (∑ k : Fin r, Finsupp.single a.1 (M a k * N k ⟨j, hj⟩)) =
          Finsupp.single a.1 ((M * N) a ⟨j, hj⟩) := fun a => by
        simp [Matrix.mul_apply, Finsupp.single_finsetSum]
      simp_rw [h2, hMN, Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro a _ haj; simp [haj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [hsingle M j, dif_neg hj]
  let e : (ℕ →₀ Aring) ≃ₗ[Aring] (ℕ →₀ Aring) :=
    LinearEquiv.ofLinearMap (linOf α.1) (linOf (α⁻¹).1)
      (hcomp α.1 (α⁻¹).1 (congrArg Units.val (mul_inv_cancel α)))
      (hcomp (α⁻¹).1 α.1 (congrArg Units.val (inv_mul_cancel α)))
  refine ⟨e, Subgroup.subset_closure ⟨r, fun j hj k hk => ?_, fun j hj => ?_⟩⟩
  · change (linOf α.1 (Finsupp.single j 1)) k = 0
    rw [hsingle, dif_pos hj, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (by omega)
  · change linOf α.1 (Finsupp.single j 1) = Finsupp.single j 1
    rw [hsingle, dif_neg (by omega)]

lemma thetaGL_embedGL (i : ℕ) {r : ℕ} (α : Matrix.GeneralLinearGroup (Fin r) Aring) :
    Multiplicative.toAdd (thetaGL i (embedGL α)) = glMatParity i α := by
  have hr : (∀ j < r, ∀ k ≥ r, (embedGL α).1 (Finsupp.single j 1) k = 0) ∧
      (∀ j ≥ r, (embedGL α).1 (Finsupp.single j 1) = Finsupp.single j 1) := by
    refine ⟨fun j hj k hk => ?_, fun j hj => ?_⟩
    · simp only [embedGL, LinearEquiv.coe_ofLinearMap, Finsupp.lsum_apply, Finsupp.sum_single_index,
        zero_smul, LinearMap.toSpanSingleton_apply, one_smul, dif_pos hj, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (by omega)
    · simp [embedGL, dif_neg (show ¬ j < r by omega)]
  rw [thetaGL_eq i (embedGL α) r hr]
  congr 1; apply Units.ext; refine Matrix.ext fun a b => ?_
  change (embedGL α).1 (Finsupp.single b.1 1) a.1 = α.1 a b
  simp [embedGL, Finsupp.finsetSum_apply, Finsupp.single_apply, Fin.val_inj]

/-! ### Explicit rank-1 projective idempotents `e_j` showing `thetaK1` hits every basis vector! -/

/-- For a rank-1 idempotent `ej = !![lam*x, mu*y; lam*y, mu*z]` over `Bring` (`lam*x + mu*z = 1`,
`x*z = y^2`, `x ≠ 0`), the cokernel of `M = X • ej + (1 - ej)` is 1-dimensional over `F` via
`v ↦ BtoF (lam*x) * (v 0)(0) + BtoF (mu*y) * (v 1)(0)`. -/
noncomputable def idempCokerIso {lam mu xj yj zj : Bring}
    (hxj : xj ≠ 0) (hbez : lam * xj + mu * zj = 1) (hxz : xj * zj = yj ^ 2)
    (ej : Matrix (Fin 2) (Fin 2) Bring)
    (hej_def : ej = !![lam * xj, mu * yj; lam * yj, mu * zj])
    (hej_idem : ej * ej = ej) :
    CokerSpace ((X : Polynomial Bring) • ej.map Polynomial.C + (1 - ej.map Polynomial.C)) ≃ₗ[F] F := by
  let ejP : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := ej.map Polynomial.C
  have hejP : ejP * ejP = ejP := by
    refine Matrix.ext fun a b => ?_
    have h1 := congrArg (Polynomial.C : Bring →+* Polynomial Bring) (congrFun (congrFun hej_idem a) b)
    simpa only [ejP, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, map_add, map_mul] using h1
  let M : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := (X : Polynomial Bring) • ejP + (1 - ejP)
  let ψ₀ : (Fin 2 → Polynomial F) →ₗ[F] F :=
    { toFun := fun v => BtoF (lam * xj) * (v 0).eval 0 + BtoF (mu * yj) * (v 1).eval 0
      map_add' := fun v w => by simp only [Pi.add_apply, eval_add]; ring
      map_smul' := fun c v => by simp only [Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : LinearMap.range (polyMatMap (mapPolyMat BtoF M)) = LinearMap.ker ψ₀ := by
    ext v; constructor
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have h0 : ∀ a : Fin 2, ((polyMatMap (mapPolyMat BtoF M) w) a).eval 0 =
          ∑ b : Fin 2, (1 - ej.map BtoF) a b * (w b).eval 0 := fun a => by
        simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a = b <;> simp [hab, M, ejP, mapPolyMat]
      simp only [ψ₀, LinearMap.coe_mk, AddHom.coe_mk, h0, Fin.sum_univ_two]
      have hrow : ∀ b : Fin 2,
          BtoF (lam * xj) * (1 - ej.map BtoF) 0 b + BtoF (mu * yj) * (1 - ej.map BtoF) 1 b = 0 := by
        intro b
        have hF := congrArg BtoF (congrFun (congrFun hej_idem 0) b)
        rw [hej_def] at hF ⊢
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_add, map_mul] at hF ⊢
        fin_cases b
        · have h10 : (1 : Fin 2) ≠ 0 := by omega
          simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
            ↓reduceIte, if_neg h10, map_mul] at hF ⊢
          linear_combination -hF
        · have h01 : (0 : Fin 2) ≠ 1 := by omega
          simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            ↓reduceIte, if_neg h01, map_mul] at hF ⊢
          linear_combination -hF
      have hcomb : BtoF (lam * xj) * ((1 - ej.map BtoF) 0 0 * (w 0).eval 0 + (1 - ej.map BtoF) 0 1 * (w 1).eval 0) +
          BtoF (mu * yj) * ((1 - ej.map BtoF) 1 0 * (w 0).eval 0 + (1 - ej.map BtoF) 1 1 * (w 1).eval 0) =
          (BtoF (lam * xj) * (1 - ej.map BtoF) 0 0 + BtoF (mu * yj) * (1 - ej.map BtoF) 1 0) * (w 0).eval 0 +
          (BtoF (lam * xj) * (1 - ej.map BtoF) 0 1 + BtoF (mu * yj) * (1 - ej.map BtoF) 1 1) * (w 1).eval 0 := by ring
      rw [hcomb, hrow 0, hrow 1, zero_mul, zero_mul, add_zero]
    · intro hv0
      rw [LinearMap.mem_ker] at hv0
      have hej0 : BtoF (lam * xj) * (v 0).eval 0 + BtoF (mu * yj) * (v 1).eval 0 = 0 := hv0
      have hej1 : BtoF (lam * yj) * (v 0).eval 0 + BtoF (mu * zj) * (v 1).eval 0 = 0 := by
        have hxj0 : BtoF xj ≠ 0 := fun h => hxj (BtoF_injective (by rw [map_zero]; exact h))
        apply mul_left_cancel₀ hxj0
        have hxzF : BtoF xj * BtoF zj = BtoF yj ^ 2 := by rw [← map_mul, ← map_pow, hxz]
        have hcalc : BtoF xj * (BtoF (lam * yj) * (v 0).eval 0 + BtoF (mu * zj) * (v 1).eval 0) =
            BtoF yj * (BtoF (lam * xj) * (v 0).eval 0 + BtoF (mu * yj) * (v 1).eval 0) := by
          have h1 : BtoF xj * (BtoF lam * BtoF yj * (v 0).eval 0 + BtoF mu * BtoF zj * (v 1).eval 0) =
              BtoF yj * BtoF lam * BtoF xj * (v 0).eval 0 + BtoF mu * (BtoF xj * BtoF zj) * (v 1).eval 0 := by ring
          have h2 : BtoF yj * BtoF lam * BtoF xj * (v 0).eval 0 + BtoF mu * (BtoF yj ^ 2) * (v 1).eval 0 =
              BtoF yj * (BtoF lam * BtoF xj * (v 0).eval 0 + BtoF mu * BtoF yj * (v 1).eval 0) := by ring
          simp only [map_mul]; rw [h1, hxzF, h2]
        rw [hcalc, hej0, mul_zero, mul_zero]
      let ev : Fin 2 → Polynomial F := polyMatMap (mapPolyMat BtoF ejP) v
      have hdvd : ∀ a : Fin 2, ∃ q : Polynomial F, X * q = ev a := fun a => by
        suffices h : (X : Polynomial F) ∣ ev a by rcases h with ⟨q, hq⟩; exact ⟨q, hq.symm⟩
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        fin_cases a
        · simpa [ev, polyMatMap, Fin.sum_univ_two, ejP, hej_def, mapPolyMat] using hej0
        · simpa [ev, polyMatMap, Fin.sum_univ_two, ejP, hej_def, mapPolyMat] using hej1
      choose qf hqf using hdvd
      refine ⟨fun a => qf a + (v a - ev a), ?_⟩
      have hejP_ev : polyMatMap (mapPolyMat BtoF ejP) ev = ev := by
        rw [polyMatMap_comp, ← mapPolyMat_mul, hejP]
      have hejP_qf : polyMatMap (mapPolyMat BtoF ejP) (fun a => X * qf a) = ev := by
        rw [show (fun a => X * qf a) = ev from funext hqf, hejP_ev]
      funext a
      have hXcomm : ∀ u : Fin 2 → Polynomial F,
          polyMatMap (mapPolyMat BtoF ejP) (fun b => X * u b) a =
            X * polyMatMap (mapPolyMat BtoF ejP) u a := fun u => by
        simp only [polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hqf_eq : X * polyMatMap (mapPolyMat BtoF ejP) qf a = ev a := by
        rw [← hXcomm, congrFun hejP_qf a]
      have hvev : polyMatMap (mapPolyMat BtoF ejP) (fun b => v b - ev b) a = 0 := by
        change polyMatMap (mapPolyMat BtoF ejP) (v - ev) a = 0
        rw [map_sub, hejP_ev, sub_self]; rfl
      have hMapp : ∀ u : Fin 2 → Polynomial F,
          polyMatMap (mapPolyMat BtoF M) u a =
            X * polyMatMap (mapPolyMat BtoF ejP) u a + (u a - polyMatMap (mapPolyMat BtoF ejP) u a) := fun u => by
        simp only [M, polyMatMap, LinearMap.coe_mk, AddHom.coe_mk, mapPolyMat,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
          Matrix.one_apply, Fin.sum_univ_two]
        fin_cases a <;> simp <;> ring
      have hqf_eq2 : polyMatMap (mapPolyMat BtoF ejP) qf a = qf a :=
        mul_left_cancel₀ Polynomial.X_ne_zero (hqf_eq.trans (hqf a).symm)
      change (polyMatMap (mapPolyMat BtoF M) (qf + (v - ev))) a = v a
      rw [map_add, Pi.add_apply, hMapp qf, hMapp (v - ev), hqf_eq, hqf_eq2]
      have hvev' : polyMatMap (mapPolyMat BtoF ejP) (v - ev) a = 0 := hvev
      rw [hvev', Pi.sub_apply, mul_zero, sub_zero, sub_self, add_zero]
      ring
  have hψ₀_surj : Function.Surjective ψ₀ := fun c => by
    have hxj0 : BtoF xj ≠ 0 := fun h => hxj (BtoF_injective (by rw [map_zero]; exact h))
    have h1 : BtoF (lam * xj) * BtoF xj + BtoF (mu * yj) * BtoF yj = BtoF xj := by
      rw [← map_mul, ← map_mul, ← map_add]; congr 1
      calc lam * xj * xj + mu * yj * yj = lam * xj * xj + mu * (yj ^ 2) := by ring
        _ = xj * (lam * xj + mu * zj) := by rw [← hxz]; ring
        _ = xj := by rw [hbez, mul_one]
    refine ⟨![C (c * (BtoF xj)⁻¹ * BtoF xj), C (c * (BtoF xj)⁻¹ * BtoF yj)], ?_⟩
    simp only [ψ₀, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C]
    calc BtoF (lam * xj) * (c * (BtoF xj)⁻¹ * BtoF xj) + BtoF (mu * yj) * (c * (BtoF xj)⁻¹ * BtoF yj)
        = c * (BtoF xj)⁻¹ * (BtoF (lam * xj) * BtoF xj + BtoF (mu * yj) * BtoF yj) := by ring
      _ = c := by rw [h1, inv_mul_cancel_right₀ hxj0]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (ψ₀.quotKerEquivOfSurjective hψ₀_surj)

/-- An idempotent matrix `ej ∈ M_2(Bring)` yields `α = T • ej + (1 - ej) ∈ GL_2(Aring)` lifting to
`M = X • ej + (1 - ej) ∈ M_2(Bring[X])` with shift `N = 0`. -/
noncomputable def idempGL (ej : Matrix (Fin 2) (Fin 2) Bring) (hej : ej * ej = ej) :
    {α : Matrix.GeneralLinearGroup (Fin 2) Aring //
      ∀ a b, algebraMap (Polynomial Bring) Aring
        (((X : Polynomial Bring) • ej.map Polynomial.C + (1 - ej.map Polynomial.C)) a b) =
        α.1 a b * (algebraMap (Polynomial Bring) Aring X) ^ 0} := by
  let ejP : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := ej.map Polynomial.C
  have hejP : ejP * ejP = ejP := by
    refine Matrix.ext fun a b => ?_
    have h1 := congrArg (Polynomial.C : Bring →+* Polynomial Bring) (congrFun (congrFun hej a) b)
    simpa only [ejP, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, map_add, map_mul] using h1
  let M : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := (X : Polynomial Bring) • ejP + (1 - ejP)
  let M' : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := ejP + (X : Polynomial Bring) • (1 - ejP)
  have h1e : (1 - ejP) * (1 - ejP) = 1 - ejP := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hejP, sub_self, sub_zero]
  have he1 : ejP * (1 - ejP) = 0 := by rw [mul_sub, mul_one, hejP, sub_self]
  have h1e' : (1 - ejP) * ejP = 0 := by rw [sub_mul, one_mul, hejP, sub_self]
  have hMM' : M * M' = (X : Polynomial Bring) • 1 := by
    simp only [M, M', add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hejP, h1e, he1, h1e',
      smul_zero, add_zero, zero_add]
    refine Matrix.ext fun a b => ?_; simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hM'M : M' * M = (X : Polynomial Bring) • 1 := by
    simp only [M, M', add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hejP, h1e, he1, h1e',
      smul_zero, add_zero, zero_add]
    refine Matrix.ext fun a b => ?_; simp [Matrix.smul_apply, smul_eq_mul]; ring
  let αM : Matrix (Fin 2) (Fin 2) Aring := M.map (algebraMap (Polynomial Bring) Aring)
  let αN : Matrix (Fin 2) (Fin 2) Aring :=
    (LaurentPolynomial.T (-1) : Aring) • M'.map (algebraMap (Polynomial Bring) Aring)
  have hinv : ∀ (P Q : Matrix (Fin 2) (Fin 2) (Polynomial Bring)),
      P * Q = (X : Polynomial Bring) • 1 →
      (P.map (algebraMap _ Aring)) * ((LaurentPolynomial.T (-1) : Aring) • Q.map (algebraMap _ Aring)) = 1 :=
    fun P Q hPQ => by
      rw [Matrix.mul_smul, ← Matrix.map_mul, hPQ]
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
          LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X,
          ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
      · simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply_ne hab,
          mul_zero, map_zero]
  exact ⟨⟨αM, αN, hinv M M' hMM', by rw [Matrix.smul_mul, ← Matrix.mul_smul]; exact hinv M' M hM'M⟩,
    fun a b => by simp [αM, M, ejP]⟩

/-- Rank-1 formula for `latticeParity i P` under a 1D isomorphism `ψ : V ≃ₗ[F] F` sending `P.LR`
to `R0` and `P.LO` to `(Ovi i) · genO`. -/
lemma latticeParity_of_rank1 (i : ℕ) {V : Type} [AddCommGroup V] [Module F V]
    [Module R0 V] [IsScalarTower R0 F V] [Module (Ovi i) V] [IsScalarTower (Ovi i) F V]
    [FiniteDimensional F V] (P : LatticePair i V) (ψ : V ≃ₗ[F] F)
    (genO : F) (hgenO : genO ≠ 0)
    (hLR : ∀ q : V, q ∈ P.LR ↔ ∃ r : R0, ψ q = algebraMap R0 F r)
    (hLO : ∀ q : V, q ∈ P.LO ↔ ∃ r : Ovi i, ψ q = r.1 * genO) :
    latticeParity i P = viMod2 i genO⁻¹ := by
  let vR0 : P.LR := ⟨ψ.symm 1, (hLR _).mpr ⟨1, by simp⟩⟩
  have hvR_smul : ∀ r : R0, ψ (r • vR0).1 = algebraMap R0 F r := fun r => by
    change ψ (r • ψ.symm 1) = algebraMap R0 F r
    rw [← algebraMap_smul F r (ψ.symm 1), map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  let bR : Module.Basis (Fin 1) R0 P.LR :=
    Module.Basis.mk (v := fun _ : Fin 1 => vR0)
      (Fintype.linearIndependent_iff.mpr fun g hg k => by
        fin_cases k
        rw [Fin.sum_univ_one] at hg
        have h0 : ψ (g 0 • vR0).1 = 0 := by rw [hg, ZeroMemClass.coe_zero, map_zero]
        rw [hvR_smul] at h0
        exact IsFractionRing.injective R0 F (by rw [map_zero]; exact h0))
      (fun ⟨q, hq⟩ _ => by
        rcases (hLR q).mp hq with ⟨r, hr⟩
        have heq : r • vR0 = ⟨q, hq⟩ := Subtype.ext (ψ.injective (by rw [hvR_smul, hr]))
        exact heq ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩))
  let bF : Module.Basis (Fin 1) F V :=
    (Module.Basis.singleton (Fin 1) F).map ψ.symm
  let vO0 : P.LO := ⟨ψ.symm genO, (hLO _).mpr ⟨1, by simp⟩⟩
  have hvO_smul : ∀ r : Ovi i, ψ (r • vO0).1 = r.1 * genO := fun r => by
    change ψ (r • ψ.symm genO) = r.1 * genO
    rw [← algebraMap_smul F r (ψ.symm genO), map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]
    rfl
  let cO : Module.Basis (Fin 1) (Ovi i) P.LO :=
    Module.Basis.mk (v := fun _ : Fin 1 => vO0)
      (Fintype.linearIndependent_iff.mpr fun g hg k => by
        fin_cases k
        rw [Fin.sum_univ_one] at hg
        have h0 : ψ (g 0 • vO0).1 = 0 := by rw [hg, ZeroMemClass.coe_zero, map_zero]
        rw [hvO_smul] at h0
        exact Subtype.ext ((mul_eq_zero.mp h0).resolve_right hgenO))
      (fun ⟨q, hq⟩ _ => by
        rcases (hLO q).mp hq with ⟨r, hr⟩
        have heq : r • vO0 = ⟨q, hq⟩ := Subtype.ext (ψ.injective (by rw [hvO_smul, hr]))
        exact heq ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩))
  let cF : Module.Basis (Fin 1) F V :=
    Module.Basis.mk (v := fun _ : Fin 1 => ψ.symm genO)
      (Fintype.linearIndependent_iff.mpr fun g hg k => by
        fin_cases k
        rw [Fin.sum_univ_one] at hg
        have h0 : ψ (g 0 • ψ.symm genO) = 0 := by rw [hg, map_zero]
        rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right hgenO)
      (fun q _ => by
        have heq : (ψ q * genO⁻¹) • ψ.symm genO = q := ψ.injective (by
          rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, inv_mul_cancel_right₀ hgenO])
        exact heq ▸ Submodule.smul_mem _ (ψ q * genO⁻¹) (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩))
  rw [latticeParity_spec i P bR bF
    (fun k => by fin_cases k; simp [bF, bR, vR0]) cO cF
    (fun k => by fin_cases k; simp [cF, cO, vO0]),
    Matrix.det_unique]
  have hentry : (cF.toMatrix bF) 0 0 = genO⁻¹ := by
    have hrep : bF 0 = genO⁻¹ • cF 0 := ψ.injective (by simp [bF, cF, inv_mul_cancel₀ hgenO])
    have := congrArg (fun w => cF.repr w 0) hrep
    simpa [Module.Basis.toMatrix_apply] using this
  exact congrArg (viMod2 i) hentry

lemma exists_witnessK1 (j : ℕ) :
    ∃ g : OMA.S_mo_331526.AlgebraicK Aring 1,
      ∀ i : ℕ, Multiplicative.toAdd (thetaK1 g i) = if i = j then (1 : ZMod 2) else 0 := by
  rcases isCoprime_qiB_ziB j with ⟨lam, mu, hbez⟩
  let xj := qiB j
  let yj := piB j
  let zj := ziB j
  have hxz : xj * zj = yj ^ 2 := qiB_mul_ziB j
  let ej : Matrix (Fin 2) (Fin 2) Bring := !![lam * xj, mu * yj; lam * yj, mu * zj]
  have hej_idem : ej * ej = ej := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      simp only [ej, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · calc lam * xj * (lam * xj) + mu * yj * (lam * yj)
          = lam * (lam * xj * xj + mu * yj ^ 2) := by ring
        _ = lam * xj * (lam * xj + mu * zj) := by rw [← hxz]; ring
        _ = lam * xj := by rw [hbez, mul_one]
    · calc lam * xj * (mu * yj) + mu * yj * (mu * zj)
          = mu * yj * (lam * xj + mu * zj) := by ring
        _ = mu * yj := by rw [hbez, mul_one]
    · calc lam * yj * (lam * xj) + mu * zj * (lam * yj)
          = lam * yj * (lam * xj + mu * zj) := by ring
        _ = lam * yj := by rw [hbez, mul_one]
    · calc lam * yj * (mu * yj) + mu * zj * (mu * zj)
          = mu * (lam * yj ^ 2 + mu * zj * zj) := by ring
        _ = mu * zj * (lam * xj + mu * zj) := by rw [← hxz]; ring
        _ = mu * zj := by rw [hbez, mul_one]
  let ejP : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := ej.map Polynomial.C
  let M : Matrix (Fin 2) (Fin 2) (Polynomial Bring) := (X : Polynomial Bring) • ejP + (1 - ejP)
  let α : Matrix.GeneralLinearGroup (Fin 2) Aring := (idempGL ej hej_idem).1
  have hlift : ∀ a b, algebraMap (Polynomial Bring) Aring (M a b) =
      α.1 a b * (algebraMap (Polynomial Bring) Aring X) ^ 0 := (idempGL ej hej_idem).2
  refine ⟨QuotientGroup.mk (embedGL α), fun i => ?_⟩
  change Multiplicative.toAdd (thetaGL i (embedGL α)) = _
  rw [thetaGL_embedGL, glMatParity_eq_of_lift i α 0 M hlift]
  have hM : IsXInv M := isXInv_of_GL_lift α 0 M hlift
  have : FiniteDimensional F (CokerSpace M) := finiteDim_CokerSpace hM
  -- Explicit 1D isomorphism `ψ : CokerSpace M ≃ₗ[F] F` (each half <15k heartbeats)
  -- sending `v ↦ BtoF (lam * xj) * (v 0).eval 0 + BtoF (mu * yj) * (v 1).eval 0`!
  let ψ : CokerSpace M ≃ₗ[F] F := idempCokerIso (qiB_ne_zero j) hbez hxz ej rfl hej_idem
  have hψ_mk : ∀ v : Fin 2 → Polynomial F,
      ψ (Submodule.Quotient.mk v) = BtoF (lam * xj) * (v 0).eval 0 + BtoF (mu * yj) * (v 1).eval 0 :=
    fun _ => rfl
  have hxj_id : BtoF (lam * xj) * BtoF xj + BtoF (mu * yj) * BtoF yj = BtoF xj := by
    rw [← map_mul, ← map_mul, ← map_add]; congr 1
    calc lam * xj * xj + mu * yj * yj = lam * xj * xj + mu * yj ^ 2 := by ring
      _ = xj * (lam * xj + mu * zj) := by rw [← hxz]; ring
      _ = xj := by rw [hbez, mul_one]
  have hyj_id : BtoF (lam * xj) * BtoF yj + BtoF (mu * yj) * BtoF zj = BtoF yj := by
    rw [← map_mul, ← map_mul, ← map_add]; congr 1
    calc lam * xj * yj + mu * yj * zj = yj * (lam * xj + mu * zj) := by ring
      _ = yj := by rw [hbez, mul_one]
  -- Over `R0`: `ψ '' LR = R0 · 1` (generator `genR = 1`)!
  have hLR_eq : ∀ q : CokerSpace M, q ∈ (cokerPair i M hM).LR ↔
      ∃ r : R0, ψ q = algebraMap R0 F r := by
    intro q; constructor
    · rintro ⟨v, rfl⟩
      refine ⟨(lam * xj).1 * (v 0).eval 0 + (mu * yj).1 * (v 1).eval 0, ?_⟩
      have h0e : ((v 0).map (algebraMap R0 F)).eval 0 = algebraMap R0 F ((v 0).eval 0) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      have h1e : ((v 1).map (algebraMap R0 F)).eval 0 = algebraMap R0 F ((v 1).eval 0) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
      have hB : ∀ b : Bring, BtoF b = algebraMap R0 F b.1 := fun _ => rfl
      change BtoF (lam * xj) * ((v 0).map (algebraMap R0 F)).eval 0 +
        BtoF (mu * yj) * ((v 1).map (algebraMap R0 F)).eval 0 = _
      rw [h0e, h1e, hB, hB, ← map_mul, ← map_mul, ← map_add]
    · rintro ⟨r, hr⟩
      have hQ0 : algebraMap Ps Ks (Qseq j) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Ps Ks)).mpr (Qseq_irr j).ne_zero
      let r' : R0 := r * C (algebraMap Ps Ks (Qseq j))⁻¹
      have hr' : algebraMap R0 F r' * BtoF xj = algebraMap R0 F r := by
        change algebraMap R0 F r' * algebraMap R0 F xj.1 = algebraMap R0 F r; rw [← map_mul]; congr 1
        have : xj.1 = C (algebraMap Ps Ks (Qseq j)) := by simp [xj, qiB, pstToB, pstToR0]
        rw [this]; simp [r', mul_assoc, ← C_mul, inv_mul_cancel₀ hQ0]
      let v : Fin 2 → Polynomial R0 := ![C (r' * xj.1), C (r' * yj.1)]
      refine ⟨v, ψ.injective ?_⟩
      rw [hr]
      have h0v : ((v 0).map (algebraMap R0 F)).eval 0 = algebraMap R0 F r' * BtoF xj := by
        simp [v, BtoF]
      have h1v : ((v 1).map (algebraMap R0 F)).eval 0 = algebraMap R0 F r' * BtoF yj := by
        simp [v, BtoF]
      have hpsi : ψ (cokerProj (R := R0) M v) =
          BtoF (lam * xj) * ((v 0).map (algebraMap R0 F)).eval 0 +
          BtoF (mu * yj) * ((v 1).map (algebraMap R0 F)).eval 0 := rfl
      rw [hpsi, h0v, h1v]
      have hring : BtoF (lam * xj) * (algebraMap R0 F r' * BtoF xj) +
          BtoF (mu * yj) * (algebraMap R0 F r' * BtoF yj) =
          algebraMap R0 F r' * (BtoF (lam * xj) * BtoF xj + BtoF (mu * yj) * BtoF yj) := by ring
      rw [hring, hxj_id, hr']
  -- Over `Ovi i`: `ψ '' LO = (Ovi i) · genO` where `genO = BtoF yj` if `i = j`, else `1`!
  let genO : F := if i = j then BtoF yj else 1
  have hgenO_ne : genO ≠ 0 := by
    simp only [genO]; split_ifs
    · exact fun h => piB_ne_zero j (BtoF_injective (by simpa using h))
    · exact one_ne_zero
  have hLO_eq : ∀ q : CokerSpace M, q ∈ (cokerPair i M hM).LO ↔
      ∃ r : Ovi i, ψ q = r.1 * genO := by
    intro q; constructor
    · rintro ⟨v, rfl⟩
      have hval : ψ (cokerProj (R := Ovi i) M v) =
          BtoF lam * ((v 0).eval 0).1 * BtoF xj + BtoF mu * ((v 1).eval 0).1 * BtoF yj := by
        simp only [cokerProj, LinearMap.coe_mk, AddHom.coe_mk, hψ_mk, Polynomial.eval_map,
          Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, map_mul]
        change BtoF lam * BtoF xj * ((v 0).eval 0).1 + BtoF mu * BtoF yj * ((v 1).eval 0).1 = _
        ring
      by_cases hij : i = j
      · subst hij
        have hgen : genO = BtoF yj := if_pos rfl
        have hyj0 : BtoF yj ≠ 0 := fun h => piB_ne_zero i (BtoF_injective (by simpa using h))
        have hquot_mem : BtoF xj * (BtoF yj)⁻¹ ∈ Ovi i := by
          show (0 : WithTop ℤ) ≤ vi i (BtoF xj * (BtoF yj)⁻¹)
          rw [vi_mul, vi_qiB_same, vi_inv_of_eq i (vi_piB_same i)]
          change ((0 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ)
          rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
        let rF := BtoF lam * ((v 0).eval 0).1 * (BtoF xj * (BtoF yj)⁻¹) + BtoF mu * ((v 1).eval 0).1
        have hrF : rF ∈ Ovi i := (Ovi i).add_mem
          ((Ovi i).mul_mem ((Ovi i).mul_mem (lam.2 i) ((v 0).eval 0).2) hquot_mem)
          ((Ovi i).mul_mem (mu.2 i) ((v 1).eval 0).2)
        refine ⟨⟨rF, hrF⟩, ?_⟩
        rw [hval, hgen]; simp only [rF]; field_simp [hyj0]
      · have hgen : genO = 1 := if_neg hij
        let rF := BtoF lam * ((v 0).eval 0).1 * BtoF xj + BtoF mu * ((v 1).eval 0).1 * BtoF yj
        have hrF : rF ∈ Ovi i := (Ovi i).add_mem
          ((Ovi i).mul_mem ((Ovi i).mul_mem (lam.2 i) ((v 0).eval 0).2) (xj.2 i))
          ((Ovi i).mul_mem ((Ovi i).mul_mem (mu.2 i) ((v 1).eval 0).2) (yj.2 i))
        exact ⟨⟨rF, hrF⟩, by rw [hval, hgen, mul_one]⟩
    · rintro ⟨r, hr⟩
      by_cases hij : i = j
      · subst hij
        have hgen : genO = BtoF yj := if_pos rfl
        let v : Fin 2 → Polynomial (Ovi i) :=
          ![C (r * BtoOvi i yj), C (r * BtoOvi i zj)]
        refine ⟨v, ψ.injective ?_⟩
        rw [hr, hgen]
        simp only [cokerProj, LinearMap.coe_mk, AddHom.coe_mk, hψ_mk, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.map_C, eval_C]
        change BtoF (lam * xj) * (r.1 * BtoF yj) + BtoF (mu * yj) * (r.1 * BtoF zj) = r.1 * BtoF yj
        have hgoal : BtoF (lam * xj) * (r.1 * BtoF yj) + BtoF (mu * yj) * (r.1 * BtoF zj) =
            r.1 * (BtoF (lam * xj) * BtoF yj + BtoF (mu * yj) * BtoF zj) := by ring
        rw [hgoal, hyj_id]
      · have hgen : genO = 1 := if_neg hij
        have hxj0 : BtoF xj ≠ 0 := fun h => qiB_ne_zero j (BtoF_injective (by rw [map_zero]; exact h))
        have hxinv : (BtoF xj)⁻¹ ∈ Ovi i := by
          show (0 : WithTop ℤ) ≤ vi i (BtoF xj)⁻¹
          rw [vi_inv_of_eq i (vi_qiB_ne hij)]; simp
        let r' : Ovi i := r * ⟨(BtoF xj)⁻¹, hxinv⟩
        let v : Fin 2 → Polynomial (Ovi i) :=
          ![C (r' * BtoOvi i xj), C (r' * BtoOvi i yj)]
        refine ⟨v, ψ.injective ?_⟩
        rw [hr, hgen, mul_one]
        have hpsi : ψ (cokerProj (R := Ovi i) M v) =
            BtoF (lam * xj) * (r'.1 * BtoF xj) + BtoF (mu * yj) * (r'.1 * BtoF yj) := by
          simp only [cokerProj, LinearMap.coe_mk, AddHom.coe_mk, hψ_mk, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.map_C, eval_C]
          rfl
        rw [hpsi]
        have hr'v : r'.1 = r.1 * (BtoF xj)⁻¹ := rfl
        have hring : BtoF (lam * xj) * (r'.1 * BtoF xj) + BtoF (mu * yj) * (r'.1 * BtoF yj) =
            r.1 * (BtoF xj)⁻¹ * (BtoF (lam * xj) * BtoF xj + BtoF (mu * yj) * BtoF yj) := by
          rw [hr'v]; ring
        rw [hring, hxj_id, inv_mul_cancel_right₀ hxj0]
  change latticeParity i (cokerPair i M hM) = _
  rw [latticeParity_of_rank1 i (cokerPair i M hM) ψ genO hgenO_ne hLR_eq hLO_eq]
  by_cases hij : i = j
  · subst hij
    simp only [genO, ↓reduceIte]
    have hv : vi i (BtoF yj)⁻¹ = ((-1 : ℤ) : WithTop ℤ) := vi_inv_of_eq i (vi_piB_same i)
    rw [viMod2_of_eq i hv]; rfl
  · simp only [genO, if_neg hij, inv_one, viMod2_one]

/-- `K₁(A)` is NOT finitely generated! -/
lemma not_groupFG_K1_A : ¬ Group.FG (OMA.S_mo_331526.AlgebraicK Aring 1) := by
  rintro ⟨S, hS⟩
  -- Push forward to an additive `ZMod 2`-subspace spanned by `S` in `ℕ → ZMod 2`, which is finite!
  let Φ : OMA.S_mo_331526.AlgebraicK Aring 1 → (ℕ → ZMod 2) :=
    fun g i => Multiplicative.toAdd (thetaK1 g i)
  let Vsub : Submodule (ZMod 2) (ℕ → ZMod 2) := Submodule.span (ZMod 2) (Φ '' (S : Set _))
  have hmem : ∀ g : OMA.S_mo_331526.AlgebraicK Aring 1, Φ g ∈ Vsub := fun g => by
    have hg : g ∈ Subgroup.closure (S : Set _) := hS ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
      (by
        have : Φ 1 = 0 := by ext i; simp [Φ, map_one]
        rw [this]; exact Vsub.zero_mem)
      (fun x y _ _ hx hy => by
        have : Φ (x * y) = Φ x + Φ y := by ext i; simp [Φ, map_mul, toAdd_mul]
        rw [this]; exact Vsub.add_mem hx hy)
      (fun x _ hx => by
        have : Φ x⁻¹ = -Φ x := by ext i; simp [Φ, map_inv, toAdd_inv]
        rw [this]; exact Vsub.neg_mem hx)
      hg
  have : Module.Finite (ZMod 2) Vsub :=
    Module.Finite.span_of_finite (ZMod 2) (S.finite_toSet.image Φ)
  have : Finite Vsub := Module.finite_of_finite (ZMod 2)
  choose w hw using exists_witnessK1
  let emb : ℕ → Vsub := fun j => ⟨Φ (w j), hmem (w j)⟩
  have hinj : Function.Injective emb := by
    intro j₁ j₂ h
    by_contra hne
    have := congrFun (congrArg Subtype.val h) j₁
    simp only [emb, Φ, hw, ↓reduceIte, if_neg hne] at this
    exact one_ne_zero this
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_injective emb hinj)

end BassHom

end Mo331526Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331526.main) := by
  intro h
  exact Mo331526Proof.not_groupFG_K1_A
    (h Mo331526Proof.Aring Mo331526Proof.ringKrullDim_A_lt_top
      Mo331526Proof.groupFG_units_A 1 le_rfl)
