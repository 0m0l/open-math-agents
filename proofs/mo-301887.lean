import OMAStatements.S_mo_301887

/-!
The upper half of a denominator range is counted using an approximating
reduced fraction a/s. Each pair (q,p) determines the block q/s and the
integer qa-sp, and these two data recover the pair. Dirichlet approximation
is used on successively halved ranges. A single small-denominator exceptional
set works simultaneously for every range above the cutoff.
-/

namespace OMA.P_mo_301887

open OMA.S_mo_301887
open MeasureTheory Set

private lemma mem_hits {α x : ℝ} {Q : ℕ} {u : ℕ × ℕ} :
    u ∈ hits α x Q ↔
      1 ≤ u.1 ∧ u.1 ≤ Q ∧ 1 ≤ u.2 ∧ u.2 < u.1 ∧
      |x - (u.2 : ℝ) / u.1| < (u.1 : ℝ) ^ (-α) / u.1 := by
  classical
  simp only [hits, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq₀, hqQ⟩, hp₀, _⟩, hpq, h⟩
    exact ⟨hq₀, hqQ, hp₀, hpq, h⟩
  · rintro ⟨hq₀, hqQ, hp₀, hpq, h⟩
    exact ⟨⟨⟨hq₀, hqQ⟩, hp₀, hpq.le.trans hqQ⟩, hpq, h⟩

private lemma upper_split (α x : ℝ) (Q : ℕ) :
    ((hits α x Q).card : ℝ) ≤ (hits α x (Q / 2)).card +
      ((hits α x Q).filter (fun u => Q / 2 < u.1)).card := by
  classical
  have hs : hits α x Q ⊆ hits α x (Q / 2) ∪
      (hits α x Q).filter (fun u => Q / 2 < u.1) := by
    intro u hu
    by_cases h : Q / 2 < u.1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,h⟩)
    · have hmem := mem_hits.mp hu
      exact Finset.mem_union_left _ (mem_hits.mpr
        ⟨hmem.1, le_of_not_gt h, hmem.2.2⟩)
  exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

private lemma inverse_pow_mul {t : ℝ} (ht : 0 < t) (α : ℝ) :
    t ^ α * t ^ (-α) = 1 := by
  rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]

private lemma pow_mul_base {t : ℝ} (ht : 0 < t) (α : ℝ) :
    t * t ^ (-α) = t ^ (1 - α) := by
  calc
    t * t ^ (-α) = t ^ (1 : ℝ) * t ^ (-α) := by rw [Real.rpow_one]
    _ = t ^ (1 - α) := by rw [← Real.rpow_add ht]; rfl

private lemma negpow_half {α Q q : ℝ} (hα : 0 < α) (hα' : α < 1 / 3)
    (hQ : 0 < Q) (hq : Q / 2 ≤ q) :
    q ^ (-α) ≤ 2 * Q ^ (-α) := by
  have hhalf : 0 < Q / 2 := by positivity
  have htwo : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show α ≤ 1 by linarith)
  calc
    q ^ (-α) ≤ (Q / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hhalf hq (by linarith)
    _ = 2 ^ α * Q ^ (-α) := by
      rw [Real.div_rpow hQ.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ 2 * Q ^ (-α) := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hQ.le _)

private lemma encoded_injective (a : ℤ) (s : ℕ) (hs : 0 < s)
    (hc : IsCoprime (s : ℤ) a) :
    Function.Injective (fun u : ℕ × ℕ =>
      (u.1 / s, (u.1 : ℤ) * a - (s : ℤ) * u.2)) := by
  intro u v hv
  have hdiv := congrArg Prod.fst hv
  have heq := congrArg Prod.snd hv
  dsimp at hdiv heq
  have hdvd : (s : ℤ) ∣ ((u.1 : ℤ) - v.1) * a := by
    refine ⟨(u.2 : ℤ) - v.2, ?_⟩
    linear_combination heq
  have hdiff : (s : ℤ) ∣ (u.1 : ℤ) - v.1 :=
    hc.dvd_of_dvd_mul_right hdvd
  have hu := Nat.mod_add_div u.1 s
  have hv' := Nat.mod_add_div v.1 s
  rw [hdiv] at hu
  have hrange₁ := Nat.mod_lt u.1 hs
  have hrange₂ := Nat.mod_lt v.1 hs
  have habs : |(u.1 : ℤ) - v.1| < (s : ℤ) := by
    rw [abs_lt]
    omega
  obtain ⟨c, hc⟩ := hdiff
  have hc0 : c = 0 := by
    by_contra h
    have hcpos : 0 < |c| := abs_pos.mpr h
    have hc1 : 1 ≤ |c| := by omega
    rw [hc, abs_mul, abs_of_nonneg (Int.natCast_nonneg s)] at habs
    nlinarith [show (0:ℤ) < s by exact_mod_cast hs]
  have hq : u.1 = v.1 := by simp [hc0] at hc; exact_mod_cast sub_eq_zero.mp hc
  have hp : u.2 = v.2 := by
    rw [hq, sub_right_inj] at heq
    have hs' : (s : ℤ) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hs' heq
  exact Prod.ext hq hp

private lemma upper_hits {α x : ℝ} {Q s : ℕ} {a : ℤ}
    (hα : 0 < α) (hα' : α < 1 / 3) (hs : 0 < s) (hsQ : s ≤ Q)
    (hc : IsCoprime (s : ℤ) a) (hsbig : (Q : ℝ)^α ≤ s)
    (happrox : |(s : ℝ) * x - a| ≤ 1 / ((Q : ℝ) + 1)) :
    (((hits α x Q).filter (fun u => Q / 2 < u.1)).card : ℝ) ≤
      14 * (Q : ℝ) ^ (1 - α) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le hs hsQ
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let w : ℝ := (Q : ℝ) ^ (-α)
  have hw : 0 < w := Real.rpow_pos_of_pos hQ _
  have hsw : 1 ≤ (s : ℝ) * w := by
    rw [← inverse_pow_mul hQ α]
    exact mul_le_mul_of_nonneg_right hsbig hw.le
  let L : ℤ := ⌊1 + 2 * s * w⌋
  have hL : (L : ℝ) ≤ 1 + 2 * s * w := Int.floor_le _
  have hL0 : 0 ≤ L := Int.le_floor.mpr (by simp only [Int.cast_zero]; positivity)
  let U := (hits α x Q).filter (fun u => Q / 2 < u.1)
  let V := (Finset.range (Q / s + 1)) ×ˢ (Finset.Icc (-L) L)
  have hcard : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn
      (fun u : ℕ × ℕ => (u.1 / s, (u.1 : ℤ) * a - (s : ℤ) * u.2))
    · intro u hu
      have hh := Finset.mem_filter.mp hu
      obtain ⟨hq₀, hqQ, hp₀, hpq, ha⟩ := mem_hits.mp hh.1
      have hq : (0 : ℝ) < u.1 := by exact_mod_cast (show 0 < u.1 by omega)
      have hlarge : (Q : ℝ) / 2 ≤ u.1 := by
        have : Q ≤ 2 * u.1 := by omega
        have ht : (Q : ℝ) ≤ 2 * u.1 := by exact_mod_cast this
        linarith
      have he : |(u.1 : ℝ) * x - u.2| ≤ 2 * w := by
        have hmul := (lt_div_iff₀ hq).mp ha
        have hid : (u.1 : ℝ) * (x - (u.2 : ℝ) / u.1) = (u.1 : ℝ) * x - u.2 := by
          field_simp
        rw [← hid, abs_mul, abs_of_pos hq, mul_comm]
        exact hmul.le.trans (negpow_half hα hα' hQ hlarge)
      have hqr : (u.1 : ℝ) ≤ Q := by exact_mod_cast hqQ
      have hhconst : (u.1 : ℝ) * (1 / ((Q : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have hdecomp : (u.1 : ℝ) * a - (s : ℝ) * u.2 =
          (u.1 : ℝ) * (a - s * x) + (s : ℝ) * ((u.1 : ℝ) * x - u.2) := by ring
      have habs : |(u.1 : ℝ) * a - (s : ℝ) * u.2| ≤ 1 + 2 * s * w := by
        rw [hdecomp]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos hsR, abs_sub_comm (a : ℝ)]
        have h₁ := (mul_le_mul_of_nonneg_left happrox hq.le).trans hhconst
        have h₂ := mul_le_mul_of_nonneg_left he hsR.le
        linarith
      have hz : |(u.1 : ℤ) * a - (s : ℤ) * u.2| ≤ L := by
        apply Int.le_floor.mpr
        exact_mod_cast habs
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr (abs_le.mp hz)⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hqQ)
    · exact (encoded_injective a s hs hc).injOn
  have hv₁ : ((Q / s + 1 : ℕ) : ℝ) ≤ 2 * ((Q : ℝ) / s) := by
    have hdiv : ((Q / s : ℕ) : ℝ) ≤ (Q : ℝ) / s := by
      apply (le_div_iff₀ hsR).mpr
      exact_mod_cast Nat.div_mul_le_self Q s
    have hbase : 1 ≤ (Q : ℝ) / s := (le_div_iff₀ hsR).mpr (by
      rw [one_mul]
      exact_mod_cast hsQ)
    push_cast
    linarith
  have hv₂ : ((Finset.Icc (-L) L).card : ℝ) ≤ 7 * (s : ℝ) * w := by
    have ht := Int.card_Icc_of_le (-L) L (by omega)
    have hcast : ((Finset.Icc (-L) L).card : ℝ) = (L : ℝ) + 1 - -(L : ℝ) := by
      exact_mod_cast ht
    rw [hcast]
    linarith
  have hcR : (U.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hcard
  calc
    (U.card : ℝ) ≤ (V.card : ℝ) := hcR
    _ ≤ (2 * ((Q : ℝ) / s)) * (7 * (s : ℝ) * w) := by
      simp only [V, Finset.card_product, Finset.card_range, Nat.cast_mul]
      exact mul_le_mul hv₁ hv₂ (Nat.cast_nonneg _) (by positivity)
    _ = 14 * (Q : ℝ) ^ (1 - α) := by
      rw [← pow_mul_base hQ α]
      dsimp [w]
      field_simp
      ring

private def window (B s : ℕ) (a : ℤ) : Set ℝ :=
  Icc ((a : ℝ) / s - 1 / ((s : ℝ) * B))
      ((a : ℝ) / s + 1 / ((s : ℝ) * B))

private def exceptional (B D : ℕ) : Set ℝ :=
  ⋃ i : Fin D, ⋃ j : Fin (i.val + 2), window B (i.val + 1) (j.val : ℤ)

private lemma window_measure (B s : ℕ) (a : ℤ) :
    volume (window B s a) = ENNReal.ofReal (2 / ((s : ℝ) * B)) := by
  rw [window, Real.volume_Icc]
  congr 1
  ring

private lemma exceptional_measure {B D : ℕ} (hB : 0 < B) :
    volume (exceptional B D) ≤ ENNReal.ofReal (4 * D / (B : ℝ)) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have haux (s : ℕ) (hs : 0 < s) :
      (∑ _ : Fin (s + 1), ENNReal.ofReal (2 / ((s : ℝ) * B))) ≤
        ENNReal.ofReal (4 / (B : ℝ)) := by
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ↑(s+1))]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [← mul_div_assoc, ← div_div, div_le_div_iff_of_pos_right hBR, div_le_iff₀ hsR]
    linarith
  calc
    volume (exceptional B D) ≤ ∑ i : Fin D,
        volume (⋃ j : Fin (i.val + 2), window B (i.val + 1) (j.val : ℤ)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin D, ENNReal.ofReal (4 / (B : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      refine (measure_iUnion_fintype_le _ _).trans ?_
      simp only [window_measure]
      exact haux (i.val + 1) (Nat.succ_pos _)
    _ = ENNReal.ofReal (4 * D / (B : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg D)]
      congr 1
      ring

private lemma reduced_approx {x : ℝ} {B D Q : ℕ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hB : 0 < B) (hBQ : B ≤ Q) (hgood : x ∉ exceptional B D) :
    ∃ s : ℕ, ∃ a : ℤ, 0 < s ∧ s ≤ Q ∧ D < s ∧
      IsCoprime (s : ℤ) a ∧ |(s : ℝ)*x - a| ≤ 1 / ((Q : ℝ) + 1) := by
  obtain ⟨t, ht, htQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x (lt_of_lt_of_le hB hBQ)
  let s := t.den
  let a := t.num
  have hs : 0 < s := t.den_pos
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hBQ' : (B : ℝ) ≤ Q := by exact_mod_cast hBQ
  have hQ : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le hB hBQ
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [Rat.cast_def] at ht
  change |x - (a : ℝ) / s| ≤ 1 / (((Q : ℝ) + 1) * s) at ht
  have hc : IsCoprime (s : ℤ) a := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd, a, s] using t.reduced.symm.gcd_eq_one
  have hnorm : |(s : ℝ)*x - a| ≤ 1 / ((Q : ℝ) + 1) := by
    have he : (s : ℝ) * (x - (a : ℝ) / s) = (s : ℝ) * x - a := by field_simp
    rw [← he, abs_mul, abs_of_pos hsR]
    calc
      (s : ℝ) * |x - (a : ℝ) / s| ≤ (s : ℝ) * (1 / (((Q : ℝ)+1)*s)) :=
        mul_le_mul_of_nonneg_left ht hsR.le
      _ = 1 / ((Q : ℝ) + 1) := by field_simp
  refine ⟨s, a, hs, htQ, ?_, hc, hnorm⟩
  by_contra! hsmall
  have habs1 : |(s : ℝ) * x - a| < 1 := by
    apply hnorm.trans_lt
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < (Q:ℝ)+1)).mpr
    linarith
  have hm := abs_lt.mp habs1
  have hxs0 := mul_nonneg hsR.le hx.1
  have hxs1 : (s : ℝ) * x ≤ s := by simpa using mul_le_mul_of_nonneg_left hx.2 hsR.le
  have halo : (-1 : ℤ) < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith [hm.2])
  have hahi : a < (s : ℤ) + 1 := by exact_mod_cast (show (a : ℝ) < s + 1 by linarith [hm.1])
  have ham : 0 ≤ a := by omega
  have has : a.toNat ≤ s := by omega
  have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ham
  let i : Fin D := ⟨s - 1, by omega⟩
  have hi : i.val + 1 = s := by dsimp [i]; omega
  let j : Fin (i.val + 2) := ⟨a.toNat, by omega⟩
  have hxI : x ∈ window B s a := by
    have hb := ht.trans (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (s:ℝ)*B)
      (by nlinarith [mul_le_mul_of_nonneg_right hBQ' hsR.le]))
    have haux := abs_le.mp hb
    exact ⟨by linarith [haux.1], by linarith [haux.2]⟩
  apply hgood
  apply Set.mem_iUnion.mpr
  refine ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
  rwa [hi, show (j.val : ℤ) = a from hcast]

private lemma bound_hits {α x : ℝ} {B D K : ℕ} (hα : 0 < α) (hα' : α < 1 / 3)
    (hB : 0 < B) (hD : (K : ℝ) ^ α ≤ D) (hx : x ∈ Icc (0 : ℝ) 1)
    (hgood : x ∉ exceptional B D) (Q : ℕ) (hQK : Q ≤ K) :
    ((hits α x Q).card : ℝ) ≤ 56 * (Q : ℝ) ^ (1 - α) + (B : ℝ)^2 := by
  classical
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hQB : Q < B
    · have hc : (hits α x Q).card ≤ Q * Q := by
        unfold hits
        simpa [Finset.card_product, Nat.card_Icc] using
          (Finset.card_filter_le
            (s := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q))
            (p := fun u => u.2 < u.1 ∧
              |x - (u.2 : ℝ) / u.1| < (u.1 : ℝ) ^ (-α) / u.1))
      have hcR : ((hits α x Q).card : ℝ) ≤ (Q : ℝ)*(Q : ℝ) := by exact_mod_cast hc
      have hQB' : (Q : ℝ) ≤ B := by exact_mod_cast hQB.le
      nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 56) (Real.rpow_nonneg (Nat.cast_nonneg Q) (1-α)),
        Nat.cast_nonneg (α := ℝ) Q]
    · have hBQ : B ≤ Q := le_of_not_gt hQB
      have hp : 0 < Q := lt_of_lt_of_le hB hBQ
      obtain ⟨s,a,hs,hsQ,hsD,hc,ha⟩ := reduced_approx hx hB hBQ hgood
      have hsA : (Q : ℝ)^α ≤ s :=
        ((Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQK) hα.le).trans hD).trans
          (by exact_mod_cast hsD.le)
      have hhi := upper_hits hα hα' hs hsQ hc hsA ha
      have hhalfNat : Q / 2 < Q := by omega
      have hlo := ih _ hhalfNat (hhalfNat.le.trans hQK)
      have hQR : (0:ℝ) < Q := by exact_mod_cast hp
      have hhalf : ((Q / 2 : ℕ) : ℝ) ≤ (Q : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        exact_mod_cast (show Q / 2 * 2 ≤ Q by omega)
      have hf : (1 / 2 : ℝ) ^ (1 - α) ≤ 3 / 4 := by
        have ht : (1 / 2 : ℝ) ^ (1 - α) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        rw [← Real.sqrt_eq_rpow] at ht
        have hsqrt : Real.sqrt (1 / 2) ≤ 3 / 4 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1 / 2), Real.sqrt_nonneg (1 / 2)]
        exact ht.trans hsqrt
      have hr : (((Q / 2 : ℕ) : ℝ) ^ (1 - α)) ≤ (3 / 4 : ℝ) * (Q : ℝ) ^ (1 - α) := calc
        _ ≤ ((Q : ℝ) / 2) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hhalf (by linarith)
        _ = (1 / 2 : ℝ) ^ (1 - α) * (Q : ℝ) ^ (1 - α) := by
          rw [show (Q : ℝ) / 2 = 1 / 2 * Q by ring,
            Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1 / 2) hQR.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hQR.le _)
      linarith [upper_split α x Q]

private lemma sum_lower {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ (1 - α) ≤ psiSum α K := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [← pow_mul_base hKp α, psiSum]
  calc
    _ = ∑ _q ∈ Finset.Icc 1 K, (K : ℝ) ^ (-α) := by
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hq2 := (Finset.mem_Icc.mp hq).2
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < q by omega))
        (by exact_mod_cast hq2) (by linarith)

theorem main :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (α : ℝ), 0 < α → α < 1 / 3 → ∀ K : ℕ, 1 ≤ K →
        volume {x ∈ Set.Icc (0 : ℝ) 1 | c * psiSum α K < count α x K} ≤
          ENNReal.ofReal (C * (K : ℝ) ^ (α - 1 / 3)) := by
  refine ⟨8, 60, by norm_num, by norm_num, ?_⟩
  intro α hα hα' K hK
  let B : ℕ := ⌈(K : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let D : ℕ := ⌈(K : ℝ) ^ α⌉₊
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hB_lower : (K : ℝ) ^ (1 / 3 : ℝ) ≤ B := Nat.le_ceil _
  have hD_lower : (K : ℝ) ^ α ≤ D := Nat.le_ceil _
  have hB1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hD1 : (1 : ℝ) ≤ (K : ℝ) ^ α := Real.one_le_rpow hK1 hα.le
  have hB0 : 0 < B := by exact_mod_cast (show (0 : ℝ) < B by linarith)
  have hB0' : (0 : ℝ) < B := by exact_mod_cast hB0
  have hB_up : (B : ℝ) ≤ 2 * (K : ℝ) ^ (1 / 3 : ℝ) := by
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg K) (1 / 3 : ℝ))
    change (B : ℝ) < (K : ℝ) ^ (1 / 3 : ℝ) + 1 at hc
    linarith
  have hD_up : (D : ℝ) ≤ 2 * (K : ℝ) ^ α := by
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg K) α)
    change (D : ℝ) < (K : ℝ) ^ α + 1 at hc
    linarith
  have hBsq : (B : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ (1 - α) := by
    have hpow : (K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ) ≤
        (K : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hK0]
      exact Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    nlinarith [mul_le_mul hB_up hB_up hB0'.le (by positivity : 0 ≤ 2 * (K : ℝ) ^ (1 / 3 : ℝ))]
  have hset : {x ∈ Set.Icc (0 : ℝ) 1 | 60 * psiSum α K < count α x K} ⊆ exceptional B D := by
    intro x hx
    by_contra hno
    have hcount := bound_hits hα hα' hB0 hD_lower hx.1 hno (K-1) (by omega)
    have hpow : ((K-1 : ℕ) : ℝ) ^ (1 - α) ≤ (K : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le K 1) (by linarith)
    have hs := sum_lower hα hK
    have hh := hx.2
    unfold count at hh
    linarith
  refine (measure_mono hset).trans (exceptional_measure hB0 |>.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  calc
    4 * (D : ℝ) / B ≤ 4 * (2 * (K : ℝ)^α) / (K : ℝ) ^ (1 / 3 : ℝ) :=
      div_le_div_iff₀ hB0' (by positivity) |>.mpr (by
        have hm := mul_le_mul_of_nonneg_right hD_up (Real.rpow_nonneg hK0.le (1 / 3 : ℝ))
        have hn := mul_le_mul_of_nonneg_left hB_lower (Real.rpow_nonneg hK0.le α)
        nlinarith)
    _ = 8 * (K : ℝ) ^ (α - 1 / 3) := by
      rw [Real.rpow_sub hK0]
      ring

end OMA.P_mo_301887

theorem OMA.solution : type_of% @OMA.S_mo_301887.main :=
  OMA.P_mo_301887.main
