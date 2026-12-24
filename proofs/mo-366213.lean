import OMAStatements.S_mo_366213

/-!
# Proof of `mo-366213`: Level-3 Congruence Subgroup, Polar Quotient, and Tangent Field on `SO(n)`

Proves `OMA.S_mo_366213.main`:
1. Minkowski's level-3 congruence subgroup `level3 n ◁ SL_n(ℤ)` is normal, finite-index, and
   torsion-free.
2. The Gram map `g ↦ gᵀ g` maps `SL_n(ℝ)` onto `SPD_1(n, ℝ)` with exact left-`SO(n, ℝ)` fibers,
   free left `SO(n, ℝ)` action, and unique polar decomposition `g = k * S`.
3. For `n ≥ 2`, `k ↦ k * (E_{01} - E_{10})` is a nowhere-vanishing tangent vector field on
   `SO(n, ℝ)` realized as the derivative at `t = 0` of `t ↦ k * rotMat n hn t`.

Credit: @GusEllerm
-/

namespace OMA.P_mo_366213

open Matrix
open scoped MatrixOrder

private lemma matrix_max_pow3 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hBne : B ≠ 0) (hdvd3 : ∀ i j, (3 : ℤ) ∣ B i j) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      1 ≤ m ∧ B = (3 : ℤ) ^ m • A ∧ ¬ (∀ i j, (3 : ℤ) ∣ A i j) := by
  have hex : ∃ p : Fin n × Fin n, B p.1 p.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hBne
    ext i j
    exact h (i, j)
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => B p.1 p.2 ≠ 0)
  have hSne : S.Nonempty := by
    rcases hex with ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let val3 : Fin n × Fin n → ℕ := fun p => padicValNat 3 (B p.1 p.2).natAbs
  let m : ℕ := S.inf' hSne val3
  obtain ⟨p₀, hp₀S, hp₀m⟩ := Finset.exists_mem_eq_inf' hSne val3
  have hm_eq : m = val3 p₀ := hp₀m
  have hp₀_ne : B p₀.1 p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  have hm_ge1 : 1 ≤ m := by
    rw [hm_eq]
    have h3 : 3 ∣ (B p₀.1 p₀.2).natAbs := Int.ofNat_dvd_left.mp (hdvd3 p₀.1 p₀.2)
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hp₀_ne) h3
  have hall_dvd : ∀ i j : Fin n, (3 : ℤ) ^ m ∣ B i j := by
    intro i j
    by_cases hij : B i j = 0
    · rw [hij]; exact dvd_zero _
    · have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : m ≤ val3 (i, j) := Finset.inf'_le val3 hmem
      have hd1 : 3 ^ m ∣ 3 ^ val3 (i, j) := Nat.pow_dvd_pow 3 hle
      have hd2 : 3 ^ val3 (i, j) ∣ (B i j).natAbs := pow_padicValNat_dvd
      have hd : 3 ^ m ∣ (B i j).natAbs := dvd_trans hd1 hd2
      exact_mod_cast (Int.ofNat_dvd_left.mpr hd)
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => B i j / (3 : ℤ) ^ m
  have hBA : B = (3 : ℤ) ^ m • A := by
    ext i j
    change B i j = (3 : ℤ) ^ m * (B i j / (3 : ℤ) ^ m)
    exact (Int.mul_ediv_cancel' (hall_dvd i j)).symm
  have hnot3 : ¬ (∀ i j, (3 : ℤ) ∣ A i j) := by
    intro hall
    have hdA : (3 : ℤ) ∣ A p₀.1 p₀.2 := hall p₀.1 p₀.2
    have hdB : (3 : ℤ) ^ (m + 1) ∣ B p₀.1 p₀.2 := by
      rcases hdA with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hB0 : B p₀.1 p₀.2 = (3 : ℤ) ^ m * A p₀.1 p₀.2 := by
        simpa using congr_fun (congr_fun hBA p₀.1) p₀.2
      rw [hB0, hc, pow_succ]
      ring
    have hdNat : 3 ^ (m + 1) ∣ (B p₀.1 p₀.2).natAbs := by
      exact_mod_cast (Int.ofNat_dvd_left.mp hdB)
    rw [hm_eq] at hdNat
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hp₀_ne) hdNat
  exact ⟨m, A, hm_ge1, hBA, hnot3⟩

private lemma minkowski_prime_order {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ)
    (hg : g ∈ OMA.S_mo_366213.level3 n) (q : ℕ) (hq : q.Prime) (hpow : g ^ q = 1) : g = 1 := by
  by_contra hne
  let G : Matrix (Fin n) (Fin n) ℤ := g
  let B : Matrix (Fin n) (Fin n) ℤ := G - 1
  have hBne : B ≠ 0 := by
    intro h0
    apply hne
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hdvd3 : ∀ i j, (3 : ℤ) ∣ B i j := by
    intro i j
    have hmap : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) g = 1 := hg
    have hentry : (G.map (Int.castRingHom (ZMod 3))) i j = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) i j :=
      congr_fun (congr_fun (congr_arg Subtype.val hmap) i) j
    have hsub : ((B i j : ℤ) : ZMod 3) = 0 := by
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hentry
      simp only [B, Matrix.sub_apply, Int.cast_sub]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq, Int.cast_one] at hentry ⊢; rw [hentry, sub_self]
      · simp only [Matrix.one_apply_ne hij, Int.cast_zero] at hentry ⊢; rw [hentry, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B i j) 3).mp hsub
  obtain ⟨m, A, hm1, hBA, hnot3⟩ := matrix_max_pow3 B hBne hdvd3
  have hG_eq : G = (3 : ℤ) ^ m • A + 1 := by
    have : G - 1 = (3 : ℤ) ^ m • A := hBA
    exact eq_add_of_sub_eq this
  have hGpow : G ^ q = 1 := by
    have := congr_arg Subtype.val hpow
    simpa [G] using this
  have hcomm : Commute ((3 : ℤ) ^ m • A) (1 : Matrix (Fin n) (Fin n) ℤ) := Commute.one_right _
  rw [hG_eq, hcomm.add_pow] at hGpow
  have hsum_eq :
      ∑ r ∈ Finset.range (q + 1),
        (((3 : ℤ) ^ m • A) ^ r * (1 : Matrix (Fin n) (Fin n) ℤ) ^ (q - r)) *
          (Nat.choose q r : Matrix (Fin n) (Fin n) ℤ) =
        1 + ((q : ℤ) * (3 : ℤ) ^ m) • A +
        ∑ r ∈ Finset.Ico 2 (q + 1),
          (((Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * r)) • A ^ r) := by
    have hrange : Finset.range (q + 1) = insert 0 (insert 1 (Finset.Ico 2 (q + 1))) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hq2 := hq.two_le
      omega
    have hmul_nat : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ),
        M * (k : Matrix (Fin n) (Fin n) ℤ) = (k : ℤ) • M := by
      intro M k
      ext i j
      simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right, hmul_nat, smul_smul, smul_pow, ← pow_mul]
    rw [add_assoc]
  rw [hsum_eq] at hGpow
  have hzero : ((q : ℤ) * (3 : ℤ) ^ m) • A +
      ∑ r ∈ Finset.Ico 2 (q + 1), (((Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * r)) • A ^ r) = 0 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℤ) +
        (((q : ℤ) * (3 : ℤ) ^ m) • A +
          ∑ r ∈ Finset.Ico 2 (q + 1), (((Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * r)) • A ^ r)) =
        (1 : Matrix (Fin n) (Fin n) ℤ) + 0 := by
      rw [← add_assoc, add_zero]
      exact hGpow
    exact add_left_cancel h1
  by_cases hq3 : q = 3
  · subst hq3
    have hIco : Finset.Ico 2 (3 + 1) = {2, 3} := by decide
    rw [hIco, Finset.sum_pair (by decide)] at hzero
    have hchoose2 : (Nat.choose 3 2 : ℤ) = 3 := by decide
    have hchoose3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
    rw [hchoose2, hchoose3, one_mul] at hzero
    apply hnot3
    intro i j
    have hij := congr_fun (congr_fun hzero i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
    have h3m_ne : (3 : ℤ) ^ (m + 1) ≠ 0 := by positivity
    have hfactor : (3 : ℤ) ^ (m + 1) *
        (A i j + (3 : ℤ) ^ m * (A ^ 2) i j + (3 : ℤ) ^ (2 * m - 1) * (A ^ 3) i j) = 0 := by
      have hp1 : (3 : ℤ) ^ (m + 1) = (3 : ℤ) * (3 : ℤ) ^ m := by rw [pow_succ, mul_comm]
      have hp2 : (3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ m = (3 : ℤ) * (3 : ℤ) ^ (m * 2) := by
        rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, mul_comm, mul_comm m 2]
      have hp3 : (3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (2 * m - 1) = (3 : ℤ) ^ (m * 3) := by
        rw [← pow_add, show m + 1 + (2 * m - 1) = m * 3 by omega]
      calc (3 : ℤ) ^ (m + 1) *
            (A i j + (3 : ℤ) ^ m * (A ^ 2) i j + (3 : ℤ) ^ (2 * m - 1) * (A ^ 3) i j)
          = (3 : ℤ) ^ (m + 1) * A i j +
            ((3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ m) * (A ^ 2) i j +
            ((3 : ℤ) ^ (m + 1) * (3 : ℤ) ^ (2 * m - 1)) * (A ^ 3) i j := by ring
        _ = (3 : ℤ) * (3 : ℤ) ^ m * A i j +
            ((3 : ℤ) * (3 : ℤ) ^ (m * 2) * (A ^ 2) i j + (3 : ℤ) ^ (m * 3) * (A ^ 3) i j) := by
              rw [hp2, hp3, hp1]; ring
        _ = 0 := hij
    have hsum0 : A i j + (3 : ℤ) ^ m * (A ^ 2) i j + (3 : ℤ) ^ (2 * m - 1) * (A ^ 3) i j = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left h3m_ne
    have hA_eq : A i j = -((3 : ℤ) ^ m * (A ^ 2) i j + (3 : ℤ) ^ (2 * m - 1) * (A ^ 3) i j) := by
      linarith
    rw [hA_eq]
    refine dvd_neg.mpr (dvd_add ?_ ?_)
    · exact dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
  · apply hnot3
    intro i j
    have hij := congr_fun (congr_fun hzero i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply,
      smul_eq_mul] at hij
    have h3m_ne : (3 : ℤ) ^ m ≠ 0 := by positivity
    have hsum_div : (3 : ℤ) ^ m * ((q : ℤ) * A i j +
        ∑ r ∈ Finset.Ico 2 (q + 1),
          (Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * (r - 1)) * (A ^ r) i j) = 0 := by
      rw [mul_add, Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.Ico 2 (q + 1),
          (3 : ℤ) ^ m * ((Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * (r - 1)) * (A ^ r) i j) =
            (Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * r) * (A ^ r) i j := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        have hp : (3 : ℤ) ^ m * (3 : ℤ) ^ (m * (r - 1)) = (3 : ℤ) ^ (m * r) := by
          rw [← pow_add, show m + m * (r - 1) = m * r by
            have := hr.1
            calc m + m * (r - 1) = m * 1 + m * (r - 1) := by ring
              _ = m * (1 + (r - 1)) := by rw [← mul_add]
              _ = m * r := by congr 1; omega]
        calc (3 : ℤ) ^ m * ((Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * (r - 1)) * (A ^ r) i j)
            = (Nat.choose q r : ℤ) * ((3 : ℤ) ^ m * (3 : ℤ) ^ (m * (r - 1))) * (A ^ r) i j := by ring
          _ = (Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * r) * (A ^ r) i j := by rw [hp]
      rw [Finset.sum_congr rfl hterm]
      calc (3 : ℤ) ^ m * ((q : ℤ) * A i j) +
            ∑ x ∈ Finset.Ico 2 (q + 1), (Nat.choose q x : ℤ) * (3 : ℤ) ^ (m * x) * (A ^ x) i j
          = (q : ℤ) * (3 : ℤ) ^ m * A i j +
            ∑ x ∈ Finset.Ico 2 (q + 1), (Nat.choose q x : ℤ) * (3 : ℤ) ^ (m * x) * (A ^ x) i j := by ring
        _ = 0 := hij
    have hinner0 : (q : ℤ) * A i j +
        ∑ r ∈ Finset.Ico 2 (q + 1),
          (Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * (r - 1)) * (A ^ r) i j = 0 :=
      (mul_eq_zero.mp hsum_div).resolve_left h3m_ne
    have hqA_dvd : (3 : ℤ) ∣ (q : ℤ) * A i j := by
      have heq : (q : ℤ) * A i j = -(∑ r ∈ Finset.Ico 2 (q + 1),
          (Nat.choose q r : ℤ) * (3 : ℤ) ^ (m * (r - 1)) * (A ^ r) i j) := by linarith
      rw [heq]
      refine dvd_neg.mpr (Finset.dvd_sum fun r hr => ?_)
      rw [Finset.mem_Ico] at hr
      have hpos : m * (r - 1) ≠ 0 := by
        have h1 : 1 ≤ r - 1 := by omega
        exact Nat.ne_of_gt (Nat.mul_pos (by omega) h1)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (3 : ℤ) hpos) _) _
    have h3prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases h3prime.dvd_or_dvd hqA_dvd with h3q | h3A
    · have h3qNat : 3 ∣ q := Int.ofNat_dvd.mp h3q
      rcases hq.eq_one_or_self_of_dvd 3 h3qNat with h | h
      · omega
      · exact absurd h.symm hq3
    · exact h3A

private lemma part1 (n : ℕ) :
    (OMA.S_mo_366213.level3 n).Normal ∧ (OMA.S_mo_366213.level3 n).FiniteIndex ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin n) ℤ, g ∈ OMA.S_mo_366213.level3 n →
      ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1) := by
  refine ⟨MonoidHom.normal_ker _, ?_, ?_⟩
  · have : Finite (Matrix.SpecialLinearGroup (Fin n) (ZMod 3)) := inferInstance
    exact Subgroup.finiteIndex_ker _
  · intro g hg k hk hpow
    by_contra hne
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩
    have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr hfin
    have hord_ne1 : orderOf g ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    let h := g ^ (orderOf g / q)
    have hh_mem : h ∈ OMA.S_mo_366213.level3 n := Subgroup.pow_mem _ hg _
    have hh_pow : h ^ q = 1 := by
      dsimp only [h]
      rw [← pow_mul, Nat.div_mul_cancel hqdvd, pow_orderOf_eq_one]
    have hh1 : h = 1 := minkowski_prime_order h hh_mem q hq hh_pow
    have hlt : orderOf g / q < orderOf g := Nat.div_lt_self hord_pos hq.one_lt
    have hpos : 0 < orderOf g / q := Nat.div_pos (Nat.le_of_dvd hord_pos hqdvd) hq.pos
    have hdvd_ord : orderOf g ∣ orderOf g / q := orderOf_dvd_of_pow_eq_one hh1
    exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd_ord)

private lemma posDef_of_posSemidef_det_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hdet : S.det ≠ 0) : S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian ?_
  intro x hx
  have hnonneg : 0 ≤ star x ⬝ᵥ S.mulVec x := hS.dotProduct_mulVec_nonneg x
  have hne : star x ⬝ᵥ S.mulVec x ≠ 0 := by
    intro h0
    have hSx : S.mulVec x = 0 := (hS.dotProduct_mulVec_zero_iff x).mp h0
    have : Invertible S := Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hdet)
    have hx0 : x = 0 := by
      have := congr_arg (⅟S).mulVec hSx
      simpa [Matrix.mulVec_mulVec] using this
    exact hx hx0
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma posDef_unique_sqrt {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : S₁.PosDef) (h2 : S₂.PosDef) (hsq : S₁ * S₁ = S₂ * S₂) : S₁ = S₂ := by
  have h1nn : 0 ≤ S₁ := h1.posSemidef.nonneg
  have h2nn : 0 ≤ S₂ := h2.posSemidef.nonneg
  have hPnn : 0 ≤ S₁ * S₁ := by
    have hsym : S₁ᴴ = S₁ := h1.isHermitian
    have hps : (S₁ᴴ * S₁).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self S₁
    rw [hsym] at hps
    exact hps.nonneg
  have hS1 : CFC.sqrt (S₁ * S₁) = S₁ :=
    (CFC.sqrt_eq_iff (S₁ * S₁) S₁ hPnn h1nn).mpr rfl
  have hS2 : CFC.sqrt (S₁ * S₁) = S₂ :=
    (CFC.sqrt_eq_iff (S₁ * S₁) S₂ hPnn h2nn).mpr hsq.symm
  exact hS1.symm.trans hS2

private lemma part2 (n : ℕ) :
    (∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      (OMA.S_mo_366213.gram n g).PosDef ∧ (OMA.S_mo_366213.gram n g).det = 1) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → S.det = 1 →
      ∃ g : Matrix.SpecialLinearGroup (Fin n) ℝ, OMA.S_mo_366213.gram n g = S) ∧
    (∀ g h : Matrix.SpecialLinearGroup (Fin n) ℝ,
      OMA.S_mo_366213.gram n g = OMA.S_mo_366213.gram n h ↔
        ∃ k : Matrix (Fin n) (Fin n) ℝ, OMA.S_mo_366213.isSO n k ∧
          (h : Matrix (Fin n) (Fin n) ℝ) = k * (g : Matrix (Fin n) (Fin n) ℝ)) ∧
    (∀ k : Matrix (Fin n) (Fin n) ℝ, ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      OMA.S_mo_366213.isSO n k →
      k * (g : Matrix (Fin n) (Fin n) ℝ) = (g : Matrix (Fin n) (Fin n) ℝ) → k = 1) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      ∃! p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
        OMA.S_mo_366213.isSO n p.1 ∧ p.2.PosDef ∧ p.2.det = 1 ∧
          (g : Matrix (Fin n) (Fin n) ℝ) = p.1 * p.2) := by
  have hgram_det : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      (OMA.S_mo_366213.gram n g).det = 1 := by
    intro g
    unfold OMA.S_mo_366213.gram
    rw [Matrix.det_mul, Matrix.det_transpose, g.2, mul_one]
  have hgram_pd : ∀ g : Matrix.SpecialLinearGroup (Fin n) ℝ,
      (OMA.S_mo_366213.gram n g).PosDef := by
    intro g
    have hps : (OMA.S_mo_366213.gram n g).PosSemidef := by
      unfold OMA.S_mo_366213.gram
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self (g : Matrix (Fin n) (Fin n) ℝ)
    exact posDef_of_posSemidef_det_ne_zero hps (by rw [hgram_det g]; norm_num)
  refine ⟨fun g => ⟨hgram_pd g, hgram_det g⟩, ?_, ?_, ?_, ?_⟩
  · intro S hS hdet
    let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
    have hRps : R.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
    have hRsym : Rᵀ = R := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hRps.isHermitian.eq
    have hRsq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hRdet : R.det = 1 := by
      have h := hS.posSemidef.det_sqrt
      simpa [R, hdet] using h
    refine ⟨⟨R, hRdet⟩, ?_⟩
    change Rᵀ * R = S
    rw [hRsym, hRsq]
  · intro g h
    constructor
    · intro hgh
      let gM : Matrix (Fin n) (Fin n) ℝ := g
      let gInvM : Matrix (Fin n) (Fin n) ℝ := g⁻¹
      let hM : Matrix (Fin n) (Fin n) ℝ := h
      let k : Matrix (Fin n) (Fin n) ℝ := hM * gInvM
      have hgInvL : gInvM * gM = 1 := by
        simpa [gInvM, gM] using congr_arg (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (inv_mul_cancel g)
      have hgInvR : gM * gInvM = 1 := by
        simpa [gInvM, gM] using congr_arg (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (mul_inv_cancel g)
      have hkg : k * gM = hM := by
        dsimp only [k]; rw [Matrix.mul_assoc, hgInvL, Matrix.mul_one]
      have hkdet : k.det = 1 := by
        have hgInvDet : gInvM.det = 1 := by simpa [gInvM] using g⁻¹.2
        dsimp only [k]; rw [Matrix.det_mul, h.2, hgInvDet, mul_one]
      have hkorth : kᵀ * k = 1 := by
        dsimp only [k]
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc hMᵀ]
        have hh_eq : hMᵀ * hM = gMᵀ * gM := hgh.symm
        rw [hh_eq, ← Matrix.mul_assoc gInvMᵀ, ← Matrix.mul_assoc gInvMᵀ, ← Matrix.transpose_mul,
          hgInvR, Matrix.transpose_one, Matrix.one_mul, hgInvR]
      exact ⟨k, ⟨hkorth, hkdet⟩, hkg.symm⟩
    · rintro ⟨k, ⟨hkorth, _⟩, hkg⟩
      unfold OMA.S_mo_366213.gram
      rw [hkg, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᵀ, hkorth, Matrix.one_mul]
  · intro k g _ hkg
    let gM : Matrix (Fin n) (Fin n) ℝ := g
    let gInvM : Matrix (Fin n) (Fin n) ℝ := g⁻¹
    have hinv : gM * gInvM = 1 := by
      simpa [gM, gInvM] using congr_arg (fun x : Matrix.SpecialLinearGroup (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (mul_inv_cancel g)
    have h1 : k * gM * gInvM = gM * gInvM := congr_arg (fun M => M * gInvM) hkg
    rw [Matrix.mul_assoc, hinv, Matrix.mul_one] at h1
    exact h1
  · intro g
    have hpd := hgram_pd g
    let S₀ : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (OMA.S_mo_366213.gram n g)
    have hS₀ps : S₀.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hS₀sym : S₀ᵀ = S₀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS₀ps.isHermitian.eq
    have hS₀sq : S₀ * S₀ = OMA.S_mo_366213.gram n g :=
      CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg
    have hS₀det : S₀.det = 1 := by
      have h := hpd.posSemidef.det_sqrt
      simpa [S₀, hgram_det g] using h
    have hS₀pd : S₀.PosDef := posDef_of_posSemidef_det_ne_zero hS₀ps (by rw [hS₀det]; norm_num)
    let S₀inv : Matrix (Fin n) (Fin n) ℝ := S₀⁻¹
    let k₀ : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℝ) * S₀inv
    have hS₀unit : IsUnit S₀.det := by rw [hS₀det]; exact isUnit_one
    have hinvR : S₀ * S₀inv = 1 := Matrix.mul_nonsing_inv S₀ hS₀unit
    have hinvL : S₀inv * S₀ = 1 := Matrix.nonsing_inv_mul S₀ hS₀unit
    have hk₀S₀ : (g : Matrix (Fin n) (Fin n) ℝ) = k₀ * S₀ := by
      dsimp only [k₀]; rw [Matrix.mul_assoc, hinvL, Matrix.mul_one]
    have hk₀SO : OMA.S_mo_366213.isSO n k₀ := by
      refine ⟨?_, ?_⟩
      · dsimp only [k₀]
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g : Matrix (Fin n) (Fin n) ℝ)ᵀ]
        have hg_eq : (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ) = S₀ * S₀ :=
          hS₀sq.symm
        rw [hg_eq, Matrix.mul_assoc, hinvR, Matrix.mul_one, ← hS₀sym, ← Matrix.transpose_mul,
          hinvR, Matrix.transpose_one]
      · have hS₀invDet : S₀inv.det = 1 := by
          dsimp only [S₀inv]; rw [Matrix.det_nonsing_inv, hS₀det, Ring.inverse_one]
        dsimp only [k₀]; rw [Matrix.det_mul, g.2, hS₀invDet, mul_one]
    refine ⟨(k₀, S₀), ⟨hk₀SO, hS₀pd, hS₀det, hk₀S₀⟩, ?_⟩
    rintro ⟨k, S⟩ ⟨hkSO, hSpd, _, hgkS⟩
    have hSsym : Sᵀ = S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hSpd.isHermitian.eq
    have hSsq : S * S = S₀ * S₀ := by
      rw [hS₀sq]
      unfold OMA.S_mo_366213.gram
      rw [hgkS, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᵀ, hkSO.1,
        Matrix.one_mul, hSsym]
    have hSS₀ : S = S₀ := posDef_unique_sqrt hSpd hS₀pd hSsq
    subst hSS₀
    have hkk₀ : k = k₀ := by
      have h1 : k * S₀ = k₀ * S₀ := hgkS.symm.trans hk₀S₀
      have h2 := congr_arg (fun M => M * S₀inv) h1
      simpa [Matrix.mul_assoc, hinvR] using h2
    exact Prod.ext hkk₀ rfl

private lemma rotMat_apply_cases (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (i j : Fin n) :
    OMA.S_mo_366213.rotMat n hn t i j =
      if i.1 = 0 ∧ j.1 = 0 then Real.cos t
      else if i.1 = 0 ∧ j.1 = 1 then Real.sin t
      else if i.1 = 1 ∧ j.1 = 0 then -Real.sin t
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos t
      else if i = j then 1 else 0 := by
  unfold OMA.S_mo_366213.rotMat
  simp only [Fin.ext_iff]

private lemma rotMat_orth (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (OMA.S_mo_366213.rotMat n hn t)ᵀ * OMA.S_mo_366213.rotMat n hn t = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  have h10 : i1 ≠ i0 := h01.symm
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ l : Fin n, f l = f i0 + f i1 + ∑ l ∈ (Finset.univ.erase i0).erase i1, f l := by
    intro f
    have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
    have hi1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase i0) f hi1).symm
    rw [h1, h2, add_assoc]
  rw [hsplit]
  have hrest : ∀ l ∈ (Finset.univ.erase i0).erase i1,
      (OMA.S_mo_366213.rotMat n hn t)ᵀ i l * OMA.S_mo_366213.rotMat n hn t l j =
        if l = i ∧ l = j then 1 else 0 := by
    intro l hl
    have hl1 : l.1 ≠ 1 := fun h => (Finset.mem_erase.mp hl).1 (Fin.ext h)
    have hl0 : l.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Fin.ext h)
    rw [Matrix.transpose_apply, rotMat_apply_cases, rotMat_apply_cases]
    simp only [hl0, hl1, false_and, ↓reduceIte]
    by_cases hli : l = i <;> by_cases hlj : l = j <;> simp [hli, hlj]
  rw [Finset.sum_congr rfl hrest]
  by_cases hi0 : i.1 = 0
  · have h0sum : ∑ l ∈ (Finset.univ.erase i0).erase i1, (if l = i ∧ l = j then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl0 : l ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hli : l ≠ i := fun h => hl0 (h.trans (Fin.ext hi0))
      simp [hli]
    rw [h0sum, add_zero, Matrix.transpose_apply, Matrix.transpose_apply,
      rotMat_apply_cases, rotMat_apply_cases, rotMat_apply_cases, rotMat_apply_cases]
    by_cases hj0 : j.1 = 0
    · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
      simp only [i0, i1, hi0, hj0, hij, ↓reduceIte, and_self, one_ne_zero, zero_ne_one, and_false, false_and]
      linarith [Real.cos_sq_add_sin_sq t]
    · by_cases hj1 : j.1 = 1
      · have hij : i ≠ j := fun h => by rw [h] at hi0; omega
        simp only [i0, i1, hi0, hj0, hj1, hij, ↓reduceIte, and_self, one_ne_zero, zero_ne_one, and_false, false_and]
        ring
      · have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
        have h0j : i0 ≠ j := fun h => hj0 (by rw [← h])
        have h1j : i1 ≠ j := fun h => hj1 (by rw [← h])
        simp only [i0, i1, hi0, hj0, hj1, hij, h0j, h1j, ↓reduceIte, and_self, one_ne_zero, zero_ne_one,
          and_false, false_and, mul_zero, add_zero]
  · by_cases hi1 : i.1 = 1
    · have h0sum : ∑ l ∈ (Finset.univ.erase i0).erase i1, (if l = i ∧ l = j then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl1 : l ≠ i1 := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := fun h => hl1 (h.trans (Fin.ext hi1))
        simp [hli]
      rw [h0sum, add_zero, Matrix.transpose_apply, Matrix.transpose_apply,
        rotMat_apply_cases, rotMat_apply_cases, rotMat_apply_cases, rotMat_apply_cases]
      by_cases hj0 : j.1 = 0
      · have hij : i ≠ j := fun h => by rw [h] at hi1; omega
        simp only [i0, i1, hi0, hi1, hj0, hij, ↓reduceIte, and_self, one_ne_zero, zero_ne_one, and_false, false_and]
        ring
      · by_cases hj1 : j.1 = 1
        · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
          simp only [i0, i1, hi0, hi1, hj0, hj1, hij, ↓reduceIte, and_self, one_ne_zero, zero_ne_one,
            and_false, false_and]
          linarith [Real.cos_sq_add_sin_sq t]
        · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
          have h0j : i0 ≠ j := fun h => hj0 (by rw [← h])
          have h1j : i1 ≠ j := fun h => hj1 (by rw [← h])
          simp only [i0, i1, hi0, hi1, hj0, hj1, hij, h0j, h1j, ↓reduceIte, and_self, one_ne_zero, zero_ne_one,
            and_false, false_and, mul_zero, add_zero]
    · have h0i : i0 ≠ i := fun h => hi0 (by rw [← h])
      have h1i : i1 ≠ i := fun h => hi1 (by rw [← h])
      have h0t : (OMA.S_mo_366213.rotMat n hn t)ᵀ i i0 * OMA.S_mo_366213.rotMat n hn t i0 j = 0 := by
        rw [Matrix.transpose_apply, rotMat_apply_cases]
        simp only [i0, hi0, hi1, h0i, and_false, ↓reduceIte, zero_mul]
      have h1t : (OMA.S_mo_366213.rotMat n hn t)ᵀ i i1 * OMA.S_mo_366213.rotMat n hn t i1 j = 0 := by
        rw [Matrix.transpose_apply, rotMat_apply_cases]
        simp only [i1, hi0, hi1, h1i, and_false, ↓reduceIte, zero_mul]
      rw [h0t, h1t, zero_add, zero_add]
      have hi_mem : i ∈ (Finset.univ.erase i0).erase i1 :=
        Finset.mem_erase.mpr ⟨h1i.symm, Finset.mem_erase.mpr ⟨h0i.symm, Finset.mem_univ i⟩⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [hli]
      · intro hnot
        exact absurd hi_mem hnot

private lemma rotMat_zero (n : ℕ) (hn : 2 ≤ n) : OMA.S_mo_366213.rotMat n hn 0 = 1 := by
  ext i j
  rw [rotMat_apply_cases, Matrix.one_apply, Real.cos_zero, Real.sin_zero, neg_zero]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · simp [hi0, hj0, Fin.ext (hi0.trans hj0.symm)]
  · by_cases hj1 : j.1 = 1
    · have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
      simp [hi0, hj0, hj1, hij]
    · have hij : i ≠ j := fun h => hj0 (h ▸ hi0)
      simp [hi0, hj0, hj1, hij]
  · by_cases hi1 : i.1 = 1
    · have hij : i ≠ j := fun h => hi0 (h.symm ▸ hj0)
      simp [hi0, hi1, hj0, hij]
    · have hij : i ≠ j := fun h => hi0 (h.symm ▸ hj0)
      simp [hi0, hi1, hj0, hij]
  · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
    · simp [hi0, hi1, hj0, hj1, Fin.ext (hi1.trans hj1.symm)]
    · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
      simp [hi0, hi1, hj0, hj1, hij]
    · have hij : i ≠ j := fun h => hi1 (h.symm ▸ hj1)
      simp [hi0, hi1, hj0, hj1, hij]
    · simp [hi0, hi1, hj0, hj1]

private lemma rotMat_det (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (OMA.S_mo_366213.rotMat n hn t).det = 1 := by
  let f : ℝ → ℝ := fun s => (OMA.S_mo_366213.rotMat n hn s).det
  have hcont : Continuous f := by
    refine Continuous.matrix_det ?_
    refine continuous_matrix fun i j => ?_
    have heq : (fun s => OMA.S_mo_366213.rotMat n hn s i j) =
        fun s => if i.1 = 0 ∧ j.1 = 0 then Real.cos s
          else if i.1 = 0 ∧ j.1 = 1 then Real.sin s
          else if i.1 = 1 ∧ j.1 = 0 then -Real.sin s
          else if i.1 = 1 ∧ j.1 = 1 then Real.cos s
          else if i = j then 1 else 0 := funext fun s => rotMat_apply_cases n hn s i j
    rw [heq]
    split_ifs <;> continuity
  have hsq : ∀ s : ℝ, f s ^ 2 = 1 := by
    intro s
    calc f s ^ 2 = (OMA.S_mo_366213.rotMat n hn s)ᵀ.det * (OMA.S_mo_366213.rotMat n hn s).det := by
          dsimp only [f]; rw [sq, Matrix.det_transpose]
      _ = ((OMA.S_mo_366213.rotMat n hn s)ᵀ * OMA.S_mo_366213.rotMat n hn s).det :=
          (Matrix.det_mul _ _).symm
      _ = 1 := by rw [rotMat_orth n hn s, Matrix.det_one]
  have hpm : ∀ s : ℝ, f s = 1 ∨ f s = -1 := fun s => sq_eq_one_iff.mp (hsq s)
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [rotMat_zero n hn, Matrix.det_one]
  by_contra hne
  have hft : f t = -1 := (hpm t).resolve_left hne
  have hmid : ∃ c : ℝ, f c = 0 := by
    rcases le_total 0 t with hle | hle
    · have := intermediate_value_Icc' hle hcont.continuousOn
      have h0in : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := by rw [hft, hf0]; norm_num
      rcases this h0in with ⟨c, _, hc⟩
      exact ⟨c, hc⟩
    · have := intermediate_value_Icc hle hcont.continuousOn
      have h0in : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := by rw [hft, hf0]; norm_num
      rcases this h0in with ⟨c, _, hc⟩
      exact ⟨c, hc⟩
  rcases hmid with ⟨c, hc⟩
  have := hsq c
  rw [hc] at this
  norm_num at this

private lemma genMat_apply_cases (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    OMA.S_mo_366213.genMat n hn i j =
      if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 = 1 ∧ j.1 = 0 then -1
      else 0 := by
  unfold OMA.S_mo_366213.genMat
  simp only [Matrix.sub_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
  by_cases h1 : i.1 = 0 ∧ j.1 = 1
  · have h1' : 0 = i.1 ∧ 1 = j.1 := ⟨h1.1.symm, h1.2.symm⟩
    have h2 : ¬ (1 = i.1 ∧ 0 = j.1) := by omega
    simp only [if_pos h1, if_pos h1', if_neg h2, sub_zero]
  · by_cases h2 : i.1 = 1 ∧ j.1 = 0
    · have h1' : ¬ (0 = i.1 ∧ 1 = j.1) := by omega
      have h2' : 1 = i.1 ∧ 0 = j.1 := ⟨h2.1.symm, h2.2.symm⟩
      simp only [if_neg h1, if_neg h1', if_pos h2, if_pos h2', zero_sub]
    · have h1' : ¬ (0 = i.1 ∧ 1 = j.1) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬ (1 = i.1 ∧ 0 = j.1) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      simp only [if_neg h1, if_neg h1', if_neg h2, if_neg h2', sub_self]

private lemma part3 (n : ℕ) (hn : 2 ≤ n) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : OMA.S_mo_366213.isSO n k) :
    k * OMA.S_mo_366213.genMat n hn ≠ 0 ∧
    kᵀ * (k * OMA.S_mo_366213.genMat n hn) + (k * OMA.S_mo_366213.genMat n hn)ᵀ * k = 0 ∧
    (∀ t : ℝ, OMA.S_mo_366213.isSO n (k * OMA.S_mo_366213.rotMat n hn t)) ∧
    k * OMA.S_mo_366213.rotMat n hn 0 = k ∧
    (∀ i j : Fin n, HasDerivAt (fun t => (k * OMA.S_mo_366213.rotMat n hn t) i j)
      ((k * OMA.S_mo_366213.genMat n hn) i j) 0) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hG0 : OMA.S_mo_366213.genMat n hn = 0 := by
      have := congr_arg (fun M => kᵀ * M) h0
      simpa [← Matrix.mul_assoc, hk.1] using this
    have hval := congr_fun (congr_fun hG0 i0) i1
    rw [genMat_apply_cases] at hval
    simp [i0, i1] at hval
  · have hskew : (OMA.S_mo_366213.genMat n hn)ᵀ = -OMA.S_mo_366213.genMat n hn := by
      ext i j
      rw [Matrix.transpose_apply, Matrix.neg_apply, genMat_apply_cases, genMat_apply_cases]
      by_cases h1 : i.1 = 0 ∧ j.1 = 1
      · have h2 : ¬ (j.1 = 0 ∧ i.1 = 1) := by omega
        have h3 : j.1 = 1 ∧ i.1 = 0 := ⟨h1.2, h1.1⟩
        simp [h1, h2, h3]
      · by_cases h2 : i.1 = 1 ∧ j.1 = 0
        · have h3 : j.1 = 0 ∧ i.1 = 1 := ⟨h2.2, h2.1⟩
          simp [h1, h2, h3]
        · have h3 : ¬ (j.1 = 0 ∧ i.1 = 1) := fun h => h2 ⟨h.2, h.1⟩
          have h4 : ¬ (j.1 = 1 ∧ i.1 = 0) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, h3, h4]
    rw [← Matrix.mul_assoc, hk.1, Matrix.one_mul, Matrix.transpose_mul, Matrix.mul_assoc, hk.1,
      Matrix.mul_one, hskew, add_neg_cancel]
  · intro t
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᵀ, hk.1, Matrix.one_mul,
        rotMat_orth n hn t]
    · rw [Matrix.det_mul, hk.2, rotMat_det n hn t, mul_one]
  · rw [rotMat_zero n hn, Matrix.mul_one]
  · intro i j
    have hentry : ∀ l : Fin n,
        HasDerivAt (fun t => OMA.S_mo_366213.rotMat n hn t l j)
          (OMA.S_mo_366213.genMat n hn l j) 0 := by
      intro l
      have heq : (fun t => OMA.S_mo_366213.rotMat n hn t l j) =
          fun t => if l.1 = 0 ∧ j.1 = 0 then Real.cos t
            else if l.1 = 0 ∧ j.1 = 1 then Real.sin t
            else if l.1 = 1 ∧ j.1 = 0 then -Real.sin t
            else if l.1 = 1 ∧ j.1 = 1 then Real.cos t
            else if l = j then 1 else 0 := funext fun t => rotMat_apply_cases n hn t l j
      rw [heq, genMat_apply_cases]
      by_cases h00 : l.1 = 0 ∧ j.1 = 0
      · have h01 : ¬ (l.1 = 0 ∧ j.1 = 1) := by omega
        have h10 : ¬ (l.1 = 1 ∧ j.1 = 0) := by omega
        simp only [if_pos h00, if_neg h01, if_neg h10]
        simpa using Real.hasDerivAt_cos 0
      · by_cases h01 : l.1 = 0 ∧ j.1 = 1
        · simp only [if_neg h00, if_pos h01]
          simpa using Real.hasDerivAt_sin 0
        · by_cases h10 : l.1 = 1 ∧ j.1 = 0
          · simp only [if_neg h00, if_neg h01, if_pos h10]
            simpa using (Real.hasDerivAt_sin 0).fun_neg
          · by_cases h11 : l.1 = 1 ∧ j.1 = 1
            · simp only [if_neg h00, if_neg h01, if_neg h10, if_pos h11]
              simpa using Real.hasDerivAt_cos 0
            · by_cases hlj : l = j
              · simp only [if_neg h00, if_neg h01, if_neg h10, if_neg h11, if_pos hlj]
                exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
              · simp only [if_neg h00, if_neg h01, if_neg h10, if_neg h11, if_neg hlj]
                exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hsum : HasDerivAt (fun t => ∑ l : Fin n, k i l * OMA.S_mo_366213.rotMat n hn t l j)
        (∑ l : Fin n, k i l * OMA.S_mo_366213.genMat n hn l j) 0 :=
      HasDerivAt.fun_sum fun l _ => (hentry l).const_mul (k i l)
    simpa [Matrix.mul_apply] using hsum

end OMA.P_mo_366213

theorem OMA.solution : type_of% @OMA.S_mo_366213.main :=
  ⟨OMA.P_mo_366213.part1,
   OMA.P_mo_366213.part2,
   OMA.P_mo_366213.part3⟩
