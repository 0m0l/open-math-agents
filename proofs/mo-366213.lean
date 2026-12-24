import OMAStatements.S_mo_366213
import Mathlib

namespace OMA.P_mo_366213

open OMA.S_mo_366213 Matrix

open scoped MatrixOrder

private lemma mem_level3_iff {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    g ∈ level3 n ↔ ∀ i j : Fin n, (3 : ℤ) ∣ (g : Matrix (Fin n) (Fin n) ℤ) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) g = 1 ↔ _
  constructor
  · intro h i j
    have hij := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) (ZMod 3) => (x : Matrix (Fin n) (Fin n) (ZMod 3)) i j) h
    have h0 : (((g : Matrix (Fin n) (Fin n) ℤ) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod 3) = 0 := by
      have hmap : (((g : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod 3) = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) i j := by
        rw [Matrix.SpecialLinearGroup.map_apply_coe] at hij
        simpa [Matrix.SpecialLinearGroup.coe_one, RingHom.mapMatrix_apply, Matrix.map_apply,
          Int.coe_castRingHom] using hij
      rw [Int.cast_sub, hmap]
      by_cases he : i = j
      · subst he; simp
      · simp [he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
  · intro hd
    apply Subtype.ext
    ext i j
    have h0 : (((g : Matrix (Fin n) (Fin n) ℤ) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hd i j)
    rw [Int.cast_sub] at h0
    have hsub := sub_eq_zero.mp h0
    change (((g : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod 3) = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) i j
    rw [hsub]
    by_cases he : i = j
    · subst he; simp
    · simp [he]

private lemma dvd_mat_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (hM : ∀ i j, d ∣ M i j) : ∀ k : ℕ, 1 ≤ k → ∀ i j, d ^ k ∣ (M ^ k) i j := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro i j; simpa using hM i j
    | succ m' =>
      intro i j
      rw [show M ^ (m' + 1 + 1) = M ^ (m' + 1) * M from pow_succ M _, Matrix.mul_apply, pow_succ]
      exact Finset.dvd_sum fun l _ => mul_dvd_mul (ih (Nat.succ_pos m') i l) (hM l j)

private lemma prime_dvd_choose {p j : ℕ} (hp : p.Prime) (h1 : 1 ≤ j) (h2 : j < p) :
    p ∣ p.choose j := by
  exact hp.dvd_choose_self (by omega) h2

private lemma no_prime_order_in_level3 {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ)
    (hg : g ∈ level3 n) {p : ℕ} (hp : p.Prime) (hpow : g ^ p = 1) : g = 1 := by
  classical
  by_contra hne
  set M : Matrix (Fin n) (Fin n) ℤ := (g : Matrix (Fin n) (Fin n) ℤ) - 1
  have hMne : M ≠ 0 := by
    intro h0; apply hne; apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hdvd1 : ∀ i j, (3 : ℤ) ^ 1 ∣ M i j := by
    intro i j; simpa [M] using (mem_level3_iff g).mp hg i j
  have hex_ne : ∃ i j : Fin n, M i j ≠ 0 := by
    by_contra hall; push Not at hall; apply hMne; ext i j; exact hall i j
  obtain ⟨i0, j0, hij0⟩ := hex_ne
  have hbdd : ∀ r : ℕ, (∀ i j, (3 : ℤ) ^ r ∣ M i j) → r ≤ (M i0 j0).natAbs := by
    intro r hr
    have h1 : (3 : ℕ) ^ r ∣ (M i0 j0).natAbs := by
      have := hr i0 j0
      exact Int.natCast_dvd.mp (by simpa using this)
    have hle : 3 ^ r ≤ (M i0 j0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hij0) h1
    have hlt : r < 3 ^ r := Nat.lt_pow_self (by decide)
    omega
  let S : Finset ℕ := (Finset.range ((M i0 j0).natAbs + 1)).filter
    (fun r : ℕ => ∀ i j, (3 : ℤ) ^ r ∣ M i j)
  have h1S : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hdvd1⟩
    have := hbdd 1 hdvd1; omega
  set r : ℕ := S.max' ⟨1, h1S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have hr_ge1 : 1 ≤ r := Finset.le_max' S 1 h1S
  have hr_dvd : ∀ i j, (3 : ℤ) ^ r ∣ M i j := (Finset.mem_filter.mp hrS).2
  have hr_max : ¬ (∀ i j, (3 : ℤ) ^ (r + 1) ∣ M i j) := by
    intro hall
    have hm : r + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbdd (r + 1) hall; omega), hall⟩
    have := Finset.le_max' S (r + 1) hm
    omega
  push Not at hr_max
  obtain ⟨ia, ja, hndvd⟩ := hr_max
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => M i j / (3 : ℤ) ^ r
  have hMA : M = (3 : ℤ) ^ r • A := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, A]
    exact (Int.mul_ediv_cancel' (hr_dvd i j)).symm
  have hA_ndvd : ¬ (3 : ℤ) ∣ A ia ja := by
    intro hd
    apply hndvd
    rw [hMA]; simp only [Matrix.smul_apply, smul_eq_mul, pow_succ]
    exact mul_dvd_mul_left ((3 : ℤ) ^ r) hd
  have hgM : (g : Matrix (Fin n) (Fin n) ℤ) = (1 : Matrix (Fin n) (Fin n) ℤ) + (3 : ℤ) ^ r • A := by
    rw [← hMA]; simp [M]
  have hbin : ((1 : Matrix (Fin n) (Fin n) ℤ) + (3 : ℤ) ^ r • A) ^ p =
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℤ) * ((3 : ℤ) ^ r) ^ j) • A ^ j := by
    have hcomm : Commute ((3 : ℤ) ^ r • A) (1 : Matrix (Fin n) (Fin n) ℤ) := Commute.one_right _
    rw [add_comm, hcomm.add_pow p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, smul_pow, show ((p.choose j : ℕ) : Matrix (Fin n) (Fin n) ℤ) = (p.choose j : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) by simp, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
  have hpowM : ((1 : Matrix (Fin n) (Fin n) ℤ) + (3 : ℤ) ^ r • A) ^ p = 1 := by
    rw [← hgM]
    simpa [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using
      congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) ℤ => (x : Matrix (Fin n) (Fin n) ℤ)) hpow
  rw [hbin] at hpowM
  have hsum_zero : ∑ j ∈ Finset.Icc 1 p, ((p.choose j : ℤ) * (3 : ℤ) ^ (r * j)) • A ^ j = 0 := by
    have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hpowM
    have h0 : ((p.choose 0 : ℤ) * ((3 : ℤ) ^ r) ^ 0) • A ^ 0 = 1 := by simp
    rw [h0] at hpowM
    have hrest := add_eq_left.mp hpowM
    convert hrest using 2 with j _
    rw [← pow_mul]
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hsplit1 : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp)] at hsum_zero
  have h1term : ((p.choose 1 : ℤ) * (3 : ℤ) ^ (r * 1)) • A ^ 1 = (p : ℤ) • ((3 : ℤ) ^ r • A) := by
    rw [Nat.choose_one_right, mul_one, pow_one, smul_smul]
  rw [h1term] at hsum_zero
  have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℤ => X ia ja) hsum_zero
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hentry
  have h3p : Prime (3 : ℤ) := Int.prime_three
  by_cases hp3 : p = 3
  · subst hp3
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at hentry
    have hcast : (3 : ℤ) ^ (r + 1) * (A ia ja + (3 : ℤ) ^ r * (A ^ 2) ia ja + (3 : ℤ) ^ (2 * r - 1) * (A ^ 3) ia ja) = 0 := by
      have h2r : (3 : ℤ) ^ r * (3 : ℤ) ^ r = (3 : ℤ) ^ (r * 2) := by
        rw [← pow_add]; congr 1; omega
      have h3r : 3 * (3 : ℤ) ^ r * (3 : ℤ) ^ (2 * r - 1) = (3 : ℤ) ^ (r * 3) := by
        rw [show (3 : ℤ) * (3 : ℤ) ^ r = (3 : ℤ) ^ (r + 1) by rw [pow_succ, mul_comm], ← pow_add]
        congr 1; omega
      have h1r : (3 : ℤ) ^ (r + 1) = 3 * (3 : ℤ) ^ r := by rw [pow_succ, mul_comm]
      have hch2 : (Nat.choose 3 2 : ℤ) = 3 := by decide
      have hch3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
      rw [hch2, hch3, one_mul] at hentry
      rw [h1r]
      calc 3 * (3 : ℤ) ^ r * (A ia ja + (3 : ℤ) ^ r * (A ^ 2) ia ja + (3 : ℤ) ^ (2 * r - 1) * (A ^ 3) ia ja)
          = 3 * ((3 : ℤ) ^ r * A ia ja) + (3 * ((3 : ℤ) ^ r * (3 : ℤ) ^ r) * (A ^ 2) ia ja +
            (3 * (3 : ℤ) ^ r * (3 : ℤ) ^ (2 * r - 1)) * (A ^ 3) ia ja) := by ring
        _ = 3 * ((3 : ℤ) ^ r * A ia ja) + (3 * (3 : ℤ) ^ (r * 2) * (A ^ 2) ia ja +
            (3 : ℤ) ^ (r * 3) * (A ^ 3) ia ja) := by rw [h2r, h3r]
        _ = 0 := hentry
    have hnz : (3 : ℤ) ^ (r + 1) ≠ 0 := by positivity
    have hzero := (mul_eq_zero.mp hcast).resolve_left hnz
    have hdvd_A : (3 : ℤ) ∣ A ia ja := by
      have h1' : (3 : ℤ) ∣ (3 : ℤ) ^ r * (A ^ 2) ia ja :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h2' : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * r - 1) * (A ^ 3) ia ja :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have hsum : (3 : ℤ) ∣ (3 : ℤ) ^ r * (A ^ 2) ia ja + (3 : ℤ) ^ (2 * r - 1) * (A ^ 3) ia ja :=
        dvd_add h1' h2'
      have heq : A ia ja = -((3 : ℤ) ^ r * (A ^ 2) ia ja + (3 : ℤ) ^ (2 * r - 1) * (A ^ 3) ia ja) := by
        linarith
      rw [heq]; exact dvd_neg.mpr hsum
    exact hA_ndvd hdvd_A
  · have hdiv_tail : (3 : ℤ) ^ (r + 1) ∣ ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℤ) * (3 : ℤ) ^ (r * j)) * (A ^ j) ia ja := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hrj : r + 1 ≤ r * j := by nlinarith
      have hpow_d : (3 : ℤ) ^ (r + 1) ∣ (3 : ℤ) ^ (r * j) := pow_dvd_pow 3 hrj
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow_d _) _
    have hdiv_head : (3 : ℤ) ^ (r + 1) ∣ (p : ℤ) * ((3 : ℤ) ^ r * A ia ja) := by
      have heq : (p : ℤ) * ((3 : ℤ) ^ r * A ia ja) =
          -(∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℤ) * (3 : ℤ) ^ (r * j)) * (A ^ j) ia ja) := by
        linarith
      rw [heq]; exact dvd_neg.mpr hdiv_tail
    have hdiv_pA : (3 : ℤ) ∣ (p : ℤ) * A ia ja := by
      have hmul : (3 : ℤ) ^ r * 3 ∣ (3 : ℤ) ^ r * ((p : ℤ) * A ia ja) := by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hdiv_head
      exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ r ≠ 0)).mp hmul
    have hndvd_p : ¬ (3 : ℤ) ∣ (p : ℤ) := by
      intro hd
      have hnat : 3 ∣ p := Int.natCast_dvd_natCast.mp hd
      rcases hp.eq_one_or_self_of_dvd 3 hnat with h1 | h3
      · omega
      · exact hp3 h3.symm
    exact hA_ndvd ((h3p.dvd_or_dvd hdiv_pA).resolve_left hndvd_p)

private lemma level3_torsion_free {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ)
    (hg : g ∈ level3 n) {k : ℕ} (hk : 0 < k) (hpow : g ^ k = 1) : g = 1 := by
  by_contra hne
  have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩)
  have hord_ne1 : orderOf g ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
  have hord_ge2 : 2 ≤ orderOf g := by omega
  let p : ℕ := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
  let h := g ^ (orderOf g / p)
  have hh_mem : h ∈ level3 n := (level3 n).pow_mem hg _
  have hh_pow : h ^ p = 1 := by
    dsimp only [h]; rw [← pow_mul, Nat.div_mul_cancel hpdvd, pow_orderOf_eq_one]
  have hh_eq1 : h = 1 := no_prime_order_in_level3 h hh_mem hp hh_pow
  have hle : orderOf g ≤ orderOf g / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hord_pos hpdvd) hp.pos) (orderOf_dvd_of_pow_eq_one hh_eq1)
  have hlt : orderOf g / p < orderOf g := Nat.div_lt_self hord_pos hp.one_lt
  omega

private lemma gram_posDef {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℝ) :
    (OMA.S_mo_366213.gram n g).PosDef ∧ (OMA.S_mo_366213.gram n g).det = 1 := by
  refine ⟨?_, ?_⟩
  · have hdet : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by rw [g.2]; exact one_ne_zero
    have hinj : Function.Injective (g : Matrix (Fin n) (Fin n) ℝ).mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero hdet
    have hpos : (OMA.S_mo_366213.gram n g).PosDef := by
      have hherm : (OMA.S_mo_366213.gram n g).IsHermitian := by
        rw [Matrix.IsHermitian]; simp [OMA.S_mo_366213.gram, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
      have hgx : (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ≠ 0 := fun h0 =>
        hx (hinj (by simpa using h0))
      have heq : star x ⬝ᵥ (OMA.S_mo_366213.gram n g) *ᵥ x =
          ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ⬝ᵥ ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
        simp [OMA.S_mo_366213.gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heq]
      exact Matrix.dotProduct_self_star_pos_iff.mpr hgx
    exact hpos
  · simp [OMA.S_mo_366213.gram, Matrix.det_mul, Matrix.det_transpose, g.2]

private lemma isSO_inv {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} (hk : isSO n k) :
    kᵀ * k = 1 ∧ k * kᵀ = 1 ∧ k.det = 1 := by
  have hk1 : kᵀ * k = 1 := hk.1
  have hkt : k * kᵀ = 1 := mul_eq_one_comm.mp hk1
  exact ⟨hk1, hkt, hk.2⟩

private lemma posDef_sqrt_unique {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (heq : A * A = B * B) : A = B := by
  have hBB : (B * B).PosSemidef := by
    have hBh : Bᴴ = B := hB.isHermitian.eq
    rw [show B * B = Bᴴ * B by rw [hBh]]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have h1 : CFC.sqrt (B * B) = A := by
    rw [CFC.sqrt_eq_iff (B * B) A hBB.nonneg hA.posSemidef.nonneg]
    exact heq
  have h2 : CFC.sqrt (B * B) = B := by
    rw [CFC.sqrt_eq_iff (B * B) B hBB.nonneg hB.posSemidef.nonneg]
  exact h1.symm.trans h2

private lemma rotMat_orth {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (OMA.S_mo_366213.rotMat n hn t)ᵀ * OMA.S_mo_366213.rotMat n hn t = 1 := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h00 : OMA.S_mo_366213.rotMat n hn t i0 i0 = Real.cos t := by simp [OMA.S_mo_366213.rotMat, i0, i1]
  have h01 : OMA.S_mo_366213.rotMat n hn t i0 i1 = Real.sin t := by simp [OMA.S_mo_366213.rotMat, i0, i1, hi01, hi01.symm]
  have h10 : OMA.S_mo_366213.rotMat n hn t i1 i0 = -Real.sin t := by simp [OMA.S_mo_366213.rotMat, i0, i1, hi01, hi01.symm]
  have h11 : OMA.S_mo_366213.rotMat n hn t i1 i1 = Real.cos t := by simp [OMA.S_mo_366213.rotMat, i0, i1, hi01, hi01.symm]
  have hmid : ∀ l j : Fin n, l ≠ i0 → l ≠ i1 →
      OMA.S_mo_366213.rotMat n hn t l j = if l = j then 1 else 0 := by
    intro l j hl0 hl1
    change (if l = i0 ∧ j = i0 then Real.cos t else if l = i0 ∧ j = i1 then Real.sin t else
      if l = i1 ∧ j = i0 then -Real.sin t else if l = i1 ∧ j = i1 then Real.cos t else if l = j then 1 else 0) = _
    simp [hl0, hl1]
  have h0j : ∀ j : Fin n, j ≠ i0 → j ≠ i1 → OMA.S_mo_366213.rotMat n hn t i0 j = 0 := by
    intro j hj0 hj1
    change (if i0 = i0 ∧ j = i0 then Real.cos t else if i0 = i0 ∧ j = i1 then Real.sin t else
      if i0 = i1 ∧ j = i0 then -Real.sin t else if i0 = i1 ∧ j = i1 then Real.cos t else if i0 = j then 1 else 0) = 0
    simp [hj0, hj1, hj0.symm]
  have h1j : ∀ j : Fin n, j ≠ i0 → j ≠ i1 → OMA.S_mo_366213.rotMat n hn t i1 j = 0 := by
    intro j hj0 hj1
    change (if i1 = i0 ∧ j = i0 then Real.cos t else if i1 = i0 ∧ j = i1 then Real.sin t else
      if i1 = i1 ∧ j = i0 then -Real.sin t else if i1 = i1 ∧ j = i1 then Real.cos t else if i1 = j then 1 else 0) = 0
    simp [hj0, hj1, hj1.symm]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_pair : ∀ a b : Fin n, (∀ l : Fin n, l ≠ i0 → l ≠ i1 →
      OMA.S_mo_366213.rotMat n hn t l a * OMA.S_mo_366213.rotMat n hn t l b = 0) →
      ∑ l : Fin n, (OMA.S_mo_366213.rotMat n hn t)ᵀ a l * OMA.S_mo_366213.rotMat n hn t l b =
      OMA.S_mo_366213.rotMat n hn t i0 a * OMA.S_mo_366213.rotMat n hn t i0 b +
      OMA.S_mo_366213.rotMat n hn t i1 a * OMA.S_mo_366213.rotMat n hn t i1 b := by
    intro a b hz
    have hsplit : (Finset.univ : Finset (Fin n)) = insert i0 (insert i1 ((Finset.univ.erase i0).erase i1)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff, iff_true]; tauto
    rw [hsplit, Finset.sum_insert (by simp [hi01]), Finset.sum_insert (by simp)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
        (OMA.S_mo_366213.rotMat n hn t)ᵀ a x * OMA.S_mo_366213.rotMat n hn t x b = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl1 : l ≠ i1 := (Finset.mem_erase.mp hl).1
      have hl0 : l ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simpa [Matrix.transpose_apply] using hz l hl0 hl1
    rw [hrest, add_zero]; simp [Matrix.transpose_apply]
  by_cases hi0 : i = i0
  · subst hi0
    by_cases hj0 : j = i0
    · subst hj0
      rw [if_pos rfl, hsum_pair i0 i0 (fun l hl0 hl1 => by rw [hmid l i0 hl0 hl1, if_neg hl0, zero_mul]),
        h00, h10]; nlinarith [Real.cos_sq_add_sin_sq t]
    · by_cases hj1 : j = i1
      · subst hj1
        rw [if_neg hi01, hsum_pair i0 i1 (fun l hl0 hl1 => by rw [hmid l i0 hl0 hl1, if_neg hl0, zero_mul]),
          h00, h01, h10, h11]; ring
      · rw [if_neg (Ne.symm hj0), hsum_pair i0 j (fun l hl0 hl1 => by rw [hmid l i0 hl0 hl1, if_neg hl0, zero_mul]),
          h0j j hj0 hj1, h1j j hj0 hj1]; ring
  · by_cases hi1 : i = i1
    · subst hi1
      by_cases hj0 : j = i0
      · subst hj0
        rw [if_neg hi01.symm, hsum_pair i1 i0 (fun l hl0 hl1 => by rw [hmid l i1 hl0 hl1, if_neg hl1, zero_mul]),
          h00, h01, h10, h11]; ring
      · by_cases hj1 : j = i1
        · subst hj1
          rw [if_pos rfl, hsum_pair i1 i1 (fun l hl0 hl1 => by rw [hmid l i1 hl0 hl1, if_neg hl1, zero_mul]),
            h01, h11]; nlinarith [Real.cos_sq_add_sin_sq t]
        · rw [if_neg (Ne.symm hj1), hsum_pair i1 j (fun l hl0 hl1 => by rw [hmid l i1 hl0 hl1, if_neg hl1, zero_mul]),
            h0j j hj0 hj1, h1j j hj0 hj1]; ring
    · rw [Finset.sum_eq_single i]
      · simp [Matrix.transpose_apply, hmid i i hi0 hi1, hmid i j hi0 hi1]
      · intro l _ hl
        rw [Matrix.transpose_apply]
        by_cases hl0 : l = i0
        · subst hl0; rw [h0j i hi0 hi1, zero_mul]
        · by_cases hl1 : l = i1
          · subst hl1; rw [h1j i hi0 hi1, zero_mul]
          · rw [hmid l i hl0 hl1, if_neg hl, zero_mul]
      · simp

end OMA.P_mo_366213

open Matrix in
open scoped MatrixOrder in
/-- Solution to `OMA.S_mo_366213.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_366213.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨MonoidHom.normal_ker _, ?_, fun g hg k hk hpow =>
      OMA.P_mo_366213.level3_torsion_free g hg hk hpow⟩
    exact Subgroup.finiteIndex_ker _
  · intro n
    refine ⟨OMA.P_mo_366213.gram_posDef, ?_, ?_, ?_, ?_⟩
    · intro S hS hdet
      let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
      have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
      have hR_sym : Rᵀ = R := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
      have hR_sq : R * R = S := by
        simpa [sq] using CFC.sq_sqrt S (hS.posSemidef.nonneg)
      have hR_det : R.det = 1 := by
        rw [Matrix.PosSemidef.det_sqrt hS.posSemidef, hdet]; simp
      refine ⟨⟨R, hR_det⟩, ?_⟩
      simp [OMA.S_mo_366213.gram, hR_sym, hR_sq]
    · intro g h
      constructor
      · intro hgr
        set G := (g : Matrix (Fin n) (Fin n) ℝ)
        set H := (h : Matrix (Fin n) (Fin n) ℝ)
        have hGu : IsUnit G.det := by rw [g.2]; exact isUnit_one
        set k := H * G⁻¹
        refine ⟨k, ⟨?_, ?_⟩, ?_⟩
        · dsimp only [k]
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ H G⁻¹,
            show Hᵀ * H = Gᵀ * G from hgr.symm,
            Matrix.mul_assoc Gᵀ G G⁻¹, Matrix.mul_nonsing_inv G hGu, Matrix.mul_one,
            Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul Gᵀ (by simpa [Matrix.det_transpose] using hGu)]
        · simp [k, G, H, Matrix.det_mul, Matrix.det_nonsing_inv, g.2, h.2]
        · simp [k, G, H, Matrix.mul_assoc, Matrix.nonsing_inv_mul G hGu]
      · rintro ⟨k, hk, hkg⟩
        simp [OMA.S_mo_366213.gram, hkg, Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc kᵀ k, hk.1]
    · intro k g hk heq
      set G := (g : Matrix (Fin n) (Fin n) ℝ)
      have hGu : IsUnit G.det := by rw [g.2]; exact isUnit_one
      have := congrArg (· * G⁻¹) heq
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGu] using this
    · intro g
      set G := (g : Matrix (Fin n) (Fin n) ℝ)
      have hgr := OMA.P_mo_366213.gram_posDef g
      set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (Gᵀ * G)
      have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Gᵀ * G))
      have hS_sym : Sᵀ = S := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
      have hS_sq : S * S = Gᵀ * G := by
        simpa [sq] using CFC.sq_sqrt (Gᵀ * G) hgr.1.posSemidef.nonneg
      have hS_det : S.det = 1 := by
        have hGG_psd : (Gᵀ * G).PosSemidef := hgr.1.posSemidef
        change (CFC.sqrt (Gᵀ * G)).det = 1
        rw [Matrix.PosSemidef.det_sqrt hGG_psd, show (Gᵀ * G).det = 1 from hgr.2]; simp
      have hS_pd : S.PosDef := (Matrix.PosSemidef.posDef_iff_isUnit hS_psd).mpr
        (by rw [Matrix.isUnit_iff_isUnit_det, hS_det]; exact isUnit_one)
      have hSu : IsUnit S.det := by rw [hS_det]; exact isUnit_one
      set k : Matrix (Fin n) (Fin n) ℝ := G * S⁻¹
      have hk_so : OMA.S_mo_366213.isSO n k := by
        refine ⟨?_, ?_⟩
        · dsimp only [k]
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ G S⁻¹,
            ← hS_sq, Matrix.mul_assoc S S S⁻¹, Matrix.mul_nonsing_inv S hSu, Matrix.mul_one,
            Matrix.transpose_nonsing_inv, hS_sym, Matrix.nonsing_inv_mul S hSu]
        · simp [k, G, Matrix.det_mul, Matrix.det_nonsing_inv, g.2, hS_det]
      refine ⟨(k, S), ⟨hk_so, hS_pd, hS_det, ?_⟩, ?_⟩
      · simp [k, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSu]
      · rintro ⟨k', S'⟩ ⟨hk', hS'_pd, hS'_det, hg'⟩
        have hS'_sym : S'ᵀ = S' := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS'_pd.isHermitian.eq
        have hsq_eq : S' * S' = S * S := by
          rw [hS_sq, hg', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k'ᵀ k',
            hk'.1, Matrix.one_mul, hS'_sym]
        have hSeq : S' = S := OMA.P_mo_366213.posDef_sqrt_unique hS'_pd hS_pd hsq_eq
        have hkeq : k' = k := by
          have hkS : k * S = G := by simp [k, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSu]
          have := congrArg (· * S⁻¹) (hg'.symm.trans hkS.symm)
          rw [hSeq] at this
          simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSu] using this
        exact Prod.ext hkeq hSeq
  · intro n hn k hk
    let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
    let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hE_skew : (OMA.S_mo_366213.genMat n hn)ᵀ = -OMA.S_mo_366213.genMat n hn := by
      ext i j
      change (Matrix.single i0 i1 (1 : ℝ) j i - Matrix.single i1 i0 (1 : ℝ) j i) =
        -(Matrix.single i0 i1 (1 : ℝ) i j - Matrix.single i1 i0 (1 : ℝ) i j)
      simp only [Matrix.single_apply]
      by_cases h1 : i = i0 ∧ j = i1
      · rcases h1 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
      · by_cases h2 : i = i1 ∧ j = i0
        · rcases h2 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
        · have h1' : ¬(i0 = j ∧ i1 = i) := fun ⟨a, b⟩ => h2 ⟨b.symm, a.symm⟩
          have h2' : ¬(i1 = j ∧ i0 = i) := fun ⟨a, b⟩ => h1 ⟨b.symm, a.symm⟩
          have h3' : ¬(i0 = i ∧ i1 = j) := fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩
          have h4' : ¬(i1 = i ∧ i0 = j) := fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
          simp [h1', h2', h3', h4']
    have hE_ne : OMA.S_mo_366213.genMat n hn ≠ 0 := by
      intro h0
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i0 i1) h0
      simp [OMA.S_mo_366213.genMat, Matrix.single_apply, i0, i1, hi01, hi01.symm] at this
    have hrot0 : OMA.S_mo_366213.rotMat n hn 0 = 1 := by
      ext i j
      rw [Matrix.one_apply]
      change (if i = i0 ∧ j = i0 then Real.cos 0 else if i = i0 ∧ j = i1 then Real.sin 0 else
        if i = i1 ∧ j = i0 then -Real.sin 0 else if i = i1 ∧ j = i1 then Real.cos 0 else
        if i = j then 1 else 0) = if i = j then 1 else 0
      simp only [Real.cos_zero, Real.sin_zero, neg_zero]
      by_cases h1 : i = i0 ∧ j = i0
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · by_cases h2 : i = i0 ∧ j = i1
        · rcases h2 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
        · by_cases h3 : i = i1 ∧ j = i0
          · rcases h3 with ⟨rfl, rfl⟩; simp [hi01]
          · by_cases h4 : i = i1 ∧ j = i1
            · rcases h4 with ⟨rfl, rfl⟩; simp [hi01, hi01.symm]
            · simp [h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hkt : kᵀ * k = 1 := hk.1
      have : kᵀ * (k * OMA.S_mo_366213.genMat n hn) = 0 := by rw [h0, Matrix.mul_zero]
      rw [← Matrix.mul_assoc, hkt, Matrix.one_mul] at this
      exact hE_ne this
    · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hk.1, Matrix.one_mul,
        Matrix.mul_assoc, hk.1, Matrix.mul_one, hE_skew, add_neg_cancel]
    · intro t
      have hrot_orth := OMA.P_mo_366213.rotMat_orth hn t
      have hrot_det : (OMA.S_mo_366213.rotMat n hn t).det = 1 := by
        have hcont : Continuous (fun s : ℝ => (OMA.S_mo_366213.rotMat n hn s).det) := by
          refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
          dsimp only [OMA.S_mo_366213.rotMat]
          split_ifs <;> fun_prop
        have hsq1 : ∀ s : ℝ, ((OMA.S_mo_366213.rotMat n hn s).det) ^ 2 = 1 := by
          intro s
          have hd := congrArg Matrix.det (OMA.P_mo_366213.rotMat_orth hn s)
          simpa [Matrix.det_mul, Matrix.det_transpose, sq] using hd
        have hconst : (OMA.S_mo_366213.rotMat n hn t).det = (OMA.S_mo_366213.rotMat n hn 0).det := by
          by_contra hne
          have hd0 : (OMA.S_mo_366213.rotMat n hn 0).det = 1 := by rw [hrot0, Matrix.det_one]
          have hdm1 : (OMA.S_mo_366213.rotMat n hn t).det = -1 := by
            rcases sq_eq_one_iff.mp (hsq1 t) with h1 | hm1
            · exact absurd (h1.trans hd0.symm) hne
            · exact hm1
          have h0mem : (0 : ℝ) ∈ Set.Icc (OMA.S_mo_366213.rotMat n hn t).det (OMA.S_mo_366213.rotMat n hn 0).det := by
            rw [hd0, hdm1]; constructor <;> norm_num
          have h0mem' : ∃ s : ℝ, (OMA.S_mo_366213.rotMat n hn s).det = 0 := by
            rcases le_or_gt 0 t with ht | ht
            · have := intermediate_value_Icc' ht hcont.continuousOn h0mem
              obtain ⟨s, _, hs⟩ := this; exact ⟨s, hs⟩
            · have := intermediate_value_Icc ht.le hcont.continuousOn h0mem
              obtain ⟨s, _, hs⟩ := this; exact ⟨s, hs⟩
          obtain ⟨s, hs⟩ := h0mem'
          have := hsq1 s; rw [hs] at this; norm_num at this
        rw [hconst, hrot0, Matrix.det_one]
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᵀ k, hk.1, Matrix.one_mul, hrot_orth]
      · simp [Matrix.det_mul, hk.2, hrot_det]
    · rw [hrot0, Matrix.mul_one]
    · intro i j
      have hrot_d : ∀ l : Fin n, HasDerivAt (fun t : ℝ => OMA.S_mo_366213.rotMat n hn t l j)
          (OMA.S_mo_366213.genMat n hn l j) 0 := by
        intro l
        by_cases h1 : l = i0 ∧ j = i0
        · rcases h1 with ⟨rfl, rfl⟩
          dsimp only [OMA.S_mo_366213.rotMat, OMA.S_mo_366213.genMat]
          simp [Matrix.single_apply, i0, i1, hi01, hi01.symm]
          simpa using Real.hasDerivAt_cos (0 : ℝ)
        · by_cases h2 : l = i0 ∧ j = i1
          · rcases h2 with ⟨rfl, rfl⟩
            dsimp only [OMA.S_mo_366213.rotMat, OMA.S_mo_366213.genMat]
            simp [Matrix.single_apply, i0, i1, hi01, hi01.symm]
            simpa using Real.hasDerivAt_sin (0 : ℝ)
          · by_cases h3 : l = i1 ∧ j = i0
            · rcases h3 with ⟨rfl, rfl⟩
              have hval : (fun t : ℝ => OMA.S_mo_366213.rotMat n hn t i1 i0) = (fun t : ℝ => -Real.sin t) := by
                ext t; simp [OMA.S_mo_366213.rotMat, i0, i1, hi01, hi01.symm]
              have hder : OMA.S_mo_366213.genMat n hn i1 i0 = -1 := by
                simp [OMA.S_mo_366213.genMat, Matrix.single_apply, i0, i1, hi01, hi01.symm]
              rw [hval, hder]
              have hd := (Real.hasDerivAt_sin (0 : ℝ)).neg
              rw [Real.cos_zero] at hd
              exact hd
            · by_cases h4 : l = i1 ∧ j = i1
              · rcases h4 with ⟨rfl, rfl⟩
                dsimp only [OMA.S_mo_366213.rotMat, OMA.S_mo_366213.genMat]
                simp [Matrix.single_apply, i0, i1, hi01, hi01.symm]
                simpa using Real.hasDerivAt_cos (0 : ℝ)
              · have h1' : ¬(i0 = l ∧ i1 = j) := fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
                have h2' : ¬(i1 = l ∧ i0 = j) := fun ⟨a, b⟩ => h3 ⟨a.symm, b.symm⟩
                have hval : (fun t : ℝ => OMA.S_mo_366213.rotMat n hn t l j) = (fun _ : ℝ => if l = j then (1 : ℝ) else 0) := by
                  ext t
                  change (if l = i0 ∧ j = i0 then Real.cos t else if l = i0 ∧ j = i1 then Real.sin t else
                    if l = i1 ∧ j = i0 then -Real.sin t else if l = i1 ∧ j = i1 then Real.cos t else
                    if l = j then 1 else 0) = _
                  simp [h1, h2, h3, h4]
                have hder : OMA.S_mo_366213.genMat n hn l j = 0 := by
                  change Matrix.single i0 i1 (1 : ℝ) l j - Matrix.single i1 i0 (1 : ℝ) l j = 0
                  simp [Matrix.single_apply, h1', h2']
                rw [hval, hder]
                exact hasDerivAt_const (0 : ℝ) (if l = j then (1 : ℝ) else 0)
      have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => (hrot_d l).const_mul (k i l)
      simpa [Matrix.mul_apply] using hsum
