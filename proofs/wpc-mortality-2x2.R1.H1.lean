import OMAReductions.R_wpc_mortality_2x2_R1

/-!
# Proof of `wpc-mortality-2x2.R1.H1`: Rank-1 and Nilpotent Pre-Filter Reduction

We prove that any computable decider `f` for the 2 × 2 integer matrix mortality problem on
reduced instances (containing no nilpotent matrix and at least one singular matrix) lifts to
a computable decider for all instances (`ComputablePred OMA.S_wpc_mortality_2x2.Mortal`).

Key ingredients:
1. Primitive recursiveness of testing `det(q) = 0` and `tr(q) = 0` for `q : ℤ × ℤ × ℤ × ℤ`,
   via the `(sign, natAbs)` decomposition of `Encodable.encode : ℤ → ℕ`, lifted to
   `∃ q ∈ L, ...` via `PrimrecPred.exists_mem_list`.
2. Nilpotent case: if `det(q) = 0` and `tr(q) = 0`, then `(toMat q) * (toMat q) = 0`
   (2 × 2 Cayley–Hamilton), witnessing `Mortal L` via the length-2 word `[i, i]`.
3. Nonsingular case: if every `q ∈ L` has `det(q) ≠ 0`, then every product of matrices
   from `L` has nonzero determinant over the integral domain `ℤ`, refuting `Mortal L`.
-/

namespace OMA.Mortality2x2H1

open OMA.S_wpc_mortality_2x2

/-- Sign bit of an integer read directly from its `Encodable` code (`true` iff `z < 0`). -/
private def isNeg (z : ℤ) : Bool :=
  (Encodable.encode z).bodd

/-- Magnitude of an integer read directly from its `Encodable` code (`z.natAbs`). -/
private def mag (z : ℤ) : ℕ :=
  cond (isNeg z) ((Encodable.encode z).div2 + 1) (Encodable.encode z).div2

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rw [Equiv.intEquivNat, Equiv.trans_apply]
  change Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rw [Equiv.intEquivNat, Equiv.trans_apply]
  change Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  simp

private lemma isNeg_eq (z : ℤ) : isNeg z = decide (z < 0) := by
  cases z with
  | ofNat n =>
    simp [isNeg, encode_int_ofNat, Nat.bodd_mul]
  | negSucc n =>
    simp [isNeg, encode_int_negSucc, Nat.bodd_succ, Nat.bodd_mul]

private lemma mag_eq (z : ℤ) : mag z = z.natAbs := by
  cases z with
  | ofNat n =>
    simp [mag, isNeg, encode_int_ofNat, Nat.bodd_mul, Nat.div2_val]
  | negSucc n =>
    simp [mag, isNeg, encode_int_negSucc, Nat.bodd_succ, Nat.bodd_mul, Nat.div2_val]

private lemma primrec_isNeg : Primrec isNeg :=
  Primrec.nat_bodd.comp Primrec.encode

private lemma primrec_mag : Primrec mag :=
  Primrec.cond primrec_isNeg
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.nat_div2.comp Primrec.encode)

private lemma primrec_bxor : Primrec₂ (fun a b : Bool => xor a b) :=
  (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq fun p => by
    cases p.1 <;> cases p.2 <;> rfl

private lemma mul_lt_zero_iff_xor {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y < 0 ↔ xor (decide (x < 0)) (decide (y < 0)) = true := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · have hpos : 0 < x * y := mul_pos_of_neg_of_neg hx' hy'
    simp [hx', hy', not_lt.mpr hpos.le]
  · have hneg : x * y < 0 := mul_neg_of_neg_of_pos hx' hy'
    simp [hx', not_lt.mpr hy'.le, hneg]
  · have hneg : x * y < 0 := mul_neg_of_pos_of_neg hx' hy'
    simp [not_lt.mpr hx'.le, hy', hneg]
  · have hpos : 0 < x * y := mul_pos hx' hy'
    simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le, not_lt.mpr hpos.le]

private lemma eq_of_natAbs_eq_of_sign_iff {u v : ℤ}
    (hm : u.natAbs = v.natAbs) (hs : u < 0 ↔ v < 0) : u = v := by
  rcases Int.natAbs_eq_natAbs_iff.mp hm with h | h
  · exact h
  · subst h
    by_cases hv : v = 0
    · simp [hv]
    · rcases lt_or_gt_of_ne hv with hlt | hgt
      · exfalso
        have : -v < 0 := hs.mpr hlt
        omega
      · exfalso
        have : v < 0 := hs.mp (by omega)
        omega

private lemma add_eq_zero_iff_mag_sign (a d : ℤ) :
    a + d = 0 ↔ mag a = mag d ∧ (mag a = 0 ∨ isNeg a ≠ isNeg d) := by
  rw [mag_eq, mag_eq, isNeg_eq, isNeg_eq]
  constructor
  · intro h
    have ha : a = -d := eq_neg_of_add_eq_zero_left h
    refine ⟨by simp [ha], ?_⟩
    by_cases h0 : a.natAbs = 0
    · exact Or.inl h0
    · right
      have ha0 : a ≠ 0 := by
        intro hz
        exact h0 (by simp [hz])
      rcases lt_or_gt_of_ne ha0 with hlt | hgt
      · have hd : ¬(d < 0) := by omega
        simp [hlt, hd]
      · have hd : d < 0 := by omega
        simp [not_lt.mpr hgt.le, hd]
  · rintro ⟨hm, h0 | hne⟩
    · have ha : a = 0 := Int.natAbs_eq_zero.mp h0
      have hd : d = 0 := Int.natAbs_eq_zero.mp (hm.symm.trans h0)
      simp [ha, hd]
    · by_cases ha0 : a = 0
      · have hd0 : d = 0 := Int.natAbs_eq_zero.mp (hm.symm.trans (by simp [ha0]))
        simp [ha0, hd0]
      · have hd0 : d ≠ 0 := by
          intro hz
          exact ha0 (Int.natAbs_eq_zero.mp (hm.trans (by simp [hz])))
        have hneg : a = -d := by
          apply eq_of_natAbs_eq_of_sign_iff (by simpa using hm)
          rcases lt_or_gt_of_ne ha0 with ha' | ha' <;> rcases lt_or_gt_of_ne hd0 with hd' | hd'
          · exfalso; exact hne (by simp [ha', hd'])
          · simp [ha', hd']
          · simp [not_lt.mpr ha'.le, hd'.le]
          · exfalso; exact hne (by simp [not_lt.mpr ha'.le, not_lt.mpr hd'.le])
        omega

private lemma det_eq_zero_iff_mag_sign (a b c d : ℤ) :
    a * d - b * c = 0 ↔
      mag a * mag d = mag b * mag c ∧
        (mag a * mag d = 0 ∨ xor (isNeg a) (isNeg d) = xor (isNeg b) (isNeg c)) := by
  rw [mag_eq, mag_eq, mag_eq, mag_eq, isNeg_eq, isNeg_eq, isNeg_eq, isNeg_eq]
  rw [sub_eq_zero]
  constructor
  · intro h
    have hm : a.natAbs * d.natAbs = b.natAbs * c.natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul, h]
    refine ⟨hm, ?_⟩
    by_cases h0 : a.natAbs * d.natAbs = 0
    · exact Or.inl h0
    · right
      have h0' : b.natAbs * c.natAbs ≠ 0 := hm ▸ h0
      have ha : a ≠ 0 := fun hz => h0 (by simp [hz])
      have hd : d ≠ 0 := fun hz => h0 (by simp [hz])
      have hb : b ≠ 0 := fun hz => h0' (by simp [hz])
      have hc : c ≠ 0 := fun hz => h0' (by simp [hz])
      have hiff : xor (decide (a < 0)) (decide (d < 0)) = true ↔
          xor (decide (b < 0)) (decide (c < 0)) = true := by
        rw [← mul_lt_zero_iff_xor ha hd, ← mul_lt_zero_iff_xor hb hc, h]
      cases h1 : xor (decide (a < 0)) (decide (d < 0)) <;>
        cases h2 : xor (decide (b < 0)) (decide (c < 0)) <;> simp_all
  · rintro ⟨hm, h0 | hxor⟩
    · have had : a * d = 0 := Int.natAbs_eq_zero.mp (by rw [Int.natAbs_mul]; exact h0)
      have hbc : b * c = 0 := Int.natAbs_eq_zero.mp (by rw [Int.natAbs_mul]; exact hm.symm.trans h0)
      rw [had, hbc]
    · by_cases h0 : a.natAbs * d.natAbs = 0
      · have had : a * d = 0 := Int.natAbs_eq_zero.mp (by rw [Int.natAbs_mul]; exact h0)
        have hbc : b * c = 0 := Int.natAbs_eq_zero.mp (by rw [Int.natAbs_mul]; exact hm.symm.trans h0)
        rw [had, hbc]
      · have h0' : b.natAbs * c.natAbs ≠ 0 := hm ▸ h0
        have ha : a ≠ 0 := fun hz => h0 (by simp [hz])
        have hd : d ≠ 0 := fun hz => h0 (by simp [hz])
        have hb : b ≠ 0 := fun hz => h0' (by simp [hz])
        have hc : c ≠ 0 := fun hz => h0' (by simp [hz])
        apply eq_of_natAbs_eq_of_sign_iff
        · rw [Int.natAbs_mul, Int.natAbs_mul]; exact hm
        · rw [mul_lt_zero_iff_xor ha hd, mul_lt_zero_iff_xor hb hc, hxor]

private def IsSing (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0

private def IsNilp (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  IsSing q ∧ q.1 + q.2.2.2 = 0

private lemma primrec_q1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.1) :=
  Primrec.fst

private lemma primrec_q2 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.1) :=
  Primrec.fst.comp Primrec.snd

private lemma primrec_q3 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

private lemma primrec_q4 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

private lemma primrecPred_isSing : PrimrecPred IsSing := by
  have hm1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => mag q.1 * mag q.2.2.2) :=
    Primrec.nat_mul.comp (primrec_mag.comp primrec_q1) (primrec_mag.comp primrec_q4)
  have hm2 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => mag q.2.1 * mag q.2.2.1) :=
    Primrec.nat_mul.comp (primrec_mag.comp primrec_q2) (primrec_mag.comp primrec_q3)
  have hx1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => xor (isNeg q.1) (isNeg q.2.2.2)) :=
    primrec_bxor.comp (primrec_isNeg.comp primrec_q1) (primrec_isNeg.comp primrec_q4)
  have hx2 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => xor (isNeg q.2.1) (isNeg q.2.2.1)) :=
    primrec_bxor.comp (primrec_isNeg.comp primrec_q2) (primrec_isNeg.comp primrec_q3)
  have hp : PrimrecPred (fun q : ℤ × ℤ × ℤ × ℤ =>
      mag q.1 * mag q.2.2.2 = mag q.2.1 * mag q.2.2.1 ∧
        (mag q.1 * mag q.2.2.2 = 0 ∨
          xor (isNeg q.1) (isNeg q.2.2.2) = xor (isNeg q.2.1) (isNeg q.2.2.1))) :=
    (Primrec.eq.comp hm1 hm2).and
      ((Primrec.eq.comp hm1 (Primrec.const 0)).or (Primrec.eq.comp hx1 hx2))
  exact hp.of_eq fun q => (det_eq_zero_iff_mag_sign q.1 q.2.1 q.2.2.1 q.2.2.2).symm

private lemma primrecPred_isTraceZero :
    PrimrecPred (fun q : ℤ × ℤ × ℤ × ℤ => q.1 + q.2.2.2 = 0) := by
  have hm1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => mag q.1) := primrec_mag.comp primrec_q1
  have hm4 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => mag q.2.2.2) := primrec_mag.comp primrec_q4
  have hs1 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => isNeg q.1) := primrec_isNeg.comp primrec_q1
  have hs4 : Primrec (fun q : ℤ × ℤ × ℤ × ℤ => isNeg q.2.2.2) := primrec_isNeg.comp primrec_q4
  have hp : PrimrecPred (fun q : ℤ × ℤ × ℤ × ℤ =>
      mag q.1 = mag q.2.2.2 ∧ (mag q.1 = 0 ∨ isNeg q.1 ≠ isNeg q.2.2.2)) :=
    (Primrec.eq.comp hm1 hm4).and
      ((Primrec.eq.comp hm1 (Primrec.const 0)).or (Primrec.eq.comp hs1 hs4).not)
  exact hp.of_eq fun q => (add_eq_zero_iff_mag_sign q.1 q.2.2.2).symm

private lemma primrecPred_isNilp : PrimrecPred IsNilp :=
  primrecPred_isSing.and primrecPred_isTraceZero

private lemma primrecPred_hasNilp :
    PrimrecPred (fun L : List (ℤ × ℤ × ℤ × ℤ) => ∃ q ∈ L, IsNilp q) :=
  primrecPred_isNilp.exists_mem_list

private lemma primrecPred_hasSing :
    PrimrecPred (fun L : List (ℤ × ℤ × ℤ × ℤ) => ∃ q ∈ L, IsSing q) :=
  primrecPred_isSing.exists_mem_list

private lemma toMat_sq_eq_zero_of_isNilp {q : ℤ × ℤ × ℤ × ℤ} (hq : IsNilp q) :
    toMat q * toMat q = 0 := by
  rcases q with ⟨a, b, c, d⟩
  rcases hq with ⟨hdet, htr⟩
  have htr' : a + d = 0 := htr
  have hd : d = -a := by omega
  have hdet' : a * d - b * c = 0 := hdet
  subst hd
  have hbc : b * c = -(a * a) := by
    have : -(a * a) - b * c = 0 := by simpa [mul_neg] using hdet'
    omega
  ext r c'
  fin_cases r <;> fin_cases c' <;> simp [toMat, Matrix.mul_apply, Fin.sum_univ_two]
  · omega
  · ring
  · ring
  · rw [mul_comm c b]
    omega

private lemma mortal_of_hasNilp {L : List (ℤ × ℤ × ℤ × ℤ)}
    (h : ∃ q ∈ L, IsNilp q) : Mortal L := by
  rcases h with ⟨q, hqL, hqNilp⟩
  rcases List.mem_iff_get.mp hqL with ⟨i, hi⟩
  refine ⟨[i, i], List.cons_ne_nil _ _, ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hi]
  exact toMat_sq_eq_zero_of_isNilp hqNilp

private lemma toMat_det (q : ℤ × ℤ × ℤ × ℤ) :
    (toMat q).det = q.1 * q.2.2.2 - q.2.1 * q.2.2.1 := by
  simp [toMat, Matrix.det_fin_two]

private lemma det_prod_ne_zero {L : List (ℤ × ℤ × ℤ × ℤ)}
    (hns : ∀ q ∈ L, ¬ IsSing q) (w : List (Fin L.length)) :
    ((w.map fun i => toMat (L.get i)).prod).det ≠ 0 := by
  induction w with
  | nil =>
    simp
  | cons i ws ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.det_mul]
    refine mul_ne_zero ?_ ih
    rw [toMat_det]
    exact hns (L.get i) (List.get_mem L i)

private lemma not_mortal_of_all_nonsing {L : List (ℤ × ℤ × ℤ × ℤ)}
    (hns : ∀ q ∈ L, ¬ IsSing q) : ¬ Mortal L := by
  rintro ⟨w, -, hw⟩
  have hne := det_prod_ne_zero hns w
  rw [hw, Matrix.det_zero] at hne
  exact hne rfl

private theorem main : OMA.R_wpc_mortality_2x2_R1.H1 := by
  rintro ⟨f, hf_comp, hf_spec⟩
  let _ : DecidablePred IsSing := fun q => inferInstanceAs (Decidable (_ = 0))
  let _ : DecidablePred IsNilp := fun q => inferInstanceAs (Decidable (_ ∧ _))
  let hasNilpB : List (ℤ × ℤ × ℤ × ℤ) → Bool := fun L => decide (∃ q ∈ L, IsNilp q)
  let hasSingB : List (ℤ × ℤ × ℤ × ℤ) → Bool := fun L => decide (∃ q ∈ L, IsSing q)
  have hNilp_comp : Computable hasNilpB := primrecPred_hasNilp.computablePred.decide
  have hSing_comp : Computable hasSingB := primrecPred_hasSing.computablePred.decide
  let dec : List (ℤ × ℤ × ℤ × ℤ) → Bool :=
    fun L => cond (hasNilpB L) true (cond (hasSingB L) (f L) false)
  have hdec_comp : Computable dec :=
    hNilp_comp.cond (Computable.const true) (hSing_comp.cond hf_comp (Computable.const false))
  have hdec_iff : ∀ L, dec L = true ↔ Mortal L := by
    intro L
    change cond (hasNilpB L) true (cond (hasSingB L) (f L) false) = true ↔ Mortal L
    cases hn : hasNilpB L
    · simp only [Bool.cond_false]
      have hnoNilp : ∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0) := by
        have hnot : ¬(∃ q ∈ L, IsNilp q) := of_decide_eq_false hn
        intro q hq hbad
        exact hnot ⟨q, hq, hbad⟩
      cases hs : hasSingB L
      · simp only [Bool.cond_false, Bool.false_eq_true, false_iff]
        have hnot : ¬(∃ q ∈ L, IsSing q) := of_decide_eq_false hs
        exact not_mortal_of_all_nonsing fun q hq hsing => hnot ⟨q, hq, hsing⟩
      · simp only [Bool.cond_true]
        have hsing : ∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 := of_decide_eq_true hs
        exact hf_spec L hnoNilp hsing
    · simp only [Bool.cond_true, true_iff]
      exact mortal_of_hasNilp (of_decide_eq_true hn)
  exact ComputablePred.computable_iff.mpr
    ⟨dec, hdec_comp, funext fun L => propext (hdec_iff L).symm⟩

end OMA.Mortality2x2H1

theorem OMA.solution : OMA.R_wpc_mortality_2x2_R1.H1 :=
  OMA.Mortality2x2H1.main
