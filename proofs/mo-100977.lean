import OMAStatements.S_mo_100977
import Mathlib

open OMA.S_mo_100977

private noncomputable def primeUnit (p : Nat.Primes) : ℚˣ :=
  Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.ne_zero)

private noncomputable def sgnUnit : ℝˣ →* ℚˣ where
  toFun x := if (0 : ℝ) < (x : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have ha : (a : ℝ) ≠ 0 := a.ne_zero
    have hb : (b : ℝ) ≠ 0 := b.ne_zero
    by_cases h1 : (0 : ℝ) < (a : ℝ) <;> by_cases h2 : (0 : ℝ) < (b : ℝ)
    · have : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos h1 h2
      simp [h1, h2, this]
    · have h2' : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp h2) hb
      have : ¬ (0 : ℝ) < (a : ℝ) * (b : ℝ) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h1.le h2'.le)
      simp [h1, h2, this]
    · have h1' : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp h1) ha
      have : ¬ (0 : ℝ) < (a : ℝ) * (b : ℝ) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h1'.le h2.le)
      simp [h1, h2, this]
    · have h1' : (a : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp h1) ha
      have h2' : (b : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp h2) hb
      have : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos_of_neg_of_neg h1' h2'
      simp [h1, h2, this]

private noncomputable def valAt (u : FiniteIdele) (p : Nat.Primes) : ℤ :=
  (u.1 p : ℚ_[p.1]).valuation

private lemma valAt_mul (a b : FiniteIdele) (p : Nat.Primes) :
    valAt (a * b) p = valAt a p + valAt b p := by
  change ((a.1 p : ℚ_[p.1]) * (b.1 p : ℚ_[p.1])).valuation = _
  exact Padic.valuation_mul (a.1 p).ne_zero (b.1 p).ne_zero

private noncomputable def qPos : FiniteIdele →* ℚˣ where
  toFun u := ∏ᶠ p : Nat.Primes, (primeUnit p) ^ (valAt u p)
  map_one' := finprod_eq_one_of_forall_eq_one fun p => by
    change (primeUnit p) ^ ((1 : ℚ_[p.1]).valuation) = 1
    simp
  map_mul' a b := by
    have ha : (Function.mulSupport fun p : Nat.Primes => (primeUnit p) ^ (valAt a p)).Finite :=
      a.2.subset fun p hp h0 => hp (by simp [valAt, h0])
    have hb : (Function.mulSupport fun p : Nat.Primes => (primeUnit p) ^ (valAt b p)).Finite :=
      b.2.subset fun p hp h0 => hp (by simp [valAt, h0])
    have heq : (fun p : Nat.Primes => (primeUnit p) ^ (valAt (a * b) p)) =
        fun p : Nat.Primes => (primeUnit p) ^ (valAt a p) * (primeUnit p) ^ (valAt b p) := by
      ext p; rw [valAt_mul, zpow_add]
    rw [heq, finprod_mul_distrib ha hb]

private noncomputable def qOfIdele : IdeleQ →* ℚˣ where
  toFun z := sgnUnit z.1 * qPos z.2
  map_one' := by simp
  map_mul' a b := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm _ _ _ _

private lemma valuation_qPos (u : FiniteIdele) (p : Nat.Primes) :
    ((qPos u).val : ℚ_[p.1]).valuation = (u.1 p : ℚ_[p.1]).valuation := by
  have hsup : (Function.mulSupport fun q : Nat.Primes => (primeUnit q) ^ (valAt u q)).Finite :=
    u.2.subset fun q hq h0 => hq (by simp [valAt, h0])
  dsimp [qPos]
  rw [finprod_eq_prod _ hsup]
  have hval_prod : ∀ s : Finset Nat.Primes,
      ((∏ q ∈ s, (primeUnit q) ^ (valAt u q)).val : ℚ_[p.1]).valuation =
      ∑ q ∈ s, if q = p then valAt u q else 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | @cons a s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, Units.val_mul, Rat.cast_mul,
        Padic.valuation_mul (by exact_mod_cast (Units.ne_zero _)) (by exact_mod_cast (Units.ne_zero _)),
        ih]
      congr 1
      rw [Units.val_zpow_eq_zpow_val, Rat.cast_zpow, Padic.valuation_zpow]
      by_cases hap : a = p
      · subst hap
        rw [if_pos rfl]
        change (valAt u a) * ((a.1 : ℚ_[a.1]).valuation) = valAt u a
        rw [Padic.valuation_p, mul_one]
      · rw [if_neg hap]
        have hndvd : ¬ p.1 ∣ a.1 := fun h => hap (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 a.2).mp h).symm)
        have hva : ((a.1 : ℚ) : ℚ_[p.1]).valuation = 0 := by
          rw [Rat.cast_natCast, Padic.valuation_natCast a.1, padicValNat.eq_zero_of_not_dvd hndvd]
          simp
        change (valAt u a) * (((a.1 : ℚ) : ℚ_[p.1]).valuation) = 0
        rw [hva, mul_zero]
  rw [hval_prod hsup.toFinset]
  change ∑ q ∈ hsup.toFinset, (if q = p then valAt u q else 0) = valAt u p
  by_cases hmem : p ∈ hsup.toFinset
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have hnot : (primeUnit p) ^ (valAt u p) = 1 := by
        simpa [Function.mem_mulSupport] using hmem
      by_contra hne
      have h := congrArg (fun x : ℚˣ => (x.val : ℚ_[p.1]).valuation) hnot
      rw [Units.val_zpow_eq_zpow_val, Units.val_one] at h
      change (((p.1 : ℚ) ^ (valAt u p) : ℚ) : ℚ_[p.1]).valuation = (1 : ℚ_[p.1]).valuation at h
      rw [Rat.cast_zpow, Rat.cast_natCast, Padic.valuation_zpow, Padic.valuation_p, mul_one,
        Padic.valuation_one] at h
      exact hne h.symm
    · intro q hq; simp [show q ≠ p from fun h => hmem (h ▸ hq)]

private lemma valuation_qOfIdele (z : IdeleQ) (p : Nat.Primes) :
    ((qOfIdele z).val : ℚ_[p.1]).valuation = (z.2.1 p : ℚ_[p.1]).valuation := by
  have hs_ne : ((sgnUnit z.1).val : ℚ_[p.1]) ≠ 0 := by exact_mod_cast (sgnUnit z.1).ne_zero
  have hq_ne : ((qPos z.2).val : ℚ_[p.1]) ≠ 0 := by exact_mod_cast (qPos z.2).ne_zero
  have hmul : ((qOfIdele z).val : ℚ_[p.1]) = ((sgnUnit z.1).val : ℚ_[p.1]) * ((qPos z.2).val : ℚ_[p.1]) := by
    change (((sgnUnit z.1 * qPos z.2).val : ℚ) : ℚ_[p.1]) = _
    rw [Units.val_mul, Rat.cast_mul]
  rw [hmul, Padic.valuation_mul hs_ne hq_ne, valuation_qPos z.2 p]
  have hs : ((sgnUnit z.1).val : ℚ_[p.1]).valuation = 0 := by
    dsimp [sgnUnit]
    split_ifs
    · simp
    · have hm : ((-1 : ℚ_[p.1]) * (-1 : ℚ_[p.1])).valuation = 0 := by simp
      rw [Padic.valuation_mul (by norm_num) (by norm_num)] at hm
      simp only [Units.val_neg, Units.val_one, Rat.cast_neg, Rat.cast_one]
      linarith
  rw [hs, zero_add]

private lemma valuation_inv_padic {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) :
    x⁻¹.valuation = -x.valuation := by
  have h := Padic.valuation_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, Padic.valuation_one] at h
  linarith

private lemma qPos_pos (u : FiniteIdele) : (0 : ℚ) < (qPos u).val := by
  have hsup : (Function.mulSupport fun q : Nat.Primes => (primeUnit q) ^ (valAt u q)).Finite :=
    u.2.subset fun q hq h0 => hq (by simp [valAt, h0])
  dsimp [qPos]
  rw [finprod_eq_prod _ hsup]
  change (0 : ℚ) < Units.coeHom ℚ (∏ q ∈ hsup.toFinset, (primeUnit q) ^ (valAt u q))
  rw [map_prod]
  refine Finset.prod_pos fun q _ => ?_
  change (0 : ℚ) < ((primeUnit q) ^ (valAt u q)).val
  rw [Units.val_zpow_eq_zpow_val]
  exact zpow_pos (Nat.cast_pos.mpr q.2.pos) _

private lemma diagQ_fst_val (q : ℚˣ) : ((diagQ q).1 : ℝ) = (q.val : ℝ) := rfl

private lemma diagQ_snd_val (q : ℚˣ) (p : Nat.Primes) : ((diagQ q).2.1 p : ℚ_[p.1]) = (q.val : ℚ_[p.1]) := rfl

private lemma qOfIdele_diagQ (r : ℚˣ) : qOfIdele (diagQ r) = r := by
  apply Units.ext
  have hs : (sgnUnit (diagQ r).1).val = if (0 : ℚ) < r.val then 1 else -1 := by
    change (if (0 : ℝ) < ((diagQ r).1 : ℝ) then (1 : ℚˣ) else -1).val = _
    rw [diagQ_fst_val]
    by_cases h : (0 : ℚ) < r.val
    · have hR : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast h
      simp [h, hR]
    · have hR : ¬ (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast h
      simp [h, hR]
  have hpos_val : (qPos (diagQ r).2).val = |r.val| := by
    have hq_pos : (0 : ℚ) < (qPos (diagQ r).2).val := qPos_pos _
    have hr_pos : (0 : ℚ) < |r.val| := abs_pos.mpr r.ne_zero
    have hvp : ∀ p : Nat.Primes,
        padicValRat p.1 (qPos (diagQ r).2).val = padicValRat p.1 |r.val| := by
      intro p
      have h1 : ((qPos (diagQ r).2).val : ℚ_[p.1]).valuation = (r.val : ℚ_[p.1]).valuation :=
        valuation_qPos (diagQ r).2 p
      rw [Padic.valuation_ratCast, Padic.valuation_ratCast] at h1
      have habs : padicValRat p.1 |r.val| = padicValRat p.1 r.val := by
        by_cases hneg : r.val < 0
        · rw [abs_of_neg hneg, padicValRat.neg]
        · rw [abs_of_nonneg (not_lt.mp hneg)]
      rw [habs]
      exact h1
    have hA_ne : (qPos (diagQ r).2).val.num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_pos.ne')
    have hB_ne : |r.val|.num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr_pos.ne')
    have hmul_eq : (qPos (diagQ r).2).val.num.natAbs * |r.val|.den =
        |r.val|.num.natAbs * (qPos (diagQ r).2).val.den := by
      refine Nat.eq_of_factorization_eq
        (mul_ne_zero hA_ne |r.val|.den_ne_zero)
        (mul_ne_zero hB_ne (qPos (diagQ r).2).val.den_ne_zero) fun p => ?_
      by_cases hp : p.Prime
      · have h := hvp ⟨p, hp⟩
        change padicValRat p (qPos (diagQ r).2).val = padicValRat p |r.val| at h
        rw [padicValRat, padicValRat] at h
        have ha1 : padicValInt p (qPos (diagQ r).2).val.num = padicValNat p (qPos (diagQ r).2).val.num.natAbs := rfl
        have hb1 : padicValInt p |r.val|.num = padicValNat p |r.val|.num.natAbs := rfl
        rw [ha1, hb1] at h
        rw [Nat.factorization_mul hA_ne |r.val|.den_ne_zero,
            Nat.factorization_mul hB_ne (qPos (diagQ r).2).val.den_ne_zero,
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_def _ hp, Nat.factorization_def _ hp,
            Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hcast : ((qPos (diagQ r).2).val.num.natAbs : ℚ) * (|r.val|.den : ℚ) =
        (|r.val|.num.natAbs : ℚ) * ((qPos (diagQ r).2).val.den : ℚ) := by exact_mod_cast hmul_eq
    have hrat_eq : ∀ q : ℚ, 0 ≤ q → q = (q.num.natAbs : ℚ) / (q.den : ℚ) := fun q hq => by
      have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
      have hnum : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
      rw [hnum, Rat.num_div_den]
    rw [hrat_eq _ hq_pos.le, hrat_eq _ hr_pos.le,
      div_eq_div_iff (Nat.cast_ne_zero.mpr (qPos (diagQ r).2).val.den_ne_zero)
      (Nat.cast_ne_zero.mpr |r.val|.den_ne_zero)]
    exact hcast
  change (sgnUnit (diagQ r).1).val * (qPos (diagQ r).2).val = r.val
  rw [hs, hpos_val]
  by_cases h : (0 : ℚ) < r.val
  · simp [h, abs_of_pos h]
  · have hneg : r.val < 0 := lt_of_le_of_ne (not_lt.mp h) r.ne_zero
    simp [h, abs_of_neg hneg]

private noncomputable def toPadicIntUnit {p : ℕ} [Fact p.Prime] (u : (ℚ_[p])ˣ)
    (hv : (u : ℚ_[p]).valuation = 0) : (ℤ_[p])ˣ :=
  let hn : ‖(u : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation u.ne_zero, hv]; simp
  let a : ℤ_[p] := ⟨(u : ℚ_[p]), hn.le⟩
  let b : ℤ_[p] := ⟨((u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]), by
    have : ‖((u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p])‖ = 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv, hn, inv_one]
    exact this.le⟩
  ⟨a, b, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩

private lemma mul_diagQ_inv_fst (z : IdeleQ) (q : ℚˣ) :
    (((z * (diagQ q)⁻¹).1 : ℝˣ) : ℝ) = (z.1 : ℝ) * (q.val : ℝ)⁻¹ := by
  change ((z.1 * ((diagQ q).1)⁻¹ : ℝˣ) : ℝ) = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, diagQ_fst_val]

private lemma mul_diagQ_inv_snd (z : IdeleQ) (q : ℚˣ) (p : Nat.Primes) :
    (((z * (diagQ q)⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) = (z.2.1 p : ℚ_[p.1]) * (q.val : ℚ_[p.1])⁻¹ := by
  change (((z.2.1 p) * ((diagQ q).2.1 p)⁻¹ : (ℚ_[p.1])ˣ) : ℚ_[p.1]) = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, diagQ_snd_val]

private noncomputable def psi : IdeleQ →* PosReal × ProfiniteUnits where
  toFun z :=
    let w := z * (diagQ (qOfIdele z))⁻¹
    (⟨w.1, by
        have hw : (w.1 : ℝ) = |(z.1 : ℝ)| / ((qPos z.2).val : ℝ) := by
          rw [mul_diagQ_inv_fst]
          change (z.1 : ℝ) * ((((sgnUnit z.1 * qPos z.2).val : ℚ) : ℝ))⁻¹ = _
          rw [Units.val_mul, Rat.cast_mul]
          by_cases h : (0 : ℝ) < (z.1 : ℝ)
          · have hs : (sgnUnit z.1).val = 1 := by simp [sgnUnit, h]
            rw [hs]; simp [abs_of_pos h, div_eq_mul_inv]
          · have hneg : (z.1 : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp h) z.1.ne_zero
            have hs : (sgnUnit z.1).val = -1 := by simp [sgnUnit, h]
            rw [hs]; simp [abs_of_neg hneg, div_eq_mul_inv]
        change (0 : ℝ) < (w.1 : ℝ)
        rw [hw]
        exact div_pos (abs_pos.mpr z.1.ne_zero) (by exact_mod_cast qPos_pos z.2)⟩,
      fun p => toPadicIntUnit (w.2.1 p) (by
        have hqne : ((qOfIdele z).val : ℚ_[p.1]) ≠ 0 := by exact_mod_cast (qOfIdele z).ne_zero
        rw [mul_diagQ_inv_snd, Padic.valuation_mul (z.2.1 p).ne_zero (inv_ne_zero hqne),
          valuation_inv_padic _ hqne, valuation_qOfIdele z p, add_neg_cancel]))
  map_one' := by
    apply Prod.ext
    · apply Subtype.ext; apply Units.ext; simp
    · ext p; apply Subtype.ext; simp [toPadicIntUnit]
  map_mul' a b := by
    apply Prod.ext
    · apply Subtype.ext; apply Units.ext
      simp only [Prod.fst_mul, Subgroup.coe_mul, Units.val_mul, map_mul, mul_inv]
      ring
    · ext p; apply Subtype.ext
      change (((a * b * (diagQ (qOfIdele (a * b)))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) =
        (((a * (diagQ (qOfIdele a))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) *
        (((b * (diagQ (qOfIdele b))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1])
      rw [mul_diagQ_inv_snd, mul_diagQ_inv_snd, mul_diagQ_inv_snd, map_mul, Units.val_mul, Rat.cast_mul]
      change ((a.2.1 p : ℚ_[p.1]) * (b.2.1 p : ℚ_[p.1])) *
          (((qOfIdele a).val : ℚ_[p.1]) * ((qOfIdele b).val : ℚ_[p.1]))⁻¹ = _
      ring

private lemma padicIntUnit_val_zero {p : ℕ} [hp : Fact p.Prime] (u : (ℤ_[p])ˣ) :
    ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have hn : ‖(u : ℤ_[p])‖ = 1 := PadicInt.norm_units u
  have hne : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro hz
    have h0 : ‖(u : ℤ_[p])‖ = 0 := by change ‖((u : ℤ_[p]) : ℚ_[p])‖ = 0; simp [hz]
    linarith
  have h1 : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := hn
  rw [Padic.norm_eq_zpow_neg_valuation hne] at h1
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have := (zpow_right_inj₀ (by linarith) hp_gt.ne').mp (h1.trans (zpow_zero _).symm)
  omega

private lemma psi_surj : Function.Surjective psi := by
  rintro ⟨t, u⟩
  let z : IdeleQ := (t.1, ⟨fun p => Units.map (PadicInt.Coe.ringHom (p := p.1)).toMonoidHom (u p), by
    have hempty : {p : Nat.Primes | ((u p : ℤ_[p.1]) : ℚ_[p.1]).valuation ≠ 0} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact padicIntUnit_val_zero (u p)
    change {p : Nat.Primes | ((u p : ℤ_[p.1]) : ℚ_[p.1]).valuation ≠ 0}.Finite
    rw [hempty]
    exact Set.finite_empty⟩)
  refine ⟨z, ?_⟩
  have hq1 : qOfIdele z = 1 := by
    dsimp [qOfIdele]
    have h1 : sgnUnit z.1 = 1 := by
      have ht : (0 : ℝ) < (t.1 : ℝ) := t.2
      change (if (0 : ℝ) < (t.1 : ℝ) then (1 : ℚˣ) else -1) = 1
      simp [ht]
    have h2 : qPos z.2 = 1 := finprod_eq_one_of_forall_eq_one fun p => by
      change (primeUnit p) ^ ((u p : ℤ_[p.1]) : ℚ_[p.1]).valuation = 1
      rw [padicIntUnit_val_zero (u p), zpow_zero]
    rw [h1, h2, mul_one]
  apply Prod.ext
  · apply Subtype.ext; apply Units.ext
    change (((z * (diagQ (qOfIdele z))⁻¹).1 : ℝˣ) : ℝ) = (t.1 : ℝ)
    rw [hq1, map_one, inv_one, mul_one]
  · ext p; apply Subtype.ext
    change (((z * (diagQ (qOfIdele z))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) = ((u p : ℤ_[p.1]) : ℚ_[p.1])
    rw [hq1, map_one, inv_one, mul_one]; rfl

private lemma psi_ker : psi.ker = diagQ.range := by
  ext z
  constructor
  · intro hz
    have h1 : (z * (diagQ (qOfIdele z))⁻¹).1 = 1 := by
      have := congrArg (fun x => x.1.1) hz
      simpa [psi] using this
    have h2 : (z * (diagQ (qOfIdele z))⁻¹).2 = 1 := by
      apply Subtype.ext; ext p
      have := congrArg (fun x => ((x.2 p : ℤ_[p.1]) : ℚ_[p.1])) hz
      simpa [psi, toPadicIntUnit] using this
    refine ⟨qOfIdele z, ?_⟩
    have : z * (diagQ (qOfIdele z))⁻¹ = 1 := Prod.ext h1 h2
    exact (eq_of_mul_inv_eq_one this).symm
  · rintro ⟨r, rfl⟩
    have hr := qOfIdele_diagQ r
    change psi (diagQ r) = 1
    apply Prod.ext
    · apply Subtype.ext; apply Units.ext; simp [psi, hr]
    · ext p; apply Subtype.ext
      change (((diagQ r * (diagQ (qOfIdele (diagQ r)))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) = 1
      rw [hr, mul_inv_cancel]; simp

theorem OMA.solution : type_of% @OMA.S_mo_100977.main := by
  have heqv : (IdeleQ ⧸ diagQ.range) ≃* PosReal × ProfiniteUnits :=
    (QuotientGroup.quotientMulEquivOfEq psi_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective psi psi_surj)
  have hU_eq : diagQ.range ⊔ Ufin = ((MonoidHom.fst PosReal ProfiniteUnits).comp psi).ker := by
    ext z
    constructor
    · intro h
      rw [Subgroup.mem_sup] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      have ha1 : (psi a).1 = 1 := congrArg Prod.fst (by rwa [← MonoidHom.mem_ker, psi_ker] : psi a = 1)
      have hb1 : (psi b).1 = 1 := by
        have hqb : qOfIdele b = 1 := by
          dsimp [qOfIdele]
          have hs : sgnUnit b.1 = 1 := by simp [sgnUnit, hb.1]
          have hqp : qPos b.2 = 1 := finprod_eq_one_of_forall_eq_one fun p => by
            change (primeUnit p) ^ (b.2.1 p : ℚ_[p.1]).valuation = 1
            rw [hb.2 p, zpow_zero]
          rw [hs, hqp, mul_one]
        apply Subtype.ext; apply Units.ext
        simp [psi, hqb, hb.1]
      change (psi (a * b)).1 = 1
      rw [map_mul, Prod.fst_mul, ha1, hb1, mul_one]
    · intro hz
      have hz1 : (psi z).1 = 1 := hz
      rw [Subgroup.mem_sup]
      refine ⟨diagQ (qOfIdele z), ⟨qOfIdele z, rfl⟩, z * (diagQ (qOfIdele z))⁻¹, ?_,
        by rw [mul_comm]; exact inv_mul_cancel_right _ _⟩
      refine ⟨?_, fun p => ?_⟩
      · have := congrArg (fun x => x.1) hz1
        simpa [psi] using this
      · have hqne : ((qOfIdele z).val : ℚ_[p.1]) ≠ 0 := by exact_mod_cast (qOfIdele z).ne_zero
        rw [mul_diagQ_inv_snd, Padic.valuation_mul (z.2.1 p).ne_zero (inv_ne_zero hqne),
          valuation_inv_padic _ hqne, valuation_qOfIdele z p, add_neg_cancel]
  have heqvU : (IdeleQ ⧸ (diagQ.range ⊔ Ufin)) ≃* PosReal :=
    (QuotientGroup.quotientMulEquivOfEq hU_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fun t =>
        let ⟨z, hz⟩ := psi_surj (t, 1)
        ⟨z, by simp [hz]⟩)
  refine ⟨⟨heqv⟩, ⟨heqvU⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have : Nontrivial PosReal :=
      ⟨⟨1, by simp⟩, ⟨Units.mk0 2 (by norm_num), by show (0 : ℝ) < 2; norm_num⟩, by
        intro h; have := congrArg (fun x : PosReal => (x.1 : ℝ)) h; norm_num at this⟩
    exact heqvU.toEquiv.nontrivial
  · have hD_eq : diagQ.range ⊔ Dinf = ((MonoidHom.snd PosReal ProfiniteUnits).comp psi).ker := by
      ext z
      constructor
      · intro h
        rw [Subgroup.mem_sup] at h
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        have ha2 : (psi a).2 = 1 := congrArg Prod.snd (by rwa [← MonoidHom.mem_ker, psi_ker] : psi a = 1)
        have hb2 : (psi b).2 = 1 := by
          have hqb : qOfIdele b = 1 := by
            dsimp [qOfIdele]
            have hs : sgnUnit b.1 = 1 := by simp [sgnUnit, hb.1]
            have hqp : qPos b.2 = 1 := by simp [hb.2]
            rw [hs, hqp, mul_one]
          ext p; apply Subtype.ext
          change (((b * (diagQ (qOfIdele b))⁻¹).2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]) = 1
          rw [hqb, map_one, inv_one, mul_one, hb.2]; simp
        change (psi (a * b)).2 = 1
        rw [map_mul, Prod.snd_mul, ha2, hb2, mul_one]
      · intro hz
        have hz2 : (psi z).2 = 1 := hz
        rw [Subgroup.mem_sup]
        refine ⟨diagQ (qOfIdele z), ⟨qOfIdele z, rfl⟩, z * (diagQ (qOfIdele z))⁻¹, ?_,
          by rw [mul_comm]; exact inv_mul_cancel_right _ _⟩
        refine ⟨(psi z).1.2, ?_⟩
        apply Subtype.ext; ext p
        have := congrArg (fun x => ((x p : ℤ_[p.1]) : ℚ_[p.1])) hz2
        simpa [psi, toPadicIntUnit] using this
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hD_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ fun u => by
        obtain ⟨z, hz⟩ := psi_surj (1, u)
        exact ⟨z, by simp [hz]⟩)⟩
  · have htop : diagQ.range ⊔ (Dinf ⊔ Ufin) = ⊤ := by
      ext z
      simp only [Subgroup.mem_top, iff_true]
      rw [Subgroup.mem_sup]
      let w := z * (diagQ (qOfIdele z))⁻¹
      refine ⟨diagQ (qOfIdele z), ⟨qOfIdele z, rfl⟩, w, ?_,
        by dsimp [w]; rw [mul_comm]; exact inv_mul_cancel_right _ _⟩
      rw [Subgroup.mem_sup]
      refine ⟨(w.1, 1), ⟨(psi z).1.2, rfl⟩, (1, w.2), ⟨rfl, fun p => ?_⟩, ?_⟩
      · have hqne : ((qOfIdele z).val : ℚ_[p.1]) ≠ 0 := by exact_mod_cast (qOfIdele z).ne_zero
        change ((w.2.1 p : (ℚ_[p.1])ˣ) : ℚ_[p.1]).valuation = 0
        rw [mul_diagQ_inv_snd, Padic.valuation_mul (z.2.1 p).ne_zero (inv_ne_zero hqne),
          valuation_inv_padic _ hqne, valuation_qOfIdele z p, add_neg_cancel]
      · exact Prod.ext (mul_one w.1) (one_mul w.2)
    exact ⟨fun a b => Quotient.inductionOn₂' a b fun x y =>
      QuotientGroup.eq.mpr (by rw [htop]; trivial)⟩
  · let f : Set.Ioi (0 : ℝ) → PosReal := fun x => ⟨Units.mk0 x.1 x.2.ne', x.2⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk
        (Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.inv₀ fun x => x.2.ne'⟩) _
    have hf_surj : Function.Surjective f := fun y => ⟨⟨(y.1 : ℝ), y.2⟩, by apply Subtype.ext; apply Units.ext; rfl⟩
    have : ConnectedSpace (Set.Ioi (0 : ℝ)) := isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
    exact hf_surj.connectedSpace hf_cont
  · refine ⟨fun s _ hs => ?_⟩
    intro a ha b hb
    ext p
    have hfp_cont : Continuous (fun u : ProfiniteUnits => (u p : ℤ_[p.1])) :=
      Units.continuous_val.comp (continuous_apply p)
    have hconn : IsPreconnected ((fun u : ProfiniteUnits => (u p : ℤ_[p.1])) '' s) :=
      hs.image _ hfp_cont.continuousOn
    have hsub : ((fun u : ProfiniteUnits => (u p : ℤ_[p.1])) '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := ℤ_[p.1]) _ (Set.subset_univ _) hconn
    exact hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
