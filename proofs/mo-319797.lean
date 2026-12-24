import OMAStatements.S_mo_319797
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_319797.Aux

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

private abbrev A (K : Type*) [Field K] (n : ℕ) :=
  MvPolynomial (Fin n) (Polynomial K)

private noncomputable abbrev D (f : MvPolynomial (Fin n) K) (i : Fin n)
    (c : Polynomial K) (g : A K n) :=
  (DiffOp.deriv i).evalShift f c g

private lemma D_step (f : MvPolynomial (Fin n) K) (i : Fin n)
    (c : Polynomial K) (g : A K n) :
    D f i c (g * liftPoly f) = D f i (c + 1) g * liftPoly f := by
  simp only [D, DiffOp.evalShift, Derivation.leibniz, smul_eq_mul, liftPoly, pderiv_map,
    map_add, map_one]
  ring

private lemma D_shift (f : MvPolynomial (Fin n) K) (i : Fin n)
    (c : Polynomial K) (g : A K n) (r : ℕ) :
    D f i c (g * liftPoly f ^ r) =
      D f i (c + (r : Polynomial K)) g * liftPoly f ^ r := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, D_step, ih]
    simp only [Nat.cast_succ]
    rw [show c + 1 + (r : Polynomial K) = c + ((r : Polynomial K) + 1) by ring,
      mul_assoc]

private lemma shift (f : MvPolynomial (Fin n) K) (P : DiffOp K n)
    (c : Polynomial K) (g : A K n) (r : ℕ) :
    P.evalShift f c (g * liftPoly f ^ r) =
      P.evalShift f (c + (r : Polynomial K)) g * liftPoly f ^ r := by
  induction P generalizing c g with
  | mul a => simp [DiffOp.evalShift, mul_assoc]
  | deriv i => exact D_shift f i c g r
  | add P Q hp hq =>
    simp only [DiffOp.evalShift, hp, hq]
    ring
  | comp P Q hp hq =>
    simp only [DiffOp.evalShift, hq, hp]
    congr 2
    ring

private lemma commute (f : MvPolynomial (Fin n) K) (i j : Fin n)
    (c : Polynomial K) (g : A K n) :
    (DiffOp.comp (DiffOp.deriv i) (DiffOp.mul (X j))).evalShift f c g -
      (DiffOp.comp (DiffOp.mul (X j)) (DiffOp.deriv i)).evalShift f c g =
      if i = j then g * liftPoly f else 0 := by
  by_cases h : i = j
  · subst j
    simp only [DiffOp.evalShift, DiffOp.order, Nat.cast_zero, sub_zero, Derivation.leibniz,
      pderiv_X_self, smul_eq_mul, mul_one, if_true]
    ring
  · simp only [DiffOp.evalShift, DiffOp.order, Nat.cast_zero, sub_zero, Derivation.leibniz,
      pderiv_X_of_ne (Ne.symm h), smul_eq_mul, mul_zero, add_zero, if_neg h]
    ring

private def Produces (f : MvPolynomial (Fin n) K) (r : ℕ) (P : DiffOp K n)
    (h : A K n) : Prop :=
  P.evalShift f 1 1 * liftPoly f ^ r = h * liftPoly f ^ P.order

private def Reach (f : MvPolynomial (Fin n) K) (r : ℕ) (h : A K n) : Prop :=
  ∃ P : DiffOp K n, Produces f r P h

private lemma produces_add {f : MvPolynomial (Fin n) K} {r : ℕ}
    {P Q : DiffOp K n} {h k : A K n}
    (hp : Produces f r P h) (hq : Produces f r Q k) :
    Produces f r (.add P Q) (h + k) := by
  unfold Produces at *
  simp only [DiffOp.evalShift, DiffOp.order, add_mul]
  calc
    _ = (P.evalShift f 1 1 * liftPoly f ^ r) *
          liftPoly f ^ (max P.order Q.order - P.order) +
        (Q.evalShift f 1 1 * liftPoly f ^ r) *
          liftPoly f ^ (max P.order Q.order - Q.order) := by ring
    _ = _ := by
      rw [hp, hq, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        Nat.add_sub_of_le (le_max_left _ _), Nat.add_sub_of_le (le_max_right _ _)]

private lemma produces_sum {ι : Type*} (s : Finset ι) {f : MvPolynomial (Fin n) K}
    {r m : ℕ} (h : ι → A K n)
    (hh : ∀ i ∈ s, ∃ P : DiffOp K n, P.order ≤ m ∧ Produces f r P (h i)) :
    ∃ P : DiffOp K n, P.order ≤ m ∧ Produces f r P (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.mul 0, Nat.zero_le _, by simp [Produces, DiffOp.evalShift]⟩
  | insert i s hi ih =>
    obtain ⟨P, hp, hp'⟩ := hh i (Finset.mem_insert_self _ _)
    obtain ⟨Q, hq, hq'⟩ := ih (fun j hj => hh j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact ⟨.add P Q, max_le hp hq, produces_add hp' hq'⟩

private lemma Reach.sum {ι : Type*} (s : Finset ι) {f : MvPolynomial (Fin n) K}
    {r : ℕ} (h : ι → A K n) (hh : ∀ i, Reach f r (h i)) :
    Reach f r (∑ i ∈ s, h i) := by
  classical
  choose P hp using hh
  obtain ⟨Q, _, hQ⟩ := produces_sum s (m := s.sup fun i => (P i).order) h
    (fun i hi => ⟨P i, Finset.le_sup (f := fun j => (P j).order) hi, hp i⟩)
  exact ⟨Q, hQ⟩

private lemma Reach.mul {f : MvPolynomial (Fin n) K} {r : ℕ} {h : A K n}
    (hh : Reach f r h) (a : A K n) : Reach f r (a * h) := by
  obtain ⟨P, hp⟩ := hh
  refine ⟨.comp (.mul a) P, ?_⟩
  simpa [Produces, DiffOp.evalShift, DiffOp.order, mul_assoc] using
    congrArg (fun z => a * z) hp

private lemma Reach.scale {f : MvPolynomial (Fin n) K} {r : ℕ} {h : A K n}
    {b : Polynomial K} (hh : Reach f r (C b * h)) (a : Polynomial K) :
    Reach f r (C (a * b) * h) := by
  simpa only [map_mul, mul_assoc] using hh.mul (C a)

private lemma Reach.deriv {f : MvPolynomial (Fin n) K} {h : A K n}
    (hh : Reach f 1 h) (i : Fin n) : Reach f 2 (D f i 0 h) := by
  obtain ⟨P, hp⟩ := hh
  rw [Produces, pow_one] at hp
  have he := congrArg (D f i (-(P.order : Polynomial K))) hp
  rw [D_step, D_shift, neg_add_cancel, neg_add_eq_sub] at he
  refine ⟨.comp (.deriv i) P, ?_⟩
  change D f i (1 - (P.order : Polynomial K)) (P.evalShift f 1 1) * liftPoly f ^ 2 =
    D f i 0 h * liftPoly f ^ (1 + P.order)
  rw [pow_succ, pow_one, ← mul_assoc, he, Nat.add_comm 1 P.order, pow_succ, mul_assoc]

private lemma Reach.cancel {f : MvPolynomial (Fin n) K} {h : A K n}
    (hf : liftPoly f ≠ 0) (hh : Reach f 2 (h * liftPoly f)) : Reach f 1 h := by
  obtain ⟨P, hp⟩ := hh
  refine ⟨P, ?_⟩
  unfold Produces at *
  apply mul_right_cancel₀ hf
  simpa only [pow_succ, mul_assoc, mul_right_comm h] using hp

private lemma jacobian {f h : MvPolynomial (Fin n) K} (hh : InJacobianIdeal f h) :
    ∃ P : DiffOp K n, P.order ≤ 1 ∧
      Produces f 1 P (C (Polynomial.X + 1) * liftPoly h) := by
  obtain ⟨g, hg⟩ := hh
  rw [hg]
  simp only [liftPoly, map_sum, map_mul, Finset.mul_sum]
  refine produces_sum Finset.univ _ (fun i _ => ?_)
  refine ⟨.comp (.mul (liftPoly (g i))) (.deriv i), le_rfl, ?_⟩
  simp only [Produces, DiffOp.evalShift, DiffOp.order, pderiv_one, zero_mul,
    mul_one, zero_add, pow_one, liftPoly]
  ring

private lemma smooth (f : MvPolynomial (Fin n) K) (hf : InJacobianIdeal f 1) :
    ∃ P : DiffOp K n, P.order ≤ 1 ∧ SatisfiesBS f P (Polynomial.X + 1) := by
  simpa [Produces, SatisfiesBS, liftPoly] using jacobian hf

private lemma weight_eq (w : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight w m = ∑ i : Fin n, w i * m i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Nat.mul_comm]

private lemma homog_iff {R : Type*} [CommRing R] {w : Fin n → ℕ} {d : ℕ}
    {f : MvPolynomial (Fin n) R} :
    IsWeightedHomog w d f ↔ f.IsWeightedHomogeneous w d := by
  simp only [IsWeightedHomog, IsWeightedHomogeneous, mem_support_iff, weight_eq]

private noncomputable def bsFac (w : Fin n → ℕ) (d ℓ : ℕ) : Polynomial K :=
  Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + ℓ : ℕ) : K) / (d : K))

private lemma euler_lift {w : Fin n → ℕ} {d : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : IsWeightedHomog w d f) :
    ∑ i : Fin n, C (w i : Polynomial K) * (X i * pderiv i (liftPoly f)) =
      C (d : Polynomial K) * liftPoly f := by
  have h : IsWeightedHomog w d (liftPoly f) := by
    intro m hm
    exact hf m (support_map_subset Polynomial.C f hm)
  simpa only [nsmul_eq_mul, map_natCast] using
    (homog_iff.mp h).sum_weight_X_mul_pderiv

private lemma euler_deriv [CharZero K] {w : Fin n → ℕ} {d ℓ : ℕ}
    {f h : MvPolynomial (Fin n) K} (hd : 0 < d)
    (hf : IsWeightedHomog w d f) (hh : IsWeightedHomog w ℓ h) (B : Polynomial K) :
    ∑ i : Fin n, C (w i : Polynomial K) * D f i 0 (C B * liftPoly (X i * h)) =
      C (B * (Polynomial.C (d : K) * bsFac w d ℓ)) * liftPoly h * liftPoly f := by
  have hc : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hb : Polynomial.C (d : K) * bsFac w d ℓ =
      (∑ i : Fin n, (w i : Polynomial K)) + (ℓ : Polynomial K) +
        Polynomial.X * (d : Polynomial K) := by
    rw [bsFac, mul_add, ← map_mul, mul_comm (d : K), div_mul_cancel₀ _ hc]
    simp only [Nat.cast_add, Nat.cast_sum, map_add, map_sum, map_natCast]
    ring
  calc
    _ = (∑ i : Fin n, C (w i : Polynomial K)) * (C B * liftPoly h * liftPoly f) +
        (∑ i : Fin n, C (w i : Polynomial K) * (X i * pderiv i (liftPoly h))) *
          (C B * liftPoly f) +
        (∑ i : Fin n, C (w i : Polynomial K) * (X i * pderiv i (liftPoly f))) *
          (C B * C Polynomial.X * liftPoly h) := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hx : liftPoly (X i * h) = X i * liftPoly h := by simp [liftPoly]
      rw [hx]
      simp only [D, DiffOp.evalShift, Derivation.leibniz, smul_eq_mul, pderiv_C,
        pderiv_X_self, mul_zero, add_zero, mul_one]
      rw [show pderiv i (liftPoly f) = liftPoly (pderiv i f) by simp [liftPoly, pderiv_map]]
      ring
    _ = _ := by
      rw [euler_lift hh, euler_lift hf, hb]
      simp only [map_add, map_sum, map_mul]
      ring

private noncomputable def tailBS (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) (ℓ : ℕ) :
    Polynomial K :=
  ∏ k ∈ W.filter (ℓ ≤ ·), bsFac w d k

private lemma tail_split (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (d : ℕ)
    (W : Finset ℕ) (ℓ : ℕ) (hmem : ℓ ∈ W) :
    ∃ Bgt : Polynomial K,
      (∀ i : Fin n, ∃ R : Polynomial K, R * tailBS w d W (ℓ + w i) = Bgt) ∧
      bsFac w d ℓ * Bgt = tailBS w d W ℓ := by
  refine ⟨∏ k ∈ W.filter (ℓ < ·), bsFac w d k, fun i => ?_, ?_⟩
  · have hs : W.filter (ℓ + w i ≤ ·) ⊆ W.filter (ℓ < ·) := by
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, lt_of_lt_of_le (Nat.lt_add_of_pos_right (hw i)) hk.2⟩
    exact ⟨_, Finset.prod_sdiff hs⟩
  · have he : W.filter (ℓ ≤ ·) = insert ℓ (W.filter (ℓ < ·)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hle⟩
        rcases Nat.eq_or_lt_of_le hle with he | hlt
        · exact Or.inl he.symm
        · exact Or.inr ⟨hk, hlt⟩
      · rintro (rfl | ⟨hk, hlt⟩)
        · exact ⟨hmem, le_rfl⟩
        · exact ⟨hk, hlt.le⟩
    unfold tailBS
    rw [he, Finset.prod_insert (by simp)]

set_option maxHeartbeats 500000 in
private lemma quasi [CharZero K] (hn : 0 < n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (d : ℕ) (hd : 0 < d) (f : MvPolynomial (Fin n) K) (hf : IsWeightedHomog w d f)
    (W : Finset ℕ)
    (hW : ∀ ℓ h, ℓ ∉ W → IsWeightedHomog w ℓ h → InJacobianIdeal f h) :
    ∃ P : DiffOp K n, SatisfiesBS f P (bsPolyOfWeights w d W) := by
  classical
  by_cases hf0 : liftPoly f = 0
  · exact ⟨.deriv ⟨0, hn⟩, by simp [SatisfiesBS, DiffOp.order, hf0]⟩
  have hc : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have step : ∀ m ℓ, m = W.sup id + 1 - ℓ → ∀ h : MvPolynomial (Fin n) K, IsWeightedHomog w ℓ h →
      Reach f 1 (C ((Polynomial.X + 1) * tailBS w d W ℓ) * liftPoly h) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro ℓ hm h hh
      by_cases hmem : ℓ ∈ W
      · obtain ⟨Bgt, hdiv, hB⟩ := tail_split (K := K) w hw d W ℓ hmem
        let B : Polynomial K := (Polynomial.X + 1) * Bgt
        have hle : ℓ ≤ W.sup id := Finset.le_sup (f := id) hmem
        have hterms (i : Fin n) : Reach f 1 (C B * liftPoly (X i * h)) := by
          have hlt : W.sup id + 1 - (ℓ + w i) < m := by
            have := hw i
            omega
          have hxh : IsWeightedHomog w (ℓ + w i) (X i * h) := by
            rw [Nat.add_comm]
            exact homog_iff.mpr ((isWeightedHomogeneous_X K w i).mul (homog_iff.mp hh))
          have hi := ih _ hlt _ rfl _ hxh
          obtain ⟨R, hR⟩ := hdiv i
          have hcoef : R * ((Polynomial.X + 1) * tailBS w d W (ℓ + w i)) = B := by
            dsimp [B]
            rw [← hR]
            ring
          simpa only [hcoef] using hi.scale R
        have hs : Reach f 2 (∑ i : Fin n,
            C (w i : Polynomial K) * D f i 0 (C B * liftPoly (X i * h))) :=
          Reach.sum Finset.univ _ fun i =>
            ((hterms i).deriv i).mul (C (w i : Polynomial K))
        rw [euler_deriv hd hf hh B] at hs
        have hr := (Reach.cancel hf0 hs).scale (Polynomial.C ((d : K)⁻¹))
        have hcoef : Polynomial.C ((d : K)⁻¹) *
              (B * (Polynomial.C (d : K) * bsFac w d ℓ)) =
            (Polynomial.X + 1) * tailBS w d W ℓ := by
          calc
            _ = Polynomial.C ((d : K)⁻¹ * (d : K)) *
                ((Polynomial.X + 1) * (bsFac w d ℓ * Bgt)) := by
              rw [map_mul]
              dsimp [B]
              ring
            _ = _ := by rw [inv_mul_cancel₀ hc, map_one, one_mul, hB]
        simpa only [hcoef] using hr
      · obtain ⟨P, _, hP⟩ := jacobian (hW ℓ h hmem hh)
        have hp : Reach f 1 (C (Polynomial.X + 1) * liftPoly h) := ⟨P, hP⟩
        simpa only [mul_comm (tailBS w d W ℓ)] using hp.scale (tailBS w d W ℓ)
  have hone : IsWeightedHomog w 0 (1 : MvPolynomial (Fin n) K) :=
    homog_iff.mpr (isWeightedHomogeneous_one K w)
  simpa [Reach, Produces, SatisfiesBS, bsPolyOfWeights, tailBS, bsFac, liftPoly] using
    step _ 0 rfl 1 hone

private lemma bp_deriv (c : Fin n → K) (a : Fin n → ℕ) (i : Fin n) :
    pderiv i (brieskornPham c a) =
      C (c i * (a i : K)) * X i ^ (a i - 1) := by
  classical
  simp only [brieskornPham, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_C,
    mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_left_comm, mul_comm, mul_assoc]
  · intro j _ hj
    rw [pderiv_X_of_ne hj, mul_zero, mul_zero, mul_zero]
  · simp

private lemma jac_sum {ι : Type*} (s : Finset ι) {f : MvPolynomial (Fin n) K}
    (h : ι → MvPolynomial (Fin n) K)
    (hh : ∀ j ∈ s, InJacobianIdeal f (h j)) : InJacobianIdeal f (∑ j ∈ s, h j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨g, hg⟩ := hh j (Finset.mem_insert_self _ _)
    obtain ⟨k, hk⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    refine ⟨fun i => g i + k i, ?_⟩
    simp only [Finset.sum_insert hj, add_mul, Finset.sum_add_distrib, ← hg, ← hk]

private lemma bp_jacobian [CharZero K] (c : Fin n → K) (hc : ∀ i, c i ≠ 0)
    (a : Fin n → ℕ) (ha : ∀ i, 2 ≤ a i) (w : Fin n → ℕ) (ℓ : ℕ)
    (h : MvPolynomial (Fin n) K) (hℓ : ℓ ∉ brieskornWeights w a)
    (hh : IsWeightedHomog w ℓ h) : InJacobianIdeal (brieskornPham c a) h := by
  classical
  rw [h.as_sum]
  apply jac_sum
  intro m hm
  obtain ⟨i, hi⟩ : ∃ i, a i - 1 ≤ m i := by
    by_contra hn
    push Not at hn
    apply hℓ
    exact Finset.mem_image.mpr
      ⟨fun i => m i, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (hn i)), hh m hm⟩
  let β := Finsupp.single i (a i - 1)
  let q := monomial (m - β) (coeff m h / (c i * (a i : K)))
  have hb : β ≤ m := Finsupp.single_le_iff.mpr hi
  have hc' : c i * (a i : K) ≠ 0 :=
    mul_ne_zero (hc i) (Nat.cast_ne_zero.mpr (by have := ha i; omega))
  have hq : q * pderiv i (brieskornPham c a) = monomial m (coeff m h) := by
    rw [bp_deriv, X_pow_eq_monomial, C_mul_monomial, mul_one]
    dsimp [q, β]
    rw [monomial_mul, tsub_add_cancel_of_le hb, div_mul_cancel₀ _ hc']
  refine ⟨fun j => if j = i then q else 0, ?_⟩
  rw [Finset.sum_eq_single i]
  · simpa only [if_true] using hq.symm
  · intro j _ hj
    simp [hj]
  · simp

private lemma bp [CharZero K] (hn : 0 < n) (c : Fin n → K) (hc : ∀ i, c i ≠ 0)
    (a : Fin n → ℕ) (ha : ∀ i, 2 ≤ a i) :
    let d := ∏ i : Fin n, a i
    let w : Fin n → ℕ := fun i => d / a i
    ∃ P : DiffOp K n,
      SatisfiesBS (brieskornPham c a) P (bsPolyOfWeights w d (brieskornWeights w a)) := by
  classical
  dsimp only
  let d := ∏ i : Fin n, a i
  let w : Fin n → ℕ := fun i => d / a i
  have hd : 0 < d := Finset.prod_pos fun i _ => by have := ha i; omega
  have ha' (i : Fin n) : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have hw (i : Fin n) : 0 < w i :=
    Nat.div_pos (Nat.le_of_dvd hd (ha' i)) (by have := ha i; omega)
  have hwa (i : Fin n) : w i * a i = d := Nat.div_mul_cancel (ha' i)
  have hf : IsWeightedHomog w d (brieskornPham c a) := by
    apply homog_iff.mpr
    apply IsWeightedHomogeneous.sum
    intro i _
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
    apply isWeightedHomogeneous_monomial
    rw [Finsupp.weight_single, nsmul_eq_mul, Nat.mul_comm]
    exact hwa i
  exact quasi hn w hw d hd _ hf _ (bp_jacobian c hc a ha w)

end OMA.S_mo_319797.Aux

open OMA.S_mo_319797.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_319797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ n f
    exact ⟨shift f, commute f⟩
  · intro K _ _ n
    exact quasi
  · intro K _ _ n
    exact bp
  · intro K _ _ n
    exact smooth
