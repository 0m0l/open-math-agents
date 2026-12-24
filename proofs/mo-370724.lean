import OMAStatements.S_mo_370724
import Mathlib

namespace OMA_P_370724

open OMA.S_mo_370724 Polynomial Finset

section PolyHelpers

noncomputable abbrev pck (k : Type) [CommRing k] (m : ℕ) : k →+* Polynomial (PolyS k m) :=
  Polynomial.C.comp MvPolynomial.C

noncomputable abbrev truncMk (k : Type) [CommRing k] (r m : ℕ) :
    Polynomial (PolyS k m) →+* truncRing k r m :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ (r + 1)} : Set (Polynomial (PolyS k m))))

lemma normHom_C {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) (s : PolyS k m) :
    OMA.S_mo_370724.normHom k r m c (MvPolynomial.C s) = (fun _ => C s, C s) := by
  simp [OMA.S_mo_370724.normHom]; rfl

lemma normHom_X0 {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) :
    OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 0) =
      (fun i => C (MvPolynomial.C (c i)) * X, X) := by
  simp [OMA.S_mo_370724.normHom]

lemma normHom_X1 {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) :
    OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1) = (fun _ => X, 1) := by
  simp [OMA.S_mo_370724.normHom]

lemma ev0Hom_C {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) (s : PolyS k m) :
    ev0Hom k r m c (MvPolynomial.C s) = fun _ => truncMk k r m (C s) := by
  simp [ev0Hom]; rfl

lemma ev0Hom_X0 {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) :
    ev0Hom k r m c (MvPolynomial.X 0) =
      fun i => truncMk k r m (C (MvPolynomial.C (c i)) * X) := by
  simp [ev0Hom]

lemma ev0Hom_X1 {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) :
    ev0Hom k r m c (MvPolynomial.X 1) = fun _ => truncMk k r m X := by
  simp [ev0Hom]

lemma truncMk_X_pow_eq_zero {k : Type} [CommRing k] (r m : ℕ) :
    (truncMk k r m X) ^ (r + 1) = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

lemma trunc_zero_mul {k : Type} [CommRing k] {r m : ℕ} (a : truncRing k r m) :
    (0 : truncRing k r m) * a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change truncMk k r m 0 * truncMk k r m p = truncMk k r m 0
  rw [← map_mul, zero_mul]

lemma trunc_mul_zero {k : Type} [CommRing k] {r m : ℕ} (a : truncRing k r m) :
    a * (0 : truncRing k r m) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change truncMk k r m p * truncMk k r m 0 = truncMk k r m 0
  rw [← map_mul, mul_zero]

lemma isUnit_natCast_of_char {k : Type} [Field k] {r j : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    IsUnit (j : k) := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro hj0
  have hdvd : ringChar k ∣ j := (CharP.cast_eq_zero_iff k (ringChar k) j).mp hj0
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd; omega
  · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

lemma isUnit_factorial_of_char {k : Type} [Field k] {r j : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) (hjr : j ≤ r) :
    IsUnit (j.factorial : k) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (isUnit_natCast_of_char hchar (by omega) hjr).mul (ih (by omega))

lemma dvd_sub_of_eval_zero {R : Type} [CommRing R] {a : R} {p : Polynomial R}
    (hp : p.eval a = 0) : (X - C a) ∣ p :=
  Polynomial.dvd_iff_isRoot.mpr hp

lemma dvd_prod_linear {k : Type} [Field k] {m t : ℕ} {c : Fin t → k}
    (hc : Function.Injective c) {s : Finset (Fin t)} {p : Polynomial (PolyS k m)}
    (hp : ∀ i ∈ s, p.eval (MvPolynomial.C (c i)) = 0) :
    (∏ i ∈ s, (X - C (MvPolynomial.C (c i)))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hps : (∏ i ∈ s, (X - C (MvPolynomial.C (c i)))) ∣ p :=
      ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    rcases hps with ⟨q, rfl⟩
    have hq0 : ((∏ i ∈ s, (X - C (MvPolynomial.C (c i)))) * q).eval (MvPolynomial.C (c a)) = 0 :=
      hp a (Finset.mem_insert_self a s)
    simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C] at hq0
    have hprod_unit : IsUnit (∏ i ∈ s, (MvPolynomial.C (c a) - MvPolynomial.C (c i) : PolyS k m)) :=
      Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => by
        have hne : c a - c i ≠ 0 := sub_ne_zero.mpr fun h => ha (hc h ▸ hi)
        rw [← map_sub]
        exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    have hqa : q.eval (MvPolynomial.C (c a)) = 0 := by
      rcases hprod_unit with ⟨u, hu⟩
      calc q.eval (MvPolynomial.C (c a))
          = 1 * q.eval (MvPolynomial.C (c a)) := (one_mul _).symm
        _ = ((↑u⁻¹ : PolyS k m) * (↑u : PolyS k m)) * q.eval (MvPolynomial.C (c a)) := by
            rw [Units.inv_mul]
        _ = (↑u⁻¹ : PolyS k m) * ((↑u : PolyS k m) * q.eval (MvPolynomial.C (c a))) :=
            mul_assoc _ _ _
        _ = (↑u⁻¹ : PolyS k m) * 0 := by rw [hu, hq0]
        _ = 0 := mul_zero _
    rcases dvd_sub_of_eval_zero hqa with ⟨q', rfl⟩
    exact ⟨q', by ring⟩

lemma dvd_X_sub_one_mul_X_pow {R : Type} [CommRing R] {n : ℕ} {p : Polynomial R}
    (h1 : (X - 1) ∣ p) (h2 : X ^ n ∣ p) : (X - 1) * X ^ n ∣ p := by
  have hbez : (X - 1 : Polynomial R) * (- ∑ j ∈ Finset.range n, X ^ j) + X ^ n = 1 := by
    have hgeom : (X - 1 : Polynomial R) * ∑ j ∈ Finset.range n, X ^ j = X ^ n - 1 := by
      simpa [mul_comm] using geom_sum_mul (X : Polynomial R) n
    rw [mul_neg, hgeom]; ring
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q2 * (- ∑ j ∈ Finset.range n, X ^ j) + q1, ?_⟩
  calc p = p * ((X - 1) * (- ∑ j ∈ Finset.range n, X ^ j) + X ^ n) := by rw [hbez, mul_one]
    _ = p * ((X - 1) * (- ∑ j ∈ Finset.range n, X ^ j)) + p * X ^ n := by rw [mul_add]
    _ = (X ^ n * q2) * ((X - 1) * (- ∑ j ∈ Finset.range n, X ^ j)) +
          ((X - 1) * q1) * X ^ n := by
        exact congrArg₂ (· + ·) (congrArg (· * _) hq2) (congrArg (· * _) hq1)
    _ = (X - 1) * X ^ n * (q2 * (- ∑ j ∈ Finset.range n, X ^ j) + q1) := by ring

noncomputable def lagrangeK {k : Type} [Field k] {m d : ℕ}
    (c : Fin (d + 1) → k) (v : Fin (d + 1) → PolyS k m) : Polynomial (PolyS k m) :=
  ∑ i : Fin (d + 1),
    C (v i * MvPolynomial.C (∏ j ∈ Finset.univ.erase i, (c i - c j))⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (X - C (MvPolynomial.C (c j)))

lemma lagrangeK_eval {k : Type} [Field k] {m d : ℕ}
    {c : Fin (d + 1) → k} (hc : Function.Injective c)
    (v : Fin (d + 1) → PolyS k m) (i : Fin (d + 1)) :
    (lagrangeK c v).eval (MvPolynomial.C (c i)) = v i := by
  unfold lagrangeK
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · have hprod_ne : (∏ j ∈ Finset.univ.erase i, (c i - c j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hc h).symm
    have hpe : (∏ j ∈ Finset.univ.erase i, (MvPolynomial.C (c i) - MvPolynomial.C (c j) : PolyS k m)) =
        MvPolynomial.C (∏ j ∈ Finset.univ.erase i, (c i - c j)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun j _ => (map_sub ..).symm
    rw [hpe, mul_assoc, ← map_mul, inv_mul_cancel₀ hprod_ne, map_one, mul_one]
  · intro j _ hji
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
    have hz : (∏ l ∈ Finset.univ.erase j, (MvPolynomial.C (c i) - MvPolynomial.C (c l) : PolyS k m)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hz, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma lagrangeK_natDegree_le {k : Type} [Field k] {m d : ℕ}
    (c : Fin (d + 1) → k) (v : Fin (d + 1) → PolyS k m) :
    (lagrangeK c v).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (C _ * ∏ j ∈ Finset.univ.erase i, (X - C (MvPolynomial.C (c j)))).natDegree
      ≤ (∏ j ∈ Finset.univ.erase i, (X - C (MvPolynomial.C (c j)))).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, (X - C (MvPolynomial.C (c j) : PolyS k m)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun j => (X - C (MvPolynomial.C (c j) : PolyS k m)).natDegree)
          fun j _ => by
            calc (X - C (MvPolynomial.C (c j) : PolyS k m)).natDegree
                ≤ max X.natDegree (C (MvPolynomial.C (c j) : PolyS k m)).natDegree :=
                  Polynomial.natDegree_sub_le _ _
              _ ≤ 1 := by simp
    _ = d := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

lemma poly_eq_zero_of_eval_injective {k : Type} [Field k] {m d : ℕ}
    {c : Fin (d + 1) → k} (hc : Function.Injective c)
    {p : Polynomial (PolyS k m)} (hdeg : p.natDegree ≤ d)
    (heval : ∀ i : Fin (d + 1), p.eval (MvPolynomial.C (c i)) = 0) : p = 0 := by
  classical
  ext n α
  let q : Polynomial k := ∑ j ∈ Finset.range (d + 1), C (MvPolynomial.coeff α (p.coeff j)) * X ^ j
  have hq_deg : q.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => by
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j).trans hj')
  have hq_eval : ∀ i : Fin (d + 1), q.eval (c i) = 0 := fun i => by
    have hpe : p.eval (MvPolynomial.C (c i)) =
        ∑ j ∈ Finset.range (d + 1), p.coeff j * MvPolynomial.C (c i ^ j) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      refine Finset.sum_congr rfl fun j _ => by rw [map_pow]
    have hce := congr_arg (MvPolynomial.coeff α) (hpe.symm.trans (heval i))
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hce
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    convert hce using 2 with j _
    rw [mul_comm (p.coeff j), MvPolynomial.coeff_C_mul, mul_comm]
  have hq0 : q = 0 := by
    by_contra hne
    have hcard : (Finset.univ.image c).card ≤ q.roots.card := by
      refine Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image c).nodup).mpr fun a ha => ?_)
      rcases Finset.mem_image.mp (Finset.mem_def.mpr ha) with ⟨i, _, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hq_eval i
    have hroots : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
    have himg : (Finset.univ.image c).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hn : n ≤ d
  · have hcn := congr_arg (fun f : Polynomial k => f.coeff n) hq0
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      coeff_zero] at hcn
    rw [Finset.sum_eq_single n] at hcn
    · simpa using hcn
    · intro j _ hjn; simp [hjn.symm]
    · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn'
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

noncomputable def homogSlice {k : Type} [CommRing k] {m : ℕ}
    (F : MvPolynomial (Fin 2) (PolyS k m)) (d : ℕ) : Polynomial (PolyS k m) :=
  ∑ e ∈ F.support.filter (fun e => e 0 + e 1 = d), C (F.coeff e) * X ^ (e 0)

lemma homogSlice_natDegree_le {k : Type} [CommRing k] {m : ℕ}
    (F : MvPolynomial (Fin 2) (PolyS k m)) (d : ℕ) :
    (homogSlice F d).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => by
    have hsum : e 0 + e 1 = d := (Finset.mem_filter.mp he).2
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (by omega))

lemma normHom_fst_coeff {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (F : MvPolynomial (Fin 2) (PolyS k m)) (i : Fin (r + 2)) (d : ℕ) :
    ((OMA.S_mo_370724.normHom k r m c F).1 i).coeff d =
      (homogSlice F d).eval (MvPolynomial.C (c i)) := by
  have hcomp : ∀ G : MvPolynomial (Fin 2) (PolyS k m),
      (OMA.S_mo_370724.normHom k r m c G).1 i =
        ∑ e ∈ G.support, C (G.coeff e * MvPolynomial.C (c i ^ (e 0))) * X ^ (e 0 + e 1) := by
    intro G
    let evi : NormRing k r m →+* Polynomial (PolyS k m) :=
      { toFun := fun b => b.1 i
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h1 : evi.comp (OMA.S_mo_370724.normHom k r m c) =
        MvPolynomial.eval₂Hom Polynomial.C ![C (MvPolynomial.C (c i)) * X, X] := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [evi, normHom_C]
      · intro j; fin_cases j <;> simp [evi, normHom_X0, normHom_X1]
    have hG := congr_fun (congr_arg DFunLike.coe h1) G
    change (OMA.S_mo_370724.normHom k r m c G).1 i = _ at hG
    rw [hG]
    conv_lhs => rw [MvPolynomial.as_sum G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro _; simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, map_pow, map_mul]
    ring
  rw [hcomp F, finsetSum_coeff, homogSlice, eval_finsetSum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun e => e 0 + e 1 = d)]
  have hzero : ∑ e ∈ F.support.filter (fun e => ¬ e 0 + e 1 = d),
      (C (F.coeff e * MvPolynomial.C (c i ^ (e 0))) * X ^ (e 0 + e 1)).coeff d = 0 :=
    Finset.sum_eq_zero fun e he => by
      have hne : e 0 + e 1 ≠ d := (Finset.mem_filter.mp he).2
      rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun e he => ?_
  have heq : e 0 + e 1 = d := (Finset.mem_filter.mp he).2
  rw [coeff_C_mul, coeff_X_pow, if_pos heq.symm, mul_one, eval_mul, eval_C, eval_pow, eval_X, map_pow]

lemma normHom_snd_eval {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (F : MvPolynomial (Fin 2) (PolyS k m)) (i : Fin (r + 2)) :
    (OMA.S_mo_370724.normHom k r m c F).2.eval (MvPolynomial.C (c i)) =
      ((OMA.S_mo_370724.normHom k r m c F).1 i).eval 1 := by
  let evL : NormRing k r m →+* PolyS k m :=
    { toFun := fun b => b.2.eval (MvPolynomial.C (c i))
      map_one' := by simp
      map_mul' := fun _ _ => by simp
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  let evR : NormRing k r m →+* PolyS k m :=
    { toFun := fun b => (b.1 i).eval 1
      map_one' := by simp
      map_mul' := fun _ _ => by simp
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have heq : evL.comp (OMA.S_mo_370724.normHom k r m c) =
      evR.comp (OMA.S_mo_370724.normHom k r m c) := by
    apply MvPolynomial.ringHom_ext
    · intro s; change ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.C s)).2).eval _ =
        ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.C s)).1 i).eval 1
      rw [normHom_C]; simp
    · intro j; fin_cases j
      · change ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 0)).2).eval _ =
          ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 0)).1 i).eval 1
        rw [normHom_X0]; simp
      · change ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1)).2).eval _ =
          ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1)).1 i).eval 1
        rw [normHom_X1]; simp
  exact congr_fun (congr_arg DFunLike.coe heq) F

lemma normHom_snd_of_x {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (p : Polynomial (PolyS k m)) :
    (OMA.S_mo_370724.normHom k r m c (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p)).2 = p := by
  let ev2 : NormRing k r m →+* Polynomial (PolyS k m) :=
    { toFun := fun b => b.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcomp : (ev2.comp (OMA.S_mo_370724.normHom k r m c)).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, ev2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_C]
    · simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, ev2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_X0]
  exact congr_fun (congr_arg DFunLike.coe hcomp) p

lemma normHom_fst_of_y {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (q : Polynomial (PolyS k m)) (i : Fin (r + 2)) :
    (OMA.S_mo_370724.normHom k r m c (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) q)).1 i = q := by
  let evi : NormRing k r m →+* Polynomial (PolyS k m) :=
    { toFun := fun b => b.1 i
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcomp : (evi.comp (OMA.S_mo_370724.normHom k r m c)).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, evi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_C]
    · simp only [RingHom.comp_apply, RingHom.id_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, evi, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_X1]
  exact congr_fun (congr_arg DFunLike.coe hcomp) q

lemma normHom_snd_of_y {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (q : Polynomial (PolyS k m)) :
    (OMA.S_mo_370724.normHom k r m c (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) q)).2 =
      C (q.eval 1) := by
  let ev2 : NormRing k r m →+* Polynomial (PolyS k m) :=
    { toFun := fun b => b.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hcomp : (ev2.comp (OMA.S_mo_370724.normHom k r m c)).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) =
      Polynomial.C.comp (Polynomial.evalRingHom 1) := by
    apply Polynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, ev2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_C,
        Polynomial.coe_evalRingHom, eval_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, ev2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, normHom_X1,
        Polynomial.coe_evalRingHom, eval_X, map_one]
  exact congr_fun (congr_arg DFunLike.coe hcomp) q

end PolyHelpers

section Conductor

lemma conductor_iff {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (b : NormRing k r m) :
    b ∈ conductor k r m c ↔
      (∀ i : Fin (r + 2), (X - 1) * X ^ (r + 1) ∣ b.1 i) ∧
      (∏ i : Fin (r + 2), (X - C (MvPolynomial.C (c i)))) ∣ b.2 := by
  constructor
  · intro hb
    constructor
    · intro i
      let ei : NormRing k r m := (fun j => if j = i then 1 else 0, 0)
      rcases hb ei with ⟨F, hF⟩
      have hFi : (OMA.S_mo_370724.normHom k r m c F).1 i = b.1 i := by
        simpa [ei] using congr_fun (congr_arg Prod.fst hF) i
      have hFj : ∀ j : Fin (r + 2), j ≠ i → (OMA.S_mo_370724.normHom k r m c F).1 j = 0 :=
        fun j hji => by simpa [ei, hji] using congr_fun (congr_arg Prod.fst hF) j
      have hF2 : (OMA.S_mo_370724.normHom k r m c F).2 = 0 := by
        simpa [ei] using congr_arg Prod.snd hF
      have hdvd1 : (X - 1) ∣ b.1 i := by
        apply dvd_sub_of_eval_zero
        rw [← hFi, ← normHom_snd_eval c F i, hF2, eval_zero]
      have hdvd2 : X ^ (r + 1) ∣ b.1 i := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [← hFi, normHom_fst_coeff c F i d]
        let e_emb : Fin (r + 1) ↪ Fin (r + 2) := (Fin.succAboveOrderEmb i).toEmbedding
        have hzero : homogSlice F d = 0 := by
          refine poly_eq_zero_of_eval_injective (c := c ∘ e_emb) (hc.comp e_emb.injective)
            (le_trans (homogSlice_natDegree_le F d) (Nat.lt_succ_iff.mp hd)) fun t => ?_
          have hne : e_emb t ≠ i := Fin.succAbove_ne i t
          have := congr_arg (fun p : Polynomial (PolyS k m) => p.coeff d) (hFj (e_emb t) hne)
          rwa [normHom_fst_coeff c F (e_emb t) d, coeff_zero] at this
        rw [hzero, eval_zero]
      exact dvd_X_sub_one_mul_X_pow hdvd1 hdvd2
    · let elast : NormRing k r m := (0, 1)
      rcases hb elast with ⟨F, hF⟩
      have hF2 : (OMA.S_mo_370724.normHom k r m c F).2 = b.2 := by
        simpa [elast] using congr_arg Prod.snd hF
      have hFi : ∀ i : Fin (r + 2), (OMA.S_mo_370724.normHom k r m c F).1 i = 0 := fun i => by
        simpa [elast] using congr_fun (congr_arg Prod.fst hF) i
      refine dvd_prod_linear hc fun i _ => ?_
      rw [← hF2, normHom_snd_eval c F i, hFi i, eval_zero]
  · rintro ⟨h1, h2⟩ b'
    have hmul1 : ∀ i : Fin (r + 2), (X - 1) * X ^ (r + 1) ∣ (b * b').1 i := fun i =>
      dvd_mul_of_dvd_left (h1 i) (b'.1 i)
    have hmul2 : (∏ i : Fin (r + 2), (X - C (MvPolynomial.C (c i)))) ∣ (b * b').2 :=
      dvd_mul_of_dvd_left h2 b'.2
    choose q1 hq1 using hmul1
    rcases hmul2 with ⟨q2, hq2⟩
    let Fi : Fin (r + 2) → MvPolynomial (Fin 2) (PolyS k m) := fun i =>
      let αi : k := ∏ j ∈ Finset.univ.erase i, (c i - c j)
      MvPolynomial.C (MvPolynomial.C αi⁻¹) *
        (MvPolynomial.X 1 - 1) *
        (∏ j ∈ Finset.univ.erase i,
          (MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C (c j)) * MvPolynomial.X 1)) *
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (q1 i)
    let Flast : MvPolynomial (Fin 2) (PolyS k m) :=
      (∏ i : Fin (r + 2),
        (MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C (c i)) * MvPolynomial.X 1)) *
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q2
    refine ⟨(∑ i : Fin (r + 2), Fi i) + Flast, ?_⟩
    apply Prod.ext
    · funext l
      simp only [map_add, map_sum, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
      have hFlast_l : (OMA.S_mo_370724.normHom k r m c Flast).1 l = 0 := by
        simp only [Flast, map_mul, map_prod, Prod.fst_mul, Prod.fst_prod, Pi.mul_apply,
          Finset.prod_apply]
        have hz : (∏ i : Fin (r + 2), (OMA.S_mo_370724.normHom k r m c
            (MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C (c i)) * MvPolynomial.X 1)).1 l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l) (by
            simp only [map_sub, map_mul, normHom_X0, normHom_C, normHom_X1,
              Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, sub_self])
        rw [hz, zero_mul]
      rw [hFlast_l, add_zero, Finset.sum_eq_single l]
      · simp only [Fi, map_mul, map_prod, Prod.fst_mul, Prod.fst_prod, Pi.mul_apply,
          Finset.prod_apply, normHom_fst_of_y, map_sub, map_one, Prod.fst_sub, Pi.sub_apply,
          normHom_X1, normHom_X0, normHom_C]
        have hα_ne : (∏ j ∈ Finset.univ.erase l, (c l - c j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj =>
            sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hc h).symm
        have hprod_eq : (∏ j ∈ Finset.univ.erase l,
            (C (MvPolynomial.C (c l) : PolyS k m) * X - C (MvPolynomial.C (c j) : PolyS k m) * X)) =
            C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j)) : PolyS k m) * X ^ (r + 1) := by
          calc _ = ∏ j ∈ Finset.univ.erase l, (C (MvPolynomial.C (c l - c j)) * X) :=
              Finset.prod_congr rfl fun j _ => by simp only [map_sub]; ring
            _ = (∏ j ∈ Finset.univ.erase l, C (MvPolynomial.C (c l - c j))) *
                  ∏ _j ∈ Finset.univ.erase l, (X : Polynomial (PolyS k m)) :=
                Finset.prod_mul_distrib
            _ = C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j))) * X ^ (r + 1) := by
                rw [← map_prod, ← map_prod, Finset.prod_const,
                  Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin]
                rfl
        have hprod_eq' : (∏ j ∈ Finset.univ.erase l,
            (C (MvPolynomial.C (c l) : PolyS k m) * X - C (MvPolynomial.C (c j) : PolyS k m) * X)) =
            C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j)) : PolyS k m) * X ^ (r + 1) := hprod_eq
        rw [hprod_eq']
        change _ = (b * b').1 l
        rw [hq1 l]
        calc C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j))⁻¹) * (X - 1) *
              (C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j))) * X ^ (r + 1)) * q1 l
            = (C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j))⁻¹) *
                C (MvPolynomial.C (∏ j ∈ Finset.univ.erase l, (c l - c j)))) *
              ((X - 1) * X ^ (r + 1) * q1 l) := by ring
          _ = (X - 1) * X ^ (r + 1) * q1 l := by
              rw [← map_mul, ← map_mul, inv_mul_cancel₀ hα_ne, map_one, map_one, one_mul]
      · intro i _ hil
        simp only [Fi, map_mul, map_prod, Prod.fst_mul, Prod.fst_prod, Pi.mul_apply,
          Finset.prod_apply]
        have hmem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
        have hz : (∏ j ∈ Finset.univ.erase i, (OMA.S_mo_370724.normHom k r m c
            (MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C (c j)) * MvPolynomial.X 1)).1 l) = 0 :=
          Finset.prod_eq_zero hmem (by
            simp only [map_sub, map_mul, normHom_X0, normHom_C, normHom_X1,
              Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, sub_self])
        rw [hz, mul_zero, zero_mul]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · simp only [map_add, map_sum, Prod.snd_add, Prod.snd_sum]
      have hFi_snd : ∑ i : Fin (r + 2), (OMA.S_mo_370724.normHom k r m c (Fi i)).2 = 0 :=
        Finset.sum_eq_zero fun i _ => by
          simp only [Fi, map_mul, map_sub, map_one, Prod.snd_mul, Prod.snd_sub, Prod.snd_one,
            normHom_X1, sub_self, mul_zero, zero_mul]
      rw [hFi_snd, zero_add]
      simp only [Flast, map_mul, map_prod, Prod.snd_mul, Prod.snd_prod, normHom_snd_of_x,
        map_sub, Prod.snd_sub, normHom_X0, normHom_C, normHom_X1, mul_one]
      exact hq2.symm

end Conductor

section QuotientRings

abbrev Bnodes (k : Type) [CommRing k] (r m : ℕ) :=
  Fin (r + 2) → PolyS k m × PolyS k m

noncomputable def projB (k : Type) [Field k] (r m : ℕ) (c : Fin (r + 2) → k) :
    NormRing k r m →+* b0Ring k r m × Bnodes k r m where
  toFun b :=
    (fun i => truncMk k r m (b.1 i),
     fun i => ((b.1 i).eval 1, b.2.eval (MvPolynomial.C (c i))))
  map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => by simp)
  map_mul' a b := Prod.ext
    (funext fun i => map_mul (truncMk k r m) (a.1 i) (b.1 i))
    (funext fun i => by simp)
  map_zero' := Prod.ext (funext fun _ => map_zero _) (funext fun _ => by simp)
  map_add' a b := Prod.ext
    (funext fun i => map_add (truncMk k r m) (a.1 i) (b.1 i))
    (funext fun i => by simp)

lemma projB_eq_zero_iff {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (b : NormRing k r m) :
    projB k r m c b = 0 ↔ b ∈ conductor k r m c := by
  rw [conductor_iff hc]
  constructor
  · intro hb
    have h1 := congr_arg Prod.fst hb
    have h2 := congr_arg Prod.snd hb
    constructor
    · intro i
      have hti : truncMk k r m (b.1 i) = 0 := congr_fun h1 i
      have hpow : X ^ (r + 1) ∣ b.1 i :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hti)
      have hev1 : (b.1 i).eval 1 = 0 := congr_arg Prod.fst (congr_fun h2 i)
      exact dvd_X_sub_one_mul_X_pow (dvd_sub_of_eval_zero hev1) hpow
    · refine dvd_prod_linear hc fun i _ => congr_arg Prod.snd (congr_fun h2 i)
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · funext i
      rcases h1 i with ⟨q, hq⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton, hq]
      exact ⟨(X - 1) * q, by ring⟩
    · funext i
      apply Prod.ext
      · rcases h1 i with ⟨q, hq⟩; simp [projB, hq]
      · rcases h2 with ⟨q, hq⟩
        change b.2.eval (MvPolynomial.C (c i)) = 0
        rw [hq, eval_mul, eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul]

lemma projB_surjective {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) :
    Function.Surjective (projB k r m c) := by
  rintro ⟨x, y⟩
  choose rep hrep using fun i => Ideal.Quotient.mk_surjective (x i)
  let b1 : Fin (r + 2) → Polynomial (PolyS k m) := fun i =>
    C (y i).1 * X ^ (r + 1) + (1 - X ^ (r + 1)) * rep i
  let b2 : Polynomial (PolyS k m) := lagrangeK c (fun i => (y i).2)
  refine ⟨(b1, b2), ?_⟩
  apply Prod.ext
  · funext i
    have hX0 : truncMk k r m (X ^ (r + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, b1]
    rw [map_add, map_mul, hX0, trunc_mul_zero, zero_add,
      map_mul, map_sub, map_one, hX0, sub_zero,
      show (1 : truncRing k r m) * truncMk k r m (rep i) = truncMk k r m (rep i) by
        rw [← map_one (truncMk k r m), ← map_mul, one_mul],
      hrep i]
  · funext i
    apply Prod.ext
    · dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp [b1]
    · dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      exact lagrangeK_eval hc (fun j => (y j).2) i

noncomputable def condQuotEquiv {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) :
    (NormRing k r m ⧸ conductor k r m c) ≃+* b0Ring k r m × Bnodes k r m :=
  let φ : (NormRing k r m ⧸ conductor k r m c) →+* b0Ring k r m × Bnodes k r m :=
    { toFun := Quotient.lift (projB k r m c) fun a b hab => by
        have hmem : a - b ∈ conductor k r m c := Ideal.Quotient.eq.mp (Quotient.sound hab)
        have h0 : projB k r m c (a - b) = 0 := (projB_eq_zero_iff hc (a - b)).mpr hmem
        exact sub_eq_zero.mp (by rwa [map_sub] at h0)
      map_one' := map_one (projB k r m c)
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_mul (projB k r m c) a b
      map_zero' := map_zero (projB k r m c)
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add (projB k r m c) a b }
  RingEquiv.ofBijective φ
    ⟨fun x y hxy => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change projB k r m c a = projB k r m c b at hxy
      have h0 : projB k r m c (a - b) = 0 := by rw [map_sub, hxy, sub_self]
      exact Ideal.Quotient.eq.mpr ((projB_eq_zero_iff hc (a - b)).mp h0),
     fun z => by
      obtain ⟨b, hb⟩ := projB_surjective hc z
      exact ⟨Ideal.Quotient.mk _ b, hb⟩⟩

lemma projB_fst_normHom {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (F : MvPolynomial (Fin 2) (PolyS k m)) :
    (projB k r m c (OMA.S_mo_370724.normHom k r m c F)).1 = ev0Hom k r m c F := by
  let p1 : b0Ring k r m × Bnodes k r m →+* b0Ring k r m := RingHom.fst (b0Ring k r m) (Bnodes k r m)
  have h : (p1.comp (projB k r m c)).comp (OMA.S_mo_370724.normHom k r m c) = ev0Hom k r m c := by
    refine MvPolynomial.ringHom_ext (R := PolyS k m) (σ := Fin 2) (A := b0Ring k r m) (fun s => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, p1, RingHom.coe_fst, projB, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, normHom_C, ev0Hom_C]
    · fin_cases j
      · simp only [RingHom.comp_apply, p1, RingHom.coe_fst, projB, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Fin.isValue, Fin.zero_eta, normHom_X0, ev0Hom_X0]
      · simp only [RingHom.comp_apply, p1, RingHom.coe_fst, projB, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, Fin.isValue, Fin.mk_one, normHom_X1, ev0Hom_X1]
  exact congr_fun (congr_arg DFunLike.coe h) F

lemma projB_mem_curve_iff {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (z : b0Ring k r m × Bnodes k r m) :
    (∃ a ∈ curveRing k r m c, projB k r m c a = z) ↔
      z.1 ∈ a0Ring k r m c ∧ ∀ i : Fin (r + 2), (z.2 i).1 = (z.2 i).2 := by
  constructor
  · rintro ⟨a, ⟨F, rfl⟩, hproj⟩
    refine ⟨⟨F, (projB_fst_normHom c F).symm.trans (congr_arg Prod.fst hproj)⟩, fun i => ?_⟩
    have hi := congr_fun (congr_arg Prod.snd hproj) i
    rw [← hi]
    dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact (normHom_snd_eval c F i).symm
  · rintro ⟨⟨F, hF⟩, hdiag⟩
    let diff : Fin (r + 2) → PolyS k m := fun i =>
      (z.2 i).2 - (OMA.S_mo_370724.normHom k r m c F).2.eval (MvPolynomial.C (c i))
    let L : MvPolynomial (Fin 2) (PolyS k m) :=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (lagrangeK c diff)
    let G : MvPolynomial (Fin 2) (PolyS k m) := F + MvPolynomial.X 1 ^ (r + 1) * L
    refine ⟨OMA.S_mo_370724.normHom k r m c G, ⟨G, rfl⟩, ?_⟩
    apply Prod.ext
    · rw [projB_fst_normHom c G]
      have hG0 : ev0Hom k r m c G = ev0Hom k r m c F := by
        funext i
        have hX0 : (ev0Hom k r m c (MvPolynomial.X 1)) i ^ (r + 1) = 0 := by
          rw [ev0Hom_X1]; exact truncMk_X_pow_eq_zero r m
        rw [show ev0Hom k r m c G i = ev0Hom k r m c F i +
          (ev0Hom k r m c (MvPolynomial.X 1) i) ^ (r + 1) * ev0Hom k r m c L i by
          simp only [G, map_add, map_mul, map_pow, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]]
        rw [hX0, trunc_zero_mul, add_zero]
      rw [hG0, hF]
    · funext i
      have hG2 : (OMA.S_mo_370724.normHom k r m c G).2.eval (MvPolynomial.C (c i)) = (z.2 i).2 := by
        have hX1 : (OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1)).2 = 1 := by
          rw [normHom_X1]
        have hL2 : (OMA.S_mo_370724.normHom k r m c L).2 = lagrangeK c diff :=
          normHom_snd_of_x c (lagrangeK c diff)
        have hG_snd : (OMA.S_mo_370724.normHom k r m c G).2 =
            (OMA.S_mo_370724.normHom k r m c F).2 + lagrangeK c diff := by
          have hs : (OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1 ^ (r + 1))).2 = 1 := by
            let ev2 : NormRing k r m →+* Polynomial (PolyS k m) :=
              { toFun := fun b => b.2
                map_one' := rfl
                map_mul' := fun _ _ => rfl
                map_zero' := rfl
                map_add' := fun _ _ => rfl }
            have hp := map_pow (ev2.comp (OMA.S_mo_370724.normHom k r m c)) (MvPolynomial.X 1) (r + 1)
            simp only [RingHom.comp_apply, ev2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              hX1, one_pow] at hp
            exact hp
          simp only [G, map_add, map_mul, Prod.snd_add, Prod.snd_mul, hs, one_mul, hL2]
        rw [hG_snd, eval_add, lagrangeK_eval hc diff i]
        dsimp [diff]; ring
      apply Prod.ext
      · dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [← normHom_snd_eval c G i, hG2, hdiag i]
      · dsimp only [projB, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        exact hG2

end QuotientRings

section UnitsAndTrunc

lemma polyS_isUnit_iff {k : Type} [Field k] {m : ℕ} (s : PolyS k m) :
    IsUnit s ↔ ∃ u : kˣ, s = MvPolynomial.C u.val := by
  constructor
  · intro hs
    rcases hs with ⟨u, hu⟩
    have hdeg0 : ∀ (p q : PolyS k m), p * q = 1 → p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      intro p q hpq
      have htotal : p.totalDegree + q.totalDegree = 0 := by
        have hp0 : p ≠ 0 := fun h => by simp [h] at hpq
        have hq0 : q ≠ 0 := fun h => by simp [h] at hpq
        have h1 := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
        rw [hpq, MvPolynomial.totalDegree_one] at h1
        exact h1.symm
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    have hcu : MvPolynomial.constantCoeff u.val * MvPolynomial.constantCoeff u⁻¹.val = 1 := by
      rw [← map_mul, u.mul_inv, map_one]
    refine ⟨⟨MvPolynomial.constantCoeff u.val, MvPolynomial.constantCoeff u⁻¹.val, hcu,
      by rw [mul_comm, hcu]⟩, ?_⟩
    rw [← hu]
    exact hdeg0 u.val u⁻¹.val u.mul_inv
  · rintro ⟨u, rfl⟩
    exact u.isUnit.map MvPolynomial.C

lemma poly_polyS_isUnit_iff {k : Type} [Field k] {m : ℕ} (p : Polynomial (PolyS k m)) :
    IsUnit p ↔ ∃ u : kˣ, p = Polynomial.C (MvPolynomial.C u.val) := by
  constructor
  · intro hp
    obtain ⟨s, hs, heq⟩ := Polynomial.isUnit_iff.mp hp
    rcases (polyS_isUnit_iff s).mp hs with ⟨u, hu⟩
    exact ⟨u, heq.symm.trans (congr_arg C hu)⟩
  · rintro ⟨u, rfl⟩
    exact u.isUnit.map (Polynomial.C.comp MvPolynomial.C)

noncomputable def polySUnitsEquiv {k : Type} [Field k] (m : ℕ) : (PolyS k m)ˣ ≃* kˣ where
  toFun u := Units.map MvPolynomial.constantCoeff.toMonoidHom u
  invFun v := Units.map MvPolynomial.C.toMonoidHom v
  left_inv u := by
    apply Units.ext
    rcases (polyS_isUnit_iff u.val).mp u.isUnit with ⟨v, hv⟩
    simp [hv]
  right_inv v := by apply Units.ext; simp
  map_mul' _ _ := map_mul _ _ _

noncomputable def coeffT {k : Type} [CommRing k] {r m : ℕ} (d : Fin (r + 1)) :
    truncRing k r m →ₗ[PolyS k m] PolyS k m :=
  let lin : Polynomial (PolyS k m) →ₗ[PolyS k m] PolyS k m := Polynomial.lcoeff (PolyS k m) d.val
  let I : Ideal (Polynomial (PolyS k m)) := Ideal.span {X ^ (r + 1)}
  Submodule.liftQ (I.restrictScalars (PolyS k m)) lin (by
    intro p hp
    have hdvd : X ^ (r + 1) ∣ p := Ideal.mem_span_singleton.mp hp
    change p.coeff d.val = 0
    exact (Polynomial.X_pow_dvd_iff.mp hdvd) d.val d.isLt)

lemma coeffT_mk {k : Type} [CommRing k] {r m : ℕ} (d : Fin (r + 1)) (p : Polynomial (PolyS k m)) :
    coeffT d (truncMk k r m p) = p.coeff d.val := rfl

lemma truncRing_ext {k : Type} [CommRing k] {r m : ℕ} {x y : truncRing k r m}
    (h : ∀ d : Fin (r + 1), coeffT d x = coeffT d y) : x = y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  have := h ⟨d, hd⟩
  simp only [coeffT_mk] at this
  rw [coeff_sub, this, sub_self]

lemma evalConstT_eq_coeffT_zero {k : Type} [CommRing k] {r m : ℕ} (x : truncRing k r m) :
    evalConstT k r m x = coeffT ⟨0, Nat.zero_lt_succ r⟩ x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change p.eval 0 = p.coeff 0
  exact (Polynomial.coeff_zero_eq_eval_zero p).symm

lemma nilp_mul_pow_eq_zero {k : Type} [CommRing k] {r m : ℕ}
    {x y : truncRing k r m} (hx : evalConstT k r m x = 0) (hy : evalConstT k r m y = 0)
    {i j : ℕ} (hij : r + 1 ≤ i + j) : x ^ i * y ^ j = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  change p.eval 0 = 0 at hx
  change q.eval 0 = 0 at hy
  rcases (Polynomial.dvd_iff_isRoot.mpr hx) with ⟨p', rfl⟩
  rcases (Polynomial.dvd_iff_isRoot.mpr hy) with ⟨q', rfl⟩
  simp only [map_zero, sub_zero]
  rw [← map_pow, ← map_pow, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.mem_span_singleton]
  have h1 : (X * p') ^ i * (X * q') ^ j = X ^ (i + j) * (p' ^ i * q' ^ j) := by
    rw [mul_pow, mul_pow, pow_add]; ring
  rw [h1]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X hij) _

lemma nilp_pow_eq_zero {k : Type} [CommRing k] {r m : ℕ}
    {x : truncRing k r m} (hx : evalConstT k r m x = 0) : x ^ (r + 1) = 0 := by
  simpa using nilp_mul_pow_eq_zero hx hx (i := r + 1) (j := 0) (by omega)

noncomputable def truncExpP (k : Type) [Field k] (r : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.range (r + 1), C ((j.factorial : k)⁻¹) * X ^ j

noncomputable def truncLogP (k : Type) [Field k] (r : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.Icc 1 r, C ((-1 : k) ^ (j - 1) * (j : k)⁻¹) * X ^ j

noncomputable def truncInvP (k : Type) [Field k] (r : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.range (r + 1), (-X) ^ j

lemma truncExpP_eval_zero {k : Type} [Field k] (r : ℕ) : (truncExpP k r).eval 0 = 1 := by
  unfold truncExpP
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma truncLogP_eval_zero {k : Type} [Field k] (r : ℕ) : (truncLogP k r).eval 0 = 0 := by
  unfold truncLogP
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [zero_pow hj1]

lemma truncInvP_eval_zero {k : Type} [Field k] (r : ℕ) : (truncInvP k r).eval 0 = 1 := by
  unfold truncInvP
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma dvd_of_dvd_derivative {k : Type} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) {p : Polynomial k}
    (hd : X ^ r ∣ p.derivative) (h0 : p.eval 0 = 0) : X ^ (r + 1) ∣ p := by
  rw [Polynomial.X_pow_dvd_iff] at hd ⊢
  intro j hj
  cases j with
  | zero => rw [Polynomial.coeff_zero_eq_eval_zero, h0]
  | succ n =>
    have hnd := hd n (by omega)
    rw [Polynomial.coeff_derivative] at hnd
    have hne : ((n + 1 : ℕ) : k) ≠ 0 :=
      (isUnit_natCast_of_char hchar (by omega) (by omega)).ne_zero
    calc p.coeff (n + 1) = (p.coeff (n + 1) * ((n + 1 : ℕ) : k)) * ((n + 1 : ℕ) : k)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = 0 * ((n + 1 : ℕ) : k)⁻¹ := by simp only [Nat.cast_add, Nat.cast_one] at hnd ⊢; rw [hnd]
      _ = 0 := zero_mul _

lemma truncExpP_derivative_dvd {k : Type} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    X ^ r ∣ (truncExpP k r).derivative - truncExpP k r := by
  have hder : (truncExpP k r).derivative =
      ∑ j ∈ Finset.range r, C ((j.factorial : k)⁻¹) * X ^ j := by
    unfold truncExpP
    rw [map_sum, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      derivative_one, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hne : ((j + 1 : ℕ) : k) ≠ 0 := (isUnit_natCast_of_char hchar (by omega) hjr).ne_zero
    rw [derivative_C_mul_X_pow]
    congr 1
    have hfac : ((j + 1).factorial : k)⁻¹ * ((j + 1 : ℕ) : k) = (j.factorial : k)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    exact congr_arg C hfac
  rw [hder, truncExpP, Finset.sum_range_succ]
  exact ⟨- C ((r.factorial : k)⁻¹), by ring⟩

lemma truncLogP_derivative_eq {k : Type} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    (truncLogP k r).derivative = ∑ j ∈ Finset.range r, (-X : Polynomial k) ^ j := by
  unfold truncLogP
  rw [map_sum]
  have hbij : ∑ j ∈ Finset.Icc 1 r, (C ((-1 : k) ^ (j - 1) * (j : k)⁻¹) * X ^ j).derivative =
      ∑ j ∈ Finset.range r, (C ((-1 : k) ^ j * ((j + 1 : ℕ) : k)⁻¹) * X ^ (j + 1)).derivative := by
    refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, h2⟩; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      have ha1 := (Finset.mem_Icc.mp ha).1
      have hb1 := (Finset.mem_Icc.mp hb).1
      dsimp at hab; omega
    · intro j hj
      have hlt := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
    · intro j hj
      have h1 := (Finset.mem_Icc.mp hj).1
      have : j - 1 + 1 = j := by omega
      simp [this]
  rw [hbij]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hne : ((j + 1 : ℕ) : k) ≠ 0 := (isUnit_natCast_of_char hchar (by omega) hjr).ne_zero
  rw [derivative_C_mul_X_pow]
  have hpow : (j + 1 : ℕ) - 1 = j := Nat.add_sub_cancel j 1
  have hne' : ((j : k) + 1) ≠ 0 := by simpa [Nat.cast_add, Nat.cast_one] using hne
  have hc : (-1 : k) ^ j * ((j : k) + 1)⁻¹ * ((j : k) + 1) = (-1 : k) ^ j := by
    rw [mul_assoc, inv_mul_cancel₀ hne', mul_one]
  rw [hpow]
  simp only [Nat.cast_add, Nat.cast_one]
  have hcast : ((j : Polynomial k) + 1) = C ((j : k) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [hc, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]

lemma neg_X_pow_eq {k : Type} [Field k] (n : ℕ) :
    (-X : Polynomial k) ^ n = C ((-1 : k) ^ n) * X ^ n := by
  rw [show (-X : Polynomial k) = C (-1 : k) * X by simp, mul_pow, ← map_pow]

lemma truncExp_comp_truncLog_dvd {k : Type} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    X ^ (r + 1) ∣ (truncExpP k r).comp (truncLogP k r) - (1 + X) := by
  let L := truncLogP k r
  let E := truncExpP k r
  let Q := truncInvP k r
  have hXL : X ∣ L :=
    Finset.dvd_sum fun j hj =>
      dvd_mul_of_dvd_right (by simpa using pow_dvd_pow (X : Polynomial k) (Finset.mem_Icc.mp hj).1) _
  have hXQ_one : X ^ (r + 1) ∣ (1 + X) * Q - 1 := by
    have hg : (1 + X) * Q = 1 - (-X : Polynomial k) ^ (r + 1) := by
      have := mul_neg_geom_sum (-X : Polynomial k) (r + 1)
      simpa [Q, truncInvP, sub_neg_eq_add] using this
    rw [hg, neg_X_pow_eq]
    exact ⟨-C ((-1 : k) ^ (r + 1)), by ring⟩
  have hXr_Qder : X ^ r ∣ Q.derivative + Q * Q := by
    have h1 : X ^ r ∣ ((1 + X) * Q - 1).derivative := by
      rcases hXQ_one with ⟨t, ht⟩
      rw [ht, derivative_mul, derivative_X_pow]
      have hd1 : X ^ r ∣ C ((r + 1 : ℕ) : k) * X ^ r * t :=
        ⟨C ((r + 1 : ℕ) : k) * t, by ring⟩
      have hd2 : X ^ r ∣ X ^ (r + 1) * t.derivative :=
        dvd_mul_of_dvd_left (pow_dvd_pow X (Nat.le_succ r)) _
      simpa [Nat.cast_add, Nat.cast_one] using dvd_add hd1 hd2
    rw [derivative_sub, derivative_one, sub_zero, derivative_mul, derivative_add,
      derivative_one, derivative_X, zero_add, one_mul] at h1
    have h2 : X ^ r ∣ Q.derivative * ((1 + X) * Q - 1) :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (Nat.le_succ r)) hXQ_one) _
    have h3 : X ^ r ∣ Q * (Q + (1 + X) * Q.derivative) := dvd_mul_of_dvd_right h1 Q
    have heq : Q.derivative + Q * Q =
        Q * (Q + (1 + X) * Q.derivative) - Q.derivative * ((1 + X) * Q - 1) := by ring
    rw [heq]
    exact dvd_sub h3 h2
  have hXr_Lder : X ^ r ∣ L.derivative - Q := by
    have hQ : Q = (∑ j ∈ Finset.range r, (-X : Polynomial k) ^ j) + (-X : Polynomial k) ^ r :=
      Finset.sum_range_succ _ r
    rw [truncLogP_derivative_eq hchar, hQ, neg_X_pow_eq]
    exact ⟨-C ((-1 : k) ^ r), by ring⟩
  have hXr_Eder : X ^ r ∣ E.derivative.comp L - E.comp L := by
    rcases truncExpP_derivative_dvd hchar with ⟨t, ht⟩
    rw [← Polynomial.sub_comp, ht, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXL r) _
  let h : Polynomial k := E.comp L * Q
  have hder : X ^ r ∣ h.derivative := by
    have heq : h.derivative =
        (E.derivative.comp L - E.comp L) * L.derivative * Q +
        E.comp L * (L.derivative - Q) * Q +
        E.comp L * (Q.derivative + Q * Q) := by
      simp only [h, derivative_mul, derivative_comp]; ring
    rw [heq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hXr_Eder _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXr_Lder _) _))
      (dvd_mul_of_dvd_right hXr_Qder _)
  have h0 : (h - 1).eval 0 = 0 := by
    show (E.comp L * Q - 1).eval 0 = 0
    rw [eval_sub, eval_one, eval_mul, eval_comp, truncLogP_eval_zero, truncExpP_eval_zero,
      truncInvP_eval_zero, mul_one, sub_self]
  have hh1 : X ^ (r + 1) ∣ h - 1 :=
    dvd_of_dvd_derivative hchar (by rw [derivative_sub, derivative_one, sub_zero]; exact hder) h0
  have hcomb : E.comp L - (1 + X) = (1 + X) * (h - 1) - E.comp L * ((1 + X) * Q - 1) := by
    simp only [h]; ring
  rw [hcomb]
  exact dvd_sub (dvd_mul_of_dvd_right hh1 _) (dvd_mul_of_dvd_right hXQ_one _)

lemma truncLog_comp_truncExp_dvd {k : Type} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    X ^ (r + 1) ∣ (truncLogP k r).comp (truncExpP k r - 1) - X := by
  let E := truncExpP k r - 1
  let L := truncLogP k r
  have hXE : (X : Polynomial k) ∣ E := Polynomial.X_dvd_iff.mpr (by
    rw [Polynomial.coeff_zero_eq_eval_zero, show E = truncExpP k r - 1 from rfl,
      eval_sub, eval_one, truncExpP_eval_zero, sub_self])
  have hXr_L : X ^ r ∣ (1 + X) * L.derivative - 1 := by
    rw [truncLogP_derivative_eq hchar]
    have hg : (1 + X) * ∑ j ∈ Finset.range r, (-X : Polynomial k) ^ j =
        1 - (-X : Polynomial k) ^ r := by
      simpa [sub_neg_eq_add] using mul_neg_geom_sum (-X : Polynomial k) r
    rw [hg, neg_X_pow_eq]
    exact ⟨-C ((-1 : k) ^ r), by ring⟩
  have hXr_Lcomp : X ^ r ∣ (1 + E) * L.derivative.comp E - 1 := by
    rcases hXr_L with ⟨t, ht⟩
    have hc := congr_arg (fun p : Polynomial k => p.comp E) ht
    simp only [sub_comp, mul_comp, add_comp, one_comp, X_comp, pow_comp] at hc
    rw [hc]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXE r) _
  have hXr_Eder : X ^ r ∣ E.derivative - (1 + E) := by
    simpa [E, derivative_sub, derivative_one] using truncExpP_derivative_dvd hchar
  have hder : X ^ r ∣ (L.comp E - X).derivative := by
    rw [derivative_sub, derivative_X, derivative_comp]
    have heq : E.derivative * L.derivative.comp E - 1 =
        L.derivative.comp E * (E.derivative - (1 + E)) + ((1 + E) * L.derivative.comp E - 1) := by
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right hXr_Eder _) hXr_Lcomp
  have h0 : (L.comp E - X).eval 0 = 0 := by
    rw [eval_sub, eval_X, eval_comp,
      show E.eval 0 = 0 by
        change (truncExpP k r - 1).eval 0 = 0
        rw [eval_sub, eval_one, truncExpP_eval_zero, sub_self],
      truncLogP_eval_zero, sub_self]
  exact dvd_of_dvd_derivative hchar hder h0

noncomputable abbrev truncEvalHom {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m) :
    Polynomial k →+* truncRing k r m :=
  Polynomial.eval₂RingHom ((truncMk k r m).comp (pck k m)) x

noncomputable def truncExpT {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m) :
    truncRing k r m :=
  truncEvalHom x (truncExpP k r)

noncomputable def truncLogT {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m) :
    truncRing k r m :=
  truncEvalHom x (truncLogP k r)

lemma truncEvalHom_comp {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m)
    (p q : Polynomial k) :
    truncEvalHom x (p.comp q) = truncEvalHom (truncEvalHom x q) p := by
  have h : (truncEvalHom x).comp (Polynomial.eval₂RingHom Polynomial.C q) =
      truncEvalHom (truncEvalHom x q) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [truncEvalHom]
    · simp [truncEvalHom]
  simpa [Polynomial.comp_eq_aeval, Polynomial.aeval_def] using
    congr_fun (congr_arg DFunLike.coe h) p

lemma eval₂_trunc_eq_zero_of_dvd {k : Type} [Field k] {r m : ℕ}
    {x : truncRing k r m} (hx : evalConstT k r m x = 0)
    {p : Polynomial k} (hp : X ^ (r + 1) ∣ p) :
    truncEvalHom x p = 0 := by
  rcases hp with ⟨q, rfl⟩
  rw [map_mul, map_pow, show truncEvalHom x X = x by simp [truncEvalHom],
    nilp_pow_eq_zero hx, trunc_zero_mul]

lemma truncExpT_const {k : Type} [Field k] {r m : ℕ}
    {x : truncRing k r m} (hx : evalConstT k r m x = 0) :
    evalConstT k r m (truncExpT x) = 1 := by
  unfold truncExpT truncExpP
  rw [map_sum, map_sum, Finset.sum_eq_single 0]
  · simp [truncEvalHom]
  · intro j _ hj
    simp only [map_mul, map_pow, show truncEvalHom x X = x by simp [truncEvalHom], hx,
      zero_pow hj, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma truncLogT_const {k : Type} [Field k] {r m : ℕ}
    {x : truncRing k r m} (hx : evalConstT k r m x = 0) :
    evalConstT k r m (truncLogT x) = 0 := by
  unfold truncLogT truncLogP
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp only [map_mul, map_pow, show truncEvalHom x X = x by simp [truncEvalHom], hx,
    zero_pow hj1, mul_zero]

lemma truncExpT_zero {k : Type} [Field k] {r m : ℕ} :
    truncExpT (0 : truncRing k r m) = 1 := by
  unfold truncExpT truncExpP
  rw [map_sum, Finset.sum_eq_single 0]
  · simp [truncEvalHom]
  · intro j _ hj
    rw [map_mul, map_pow, show truncEvalHom (0 : truncRing k r m) X = 0 by simp [truncEvalHom]]
    have h0j : (0 : truncRing k r m) ^ j = 0 := by
      cases j with
      | zero => exact absurd rfl hj
      | succ n => rw [pow_succ]; exact trunc_mul_zero _
    rw [h0j, trunc_mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma truncExpT_eq_sum {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m) :
    truncExpT x = ∑ j ∈ Finset.range (r + 1), truncMk k r m (pck k m (j.factorial : k)⁻¹) * x ^ j := by
  unfold truncExpT truncExpP
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [map_mul, map_pow, show truncEvalHom x X = x by simp [truncEvalHom],
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl

lemma truncLogT_eq_sum {k : Type} [Field k] {r m : ℕ} (x : truncRing k r m) :
    truncLogT x = ∑ j ∈ Finset.Icc 1 r,
      truncMk k r m (pck k m ((-1 : k) ^ (j - 1) * (j : k)⁻¹)) * x ^ j := by
  unfold truncLogT truncLogP
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [map_mul, map_pow, show truncEvalHom x X = x by simp [truncEvalHom],
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl

lemma truncExpT_add {k : Type} [Field k] {r m : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k)
    {x y : truncRing k r m} (hx : evalConstT k r m x = 0) (hy : evalConstT k r m y = 0) :
    truncExpT (x + y) = truncExpT x * truncExpT y := by
  let emb : k →+* truncRing k r m := (truncMk k r m).comp (pck k m)
  rw [truncExpT_eq_sum, truncExpT_eq_sum, truncExpT_eq_sum]
  have hsm : ∀ (s : Finset ℕ) (f : ℕ → truncRing k r m) (a : truncRing k r m),
      (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := fun s f a => Finset.sum_mul s f a
  have hms : ∀ (a : truncRing k r m) (s : Finset ℕ) (f : ℕ → truncRing k r m),
      a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := fun a s f => Finset.mul_sum s f a
  conv_rhs => rw [hsm]
  simp_rw [hms]
  have hrhs : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
      (emb ((i.factorial : k)⁻¹) * x ^ i) * (emb ((j.factorial : k)⁻¹) * y ^ j) =
      ∑ d ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (d + 1),
        emb (((i.factorial : k)⁻¹) * (((d - i).factorial : k)⁻¹)) * (x ^ i * y ^ (d - i)) := by
    have hsplit : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
        (emb ((i.factorial : k)⁻¹) * x ^ i) * (emb ((j.factorial : k)⁻¹) * y ^ j) =
        ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 ≤ r),
          emb (((p.1.factorial : k)⁻¹) * ((p.2.factorial : k)⁻¹)) * (x ^ p.1 * y ^ p.2) := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 + p.2 ≤ r)]
      have hz : ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
          (fun p => ¬ p.1 + p.2 ≤ r),
          (emb ((p.1.factorial : k)⁻¹) * x ^ p.1) * (emb ((p.2.factorial : k)⁻¹) * y ^ p.2) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hgt : r + 1 ≤ p.1 + p.2 := by have := (Finset.mem_filter.mp hp).2; omega
          have heq : (emb ((p.1.factorial : k)⁻¹) * x ^ p.1) *
              (emb ((p.2.factorial : k)⁻¹) * y ^ p.2) =
              emb ((p.1.factorial : k)⁻¹) * emb ((p.2.factorial : k)⁻¹) * (x ^ p.1 * y ^ p.2) := by ring
          rw [heq, nilp_mul_pow_eq_zero hx hy hgt, trunc_mul_zero]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    rw [hsplit, Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hle : p.1 + p.2 ≤ r := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (show p.1 + p.2 < r + 1 by omega),
         Finset.mem_range.mpr (show p.1 < p.1 + p.2 + 1 by omega)⟩
    · intro a ha b hb h
      have h1 : a.1 + a.2 = b.1 + b.2 := congr_arg Sigma.fst h
      have h2 : a.1 = b.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact Prod.ext h2 (by omega)
    · intro ⟨d, i⟩ hdi
      have hd : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hdi).1)
      have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hdi).2)
      refine ⟨(i, d - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, ?_⟩
      dsimp only
      exact Sigma.ext (Nat.add_sub_of_le hi) (heq_of_eq rfl)
    · intro p _; simp only [Nat.add_sub_cancel_left]
  change _ = ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
    (emb ((i.factorial : k)⁻¹) * x ^ i) * (emb ((j.factorial : k)⁻¹) * y ^ j)
  rw [hrhs]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have haddpow : (x + y) ^ d = ∑ i ∈ Finset.range (d + 1), x ^ i * y ^ (d - i) * (d.choose i : truncRing k r m) := by
    obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (truncMk k r m px + truncMk k r m py) ^ d = _
    rw [← map_add, ← map_pow, add_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, map_natCast]
  rw [haddpow, hms]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfi : (i.factorial : k) ≠ 0 := (isUnit_factorial_of_char hchar (by omega)).ne_zero
  have hfj : ((d - i).factorial : k) ≠ 0 := (isUnit_factorial_of_char hchar (by omega)).ne_zero
  have hfd : (d.factorial : k) ≠ 0 := (isUnit_factorial_of_char hchar hdr).ne_zero
  have hch : (d.choose i : k) * (i.factorial : k) * ((d - i).factorial : k) = (d.factorial : k) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hid]
  have hcoef : (d.factorial : k)⁻¹ * (d.choose i : k) =
      (i.factorial : k)⁻¹ * ((d - i).factorial : k)⁻¹ := by
    field_simp [hfi, hfj, hfd]
    linear_combination hch
  have hcast : emb ((d.factorial : k)⁻¹) * (d.choose i : truncRing k r m) =
      emb ((i.factorial : k)⁻¹ * ((d - i).factorial : k)⁻¹) := by
    rw [show (d.choose i : truncRing k r m) = emb (d.choose i : k) from (map_natCast emb _).symm,
      ← map_mul, hcoef]
  calc emb ((d.factorial : k)⁻¹) * (x ^ i * y ^ (d - i) * (d.choose i : truncRing k r m))
      = (emb ((d.factorial : k)⁻¹) * (d.choose i : truncRing k r m)) * (x ^ i * y ^ (d - i)) := by ring
    _ = emb ((i.factorial : k)⁻¹ * ((d - i).factorial : k)⁻¹) * (x ^ i * y ^ (d - i)) := by rw [hcast]

lemma truncExpT_truncLogT {k : Type} [Field k] {r m : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k)
    {x : truncRing k r m} (hx : evalConstT k r m x = 0) :
    truncExpT (truncLogT x) = 1 + x := by
  have h := eval₂_trunc_eq_zero_of_dvd hx (truncExp_comp_truncLog_dvd hchar)
  rw [map_sub, truncEvalHom_comp, map_add, map_one,
    show truncEvalHom x X = x by simp [truncEvalHom]] at h
  exact sub_eq_zero.mp h

lemma truncLogT_truncExpT {k : Type} [Field k] {r m : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k)
    {x : truncRing k r m} (hx : evalConstT k r m x = 0) :
    truncLogT (truncExpT x - 1) = x := by
  have h := eval₂_trunc_eq_zero_of_dvd hx (truncLog_comp_truncExp_dvd hchar)
  rw [map_sub, truncEvalHom_comp, map_sub, map_one,
    show truncEvalHom x X = x by simp [truncEvalHom]] at h
  exact sub_eq_zero.mp h

lemma truncExpT_mem_a0 {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    {x : b0Ring k r m} (hx : x ∈ a0Ring k r m c) :
    (fun i => truncExpT (x i)) ∈ a0Ring k r m c := by
  rcases hx with ⟨F, hF⟩
  refine ⟨∑ j ∈ Finset.range (r + 1),
    MvPolynomial.C (MvPolynomial.C (j.factorial : k)⁻¹) * F ^ j, ?_⟩
  funext i
  rw [map_sum, Finset.sum_apply, truncExpT_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ev0Hom_C, hF]; rfl

lemma truncLogT_mem_a0 {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    {x : b0Ring k r m} (hx : x ∈ a0Ring k r m c) :
    (fun i => truncLogT (x i)) ∈ a0Ring k r m c := by
  rcases hx with ⟨F, hF⟩
  refine ⟨∑ j ∈ Finset.Icc 1 r,
    MvPolynomial.C (MvPolynomial.C ((-1 : k) ^ (j - 1) * (j : k)⁻¹)) * F ^ j, ?_⟩
  funext i
  rw [map_sum, Finset.sum_apply, truncLogT_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ev0Hom_C, hF]; rfl

end UnitsAndTrunc

section UnipQuot

lemma coeffT_ev0Hom {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (F : MvPolynomial (Fin 2) (PolyS k m)) (i : Fin (r + 2)) (d : Fin (r + 1)) :
    coeffT d (ev0Hom k r m c F i) = (homogSlice F d.val).eval (MvPolynomial.C (c i)) := by
  have heq : ev0Hom k r m c F i = truncMk k r m ((OMA.S_mo_370724.normHom k r m c F).1 i) := by
    let p1 : NormRing k r m →+* truncRing k r m :=
      { toFun := fun b => truncMk k r m (b.1 i)
        map_one' := map_one _
        map_mul' := fun _ _ => map_mul _ _ _
        map_zero' := map_zero _
        map_add' := fun _ _ => map_add _ _ _ }
    let p2 : b0Ring k r m →+* truncRing k r m :=
      { toFun := fun b => b i
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h : p2.comp (ev0Hom k r m c) = p1.comp (OMA.S_mo_370724.normHom k r m c) := by
      apply MvPolynomial.ringHom_ext
      · intro s; change ev0Hom k r m c (MvPolynomial.C s) i =
          truncMk k r m ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.C s)).1 i)
        rw [ev0Hom_C, normHom_C]
      · intro j; fin_cases j
        · change ev0Hom k r m c (MvPolynomial.X 0) i =
            truncMk k r m ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 0)).1 i)
          rw [ev0Hom_X0, normHom_X0]
        · change ev0Hom k r m c (MvPolynomial.X 1) i =
            truncMk k r m ((OMA.S_mo_370724.normHom k r m c (MvPolynomial.X 1)).1 i)
          rw [ev0Hom_X1, normHom_X1]
    exact congr_fun (congr_arg DFunLike.coe h) F
  rw [heq, coeffT_mk, normHom_fst_coeff c F i d.val]

lemma a0Ring_iff {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) (x : b0Ring k r m) :
    x ∈ a0Ring k r m c ↔
      ∀ d : Fin (r + 1), ∃ p : Polynomial (PolyS k m),
        p.natDegree ≤ d.val ∧ ∀ i : Fin (r + 2), coeffT d (x i) = p.eval (MvPolynomial.C (c i)) := by
  constructor
  · rintro ⟨F, rfl⟩ d
    exact ⟨homogSlice F d.val, homogSlice_natDegree_le F d.val, fun i => coeffT_ev0Hom c F i d⟩
  · intro hx
    choose p hpdeg hpeval using hx
    let F : MvPolynomial (Fin 2) (PolyS k m) :=
      ∑ d : Fin (r + 1), ∑ j ∈ Finset.range (d.val + 1),
        MvPolynomial.C ((p d).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (d.val - j)
    refine ⟨F, ?_⟩
    funext i
    apply truncRing_ext
    intro d
    have hF_ev : coeffT d (ev0Hom k r m c F i) = (p d).eval (MvPolynomial.C (c i)) := by
      have hsum_eq : ev0Hom k r m c F i =
          ∑ d' : Fin (r + 1), ∑ j ∈ Finset.range (d'.val + 1),
            truncMk k r m (C ((p d').coeff j * MvPolynomial.C (c i ^ j)) * X ^ d'.val) := by
        have hterm : ∀ (d' : Fin (r + 1)) (j : ℕ), j ≤ d'.val →
            ev0Hom k r m c (MvPolynomial.C ((p d').coeff j) *
              MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (d'.val - j)) i =
            truncMk k r m (C ((p d').coeff j * MvPolynomial.C (c i ^ j)) * X ^ d'.val) := by
          intro d' j hjd
          rw [map_mul, map_mul, map_pow, map_pow]
          change ev0Hom k r m c (MvPolynomial.C ((p d').coeff j)) i *
            (ev0Hom k r m c (MvPolynomial.X 0) i) ^ j *
            (ev0Hom k r m c (MvPolynomial.X 1) i) ^ (d'.val - j) = _
          rw [ev0Hom_C, ev0Hom_X0, ev0Hom_X1]
          rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
          congr 1
          rw [mul_pow, ← map_pow, mul_assoc, mul_assoc, ← pow_add,
            show j + (d'.val - j) = d'.val by omega, ← mul_assoc, ← map_mul, map_pow]
        dsimp only [F]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j hj =>
          hterm d' j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [hsum_eq, map_sum, Finset.sum_eq_single d]
      · rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hpdeg d))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coeffT_mk, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, map_pow]
      · intro d' _ hd'
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeffT_mk, coeff_C_mul, coeff_X_pow, if_neg (fun h => hd' (Fin.ext h.symm)), mul_zero]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    rw [hF_ev, hpeval d i]

abbrev UnipIdx (r : ℕ) := { p : Fin (r + 1) × Fin (r + 2) // 1 ≤ p.1.val ∧ p.1.val < p.2.val }

lemma card_unipIdx (r : ℕ) : Fintype.card (UnipIdx r) = (r + 1).choose 2 := by
  have h1 : Fintype.card (UnipIdx r) = ∑ d : Fin (r + 1), if 1 ≤ d.val then r + 1 - d.val else 0 := by
    let s : Finset (Fin (r + 1) × Fin (r + 2)) :=
      Finset.univ.filter fun p => 1 ≤ p.1.val ∧ p.1.val < p.2.val
    rw [show Fintype.card (UnipIdx r) = s.card from Fintype.card_of_subtype s (fun _ => by simp [s])]
    have : s.card = ∑ d : Fin (r + 1),
        (Finset.univ.filter fun j : Fin (r + 2) => 1 ≤ d.val ∧ d.val < j.val).card := by
      simp only [s, Finset.card_eq_sum_ones]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter]
    rw [this]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : 1 ≤ d.val
    · rw [if_pos hd]
      have hcard : (Finset.univ.filter fun j : Fin (r + 2) => d.val < j.val).card =
          (Finset.Ioo d.val (r + 2)).card := by
        refine Finset.card_nbij (fun j => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro n hn
          exact ⟨⟨n, (Finset.mem_Ioo.mp hn).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hn).1⟩, rfl⟩
      simp only [hd, true_and, hcard, Nat.card_Ioo]
      omega
    · simp [hd]
  rw [h1]
  clear h1
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hhead : (if 1 ≤ (0 : Fin (n + 2)).val then n + 1 + 1 - (0 : Fin (n + 2)).val else 0) = 0 := by
      simp
    have htail_eq : ∑ x : Fin (n + 1),
        (if 1 ≤ x.succ.val then n + 1 + 1 - x.succ.val else 0) =
        ∑ x : Fin (n + 1), (n + 2 - (x.val + 1)) :=
      Finset.sum_congr rfl fun x _ => by
        simp only [Fin.val_succ]
        rw [if_pos (Nat.succ_le_succ (Nat.zero_le x.val))]
    have hsplit : ∑ x : Fin (n + 1), (n + 2 - (x.val + 1)) =
        (n + 1) + ∑ x : Fin (n + 1), if 1 ≤ x.val then n + 1 - x.val else 0 := by
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin n, (n + 2 - (i.succ.val + 1)) = ∑ i : Fin n, (n + 1 - (i.val + 1)) :=
        Finset.sum_congr rfl fun i _ => by simp only [Fin.val_succ]; omega
      have hrhs : ∑ x : Fin (n + 1), (if 1 ≤ x.val then n + 1 - x.val else 0) =
          ∑ i : Fin n, (n + 1 - (i.val + 1)) := by
        rw [Fin.sum_univ_succ]; simp
      simp only [Fin.val_zero, zero_add]
      rw [htail, hrhs, show n + 2 - 1 = n + 1 by omega]
    rw [hhead, zero_add, htail_eq, hsplit, ih, show (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) by
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]]
    omega

def prefEmb {r : ℕ} (d : Fin (r + 1)) : Fin (d.val + 1) → Fin (r + 2) :=
  fun i => ⟨i.val, by omega⟩

lemma prefEmb_inj {r : ℕ} (d : Fin (r + 1)) : Function.Injective (prefEmb d) :=
  fun _ _ h => Fin.ext (by simpa [prefEmb] using congr_arg Fin.val h)

noncomputable def lagrangeRem {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (x : b0Ring k r m) (idx : UnipIdx r) : PolyS k m :=
  let d := idx.1.1
  let j := idx.1.2
  coeffT d (x j) - (lagrangeK (c ∘ prefEmb d) (fun i => coeffT d (x (prefEmb d i)))).eval
    (MvPolynomial.C (c j))

lemma lagrangeRem_add {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k)
    (x y : b0Ring k r m) (idx : UnipIdx r) :
    lagrangeRem c (x + y) idx = lagrangeRem c x idx + lagrangeRem c y idx := by
  dsimp only [lagrangeRem]
  have hL : lagrangeK (c ∘ prefEmb idx.1.1)
      (fun i => coeffT idx.1.1 ((x + y) (prefEmb idx.1.1 i))) =
    lagrangeK (c ∘ prefEmb idx.1.1) (fun i => coeffT idx.1.1 (x (prefEmb idx.1.1 i))) +
    lagrangeK (c ∘ prefEmb idx.1.1) (fun i => coeffT idx.1.1 (y (prefEmb idx.1.1 i))) := by
    unfold lagrangeK
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, map_add, add_mul]
  rw [hL, eval_add, Pi.add_apply, map_add]
  ring

lemma lagrangeRem_zero {k : Type} [Field k] {r m : ℕ} (c : Fin (r + 2) → k) (idx : UnipIdx r) :
    lagrangeRem c (0 : b0Ring k r m) idx = 0 := by
  simp [lagrangeRem, lagrangeK]

lemma lagrangeRem_eq_zero_iff {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) {x : b0Ring k r m} (hx : ∀ i, evalConstT k r m (x i) = 0) :
    (∀ idx : UnipIdx r, lagrangeRem c x idx = 0) ↔ x ∈ a0Ring k r m c := by
  rw [a0Ring_iff c x]
  constructor
  · intro hrem d
    by_cases hd0 : d.val = 0
    · refine ⟨0, Nat.zero_le _, fun i => ?_⟩
      have hd_eq : d = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hd0
      rw [hd_eq, ← evalConstT_eq_coeffT_zero, hx i, eval_zero]
    · have hd1 : 1 ≤ d.val := Nat.pos_of_ne_zero hd0
      let L := lagrangeK (c ∘ prefEmb d) (fun i => coeffT d (x (prefEmb d i)))
      refine ⟨L, lagrangeK_natDegree_le _ _, fun j => ?_⟩
      by_cases hj : j.val < d.val + 1
      · have hjeq : prefEmb d ⟨j.val, hj⟩ = j := Fin.ext rfl
        have := lagrangeK_eval (hc.comp (prefEmb_inj d))
          (fun i => coeffT d (x (prefEmb d i))) ⟨j.val, hj⟩
        simpa [L, hjeq] using this.symm
      · have hdj : d.val < j.val := by have := d.isLt; have := j.isLt; omega
        exact sub_eq_zero.mp (hrem ⟨(d, j), hd1, hdj⟩)
  · intro ha idx
    rcases ha idx.1.1 with ⟨p, hdeg, heval⟩
    let L := lagrangeK (c ∘ prefEmb idx.1.1) (fun i => coeffT idx.1.1 (x (prefEmb idx.1.1 i)))
    have hLp : L = p := by
      apply sub_eq_zero.mp
      refine poly_eq_zero_of_eval_injective (c := c ∘ prefEmb idx.1.1)
        (hc.comp (prefEmb_inj idx.1.1))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le (lagrangeK_natDegree_le _ _) hdeg))
        fun i => ?_
      rw [eval_sub, lagrangeK_eval (hc.comp (prefEmb_inj idx.1.1)), heval]
      dsimp only [Function.comp_apply]
      rw [sub_self]
    dsimp only [lagrangeRem]
    rw [show lagrangeK (c ∘ prefEmb idx.1.1)
      (fun i => coeffT idx.1.1 (x (prefEmb idx.1.1 i))) = p from hLp, heval, sub_self]

lemma lagrangeRem_surjective {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (z : UnipIdx r → PolyS k m) :
    ∃ x : b0Ring k r m, (∀ i, evalConstT k r m (x i) = 0) ∧
      ∀ idx : UnipIdx r, lagrangeRem c x idx = z idx := by
  let x : b0Ring k r m := fun j =>
    ∑ d : Fin (r + 1),
      if h : 1 ≤ d.val ∧ d.val < j.val then
        truncMk k r m (C (z ⟨(d, j), h⟩) * X ^ d.val)
      else 0
  have hx0 : ∀ i, evalConstT k r m (x i) = 0 := fun i => by
    simp only [x, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h
    · change (C (z ⟨(d, i), h⟩) * X ^ d.val).eval 0 = 0
      simp [zero_pow (by omega : d.val ≠ 0)]
    · exact map_zero _
  have hcoeff : ∀ (d : Fin (r + 1)) (j : Fin (r + 2)),
      coeffT d (x j) = if h : 1 ≤ d.val ∧ d.val < j.val then z ⟨(d, j), h⟩ else 0 := by
    intro d j
    simp only [x, map_sum]
    rw [Finset.sum_eq_single d]
    · split_ifs with h
      · rw [coeffT_mk, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · exact map_zero _
    · intro d' _ hd'
      split_ifs with h
      · rw [coeffT_mk, coeff_C_mul, coeff_X_pow,
          if_neg (show d.val ≠ d'.val from fun he => hd' (Fin.ext he.symm)), mul_zero]
      · exact map_zero _
    · intro hd; exact absurd (Finset.mem_univ d) hd
  refine ⟨x, hx0, fun idx => ?_⟩
  have hL0 : lagrangeK (c ∘ prefEmb idx.1.1)
      (fun i => coeffT idx.1.1 (x (prefEmb idx.1.1 i))) = 0 := by
    unfold lagrangeK
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (1 ≤ idx.1.1.val ∧ idx.1.1.val < (prefEmb idx.1.1 i).val) := by
      have := i.isLt; simp [prefEmb]; omega
    simp [hcoeff, hnot]
  dsimp only [lagrangeRem]
  rw [hL0, eval_zero, sub_zero, hcoeff, dif_pos idx.2]

noncomputable def unipLogHom {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    unipB k r m →* Multiplicative (Fin ((r + 1).choose 2) → PolyS k m) :=
  let e := Fintype.equivFinOfCardEq (card_unipIdx r)
  { toFun := fun u =>
      Multiplicative.ofAdd fun idx =>
        lagrangeRem c (fun i => truncLogT (u.val.val i - 1)) (e.symm idx)
    map_one' := by
      apply Multiplicative.toAdd.injective; funext idx
      have h0 : (fun _ : Fin (r + 2) => truncLogT ((1 : truncRing k r m) - 1)) = 0 := by
        funext i
        rw [sub_self, truncLogT_eq_sum]
        refine Finset.sum_eq_zero fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have h0j : (0 : truncRing k r m) ^ j = 0 := by
            cases j with
            | zero => omega
            | succ n => rw [pow_succ]; exact trunc_mul_zero _
          rw [h0j]; exact trunc_mul_zero _
      change lagrangeRem c (fun i => truncLogT ((1 : truncRing k r m) - 1)) (e.symm idx) = 0
      rw [h0, lagrangeRem_zero]
    map_mul' := fun u v => by
      apply Multiplicative.toAdd.injective; funext idx
      have hadd : (fun i => truncLogT ((u.val.val i * v.val.val i) - 1)) =
          (fun i => truncLogT (u.val.val i - 1)) + (fun i => truncLogT (v.val.val i - 1)) := by
        funext i
        have hu0 : evalConstT k r m (u.val.val i - 1) = 0 := by
          rw [map_sub, u.property i, map_one, sub_self]
        have hv0 : evalConstT k r m (v.val.val i - 1) = 0 := by
          rw [map_sub, v.property i, map_one, sub_self]
        have hlu0 : evalConstT k r m (truncLogT (u.val.val i - 1)) = 0 := truncLogT_const hu0
        have hlv0 : evalConstT k r m (truncLogT (v.val.val i - 1)) = 0 := truncLogT_const hv0
        have hmul : u.val.val i * v.val.val i =
            truncExpT (truncLogT (u.val.val i - 1) + truncLogT (v.val.val i - 1)) := by
          rw [truncExpT_add hchar hlu0 hlv0, truncExpT_truncLogT hchar hu0,
            truncExpT_truncLogT hchar hv0]
          ring
        change truncLogT (u.val.val i * v.val.val i - 1) =
          truncLogT (u.val.val i - 1) + truncLogT (v.val.val i - 1)
        rw [hmul, truncLogT_truncExpT hchar (by rw [map_add, hlu0, hlv0, add_zero])]
      change lagrangeRem c (fun i => truncLogT (u.val.val i * v.val.val i - 1)) (e.symm idx) =
        lagrangeRem c (fun i => truncLogT (u.val.val i - 1)) (e.symm idx) +
        lagrangeRem c (fun i => truncLogT (v.val.val i - 1)) (e.symm idx)
      rw [hadd, lagrangeRem_add] }

lemma unipLogHom_surjective {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    Function.Surjective (unipLogHom (k := k) (r := r) (m := m) (c := c) hchar) := by
  intro y
  let e := Fintype.equivFinOfCardEq (card_unipIdx r)
  obtain ⟨x, hx0, hrem⟩ := lagrangeRem_surjective (c := c) (fun p => Multiplicative.toAdd y (e p))
  let uVal : (b0Ring k r m)ˣ :=
    ⟨fun i => truncExpT (x i), fun i => truncExpT (-x i),
     by funext i; change truncExpT (x i) * truncExpT (-x i) = 1
        rw [← truncExpT_add hchar (hx0 i) (by rw [map_neg, hx0 i, neg_zero]),
          add_neg_cancel, truncExpT_zero],
     by funext i; change truncExpT (-x i) * truncExpT (x i) = 1
        rw [← truncExpT_add hchar (by rw [map_neg, hx0 i, neg_zero]) (hx0 i),
          neg_add_cancel, truncExpT_zero]⟩
  refine ⟨⟨uVal, fun i => truncExpT_const (hx0 i)⟩, ?_⟩
  apply Multiplicative.toAdd.injective; funext idx
  change lagrangeRem c (fun i => truncLogT (truncExpT (x i) - 1)) (e.symm idx) =
    Multiplicative.toAdd y idx
  have hlog : (fun i => truncLogT (truncExpT (x i) - 1)) = x := by
    funext i; exact truncLogT_truncExpT hchar (hx0 i)
  rw [hlog, hrem (e.symm idx), Equiv.apply_symm_apply]

lemma unipLogHom_ker {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (hchar : ringChar k = 0 ∨ r < ringChar k) :
    (unipLogHom (k := k) (r := r) (m := m) (c := c) hchar).ker = unipA k r m c := by
  let e := Fintype.equivFinOfCardEq (card_unipIdx r)
  ext u
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (fun idx =>
    lagrangeRem c (fun i => truncLogT (u.val.val i - 1)) (e.symm idx)) = 1 ↔
    u.val.val ∈ a0Ring k r m c
  have hiff : Multiplicative.ofAdd (fun idx =>
      lagrangeRem c (fun i => truncLogT (u.val.val i - 1)) (e.symm idx)) = 1 ↔
      ∀ idx : UnipIdx r, lagrangeRem c (fun i => truncLogT (u.val.val i - 1)) idx = 0 := by
    constructor
    · intro h idx
      have := congr_fun (congr_arg Multiplicative.toAdd h) (e idx)
      simpa using this
    · intro h; apply Multiplicative.toAdd.injective; funext idx; exact h (e.symm idx)
  rw [hiff]
  have hu0 : ∀ i, evalConstT k r m (u.val.val i - 1) = 0 := fun i => by
    rw [map_sub, u.property i, map_one, sub_self]
  rw [lagrangeRem_eq_zero_iff hc (fun i => truncLogT_const (hu0 i))]
  constructor
  · intro hlog
    have := truncExpT_mem_a0 hlog
    have heq : (fun i => truncExpT (truncLogT (u.val.val i - 1))) = u.val.val := by
      funext i; rw [truncExpT_truncLogT hchar (hu0 i)]; ring
    rwa [heq] at this
  · intro ha
    exact truncLogT_mem_a0 ((a0Ring k r m c).sub_mem ha (a0Ring k r m c).one_mem)

noncomputable def unipQuotEquiv {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (hchar : ringChar k = 0 ∨ r < ringChar k) :
    unipB k r m ⧸ unipA k r m c ≃* Multiplicative (Fin ((r + 1).choose 2) → PolyS k m) :=
  (QuotientGroup.quotientMulEquivOfEq (unipLogHom_ker hc hchar).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (unipLogHom_surjective hchar))

end UnipQuot

section MilnorCoker

noncomputable def b0ConstUnits {k : Type} [Field k] {r m : ℕ} :
    (b0Ring k r m)ˣ →* (Fin (r + 2) → kˣ) :=
  (MonoidHom.pi fun i =>
    (polySUnitsEquiv m).toMonoidHom.comp
      ((Units.map (evalConstT k r m).toMonoidHom).comp
        (Pi.evalMonoidHom (fun _ => (truncRing k r m)ˣ) i))).comp
    MulEquiv.piUnits.toMonoidHom

noncomputable def b0UnipPart {k : Type} [Field k] {r m : ℕ} :
    (b0Ring k r m)ˣ →* unipB k r m where
  toFun u :=
    let c0 := b0ConstUnits u
    let cu : (b0Ring k r m)ˣ :=
      ⟨fun i => truncMk k r m (pck k m (c0 i).val),
       fun i => truncMk k r m (pck k m (c0 i)⁻¹.val),
       by funext i; change truncMk k r m (pck k m (c0 i).val) *
            truncMk k r m (pck k m (c0 i)⁻¹.val) = 1
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one],
       by funext i; change truncMk k r m (pck k m (c0 i)⁻¹.val) *
            truncMk k r m (pck k m (c0 i).val) = 1
          rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]⟩
    ⟨cu⁻¹ * u, fun i => by
      have hc0 : evalConstT k r m (u.val i) = MvPolynomial.C (c0 i).val := by
        rcases (polyS_isUnit_iff _).mp
          ((MulEquiv.piUnits u i).isUnit.map (evalConstT k r m)) with ⟨v, hv⟩
        have hv' : evalConstT k r m (u.val i) = MvPolynomial.C v.val := hv
        change evalConstT k r m (u.val i) =
          MvPolynomial.C (MvPolynomial.constantCoeff (evalConstT k r m (u.val i)))
        rw [hv', MvPolynomial.constantCoeff_C]
      change evalConstT k r m (truncMk k r m (pck k m (c0 i)⁻¹.val) * u.val i) = 1
      rw [map_mul, hc0]
      have hcc : evalConstT k r m (truncMk k r m (pck k m (c0 i)⁻¹.val)) = MvPolynomial.C (c0 i)⁻¹.val := by
        change Polynomial.eval (0 : PolyS k m) (Polynomial.C (MvPolynomial.C (c0 i)⁻¹.val)) = _
        exact Polynomial.eval_C
      rw [hcc, ← map_mul, Units.inv_mul, map_one]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext; funext i
    change truncMk k r m (pck k m (b0ConstUnits (1 : (b0Ring k r m)ˣ) i)⁻¹.val) * 1 = 1
    rw [map_one, Pi.one_apply, inv_one, Units.val_one, map_one]
    exact show truncMk k r m 1 * truncMk k r m 1 = truncMk k r m 1 by rw [← map_mul, one_mul]
  map_mul' u v := by
    apply Subtype.ext; apply Units.ext; funext i
    change truncMk k r m (pck k m (b0ConstUnits (u * v) i)⁻¹.val) * (u.val i * v.val i) =
      (truncMk k r m (pck k m (b0ConstUnits u i)⁻¹.val) * u.val i) *
      (truncMk k r m (pck k m (b0ConstUnits v i)⁻¹.val) * v.val i)
    rw [map_mul, Pi.mul_apply, mul_inv, Units.val_mul, map_mul, map_mul]
    ring

noncomputable def nodeU1 {k : Type} [Field k] {r m : ℕ} (i : Fin (r + 2)) :
    (b0Ring k r m × Bnodes k r m)ˣ →* kˣ :=
  (polySUnitsEquiv m).toMonoidHom.comp <|
    (Units.map (RingHom.fst (PolyS k m) (PolyS k m)).toMonoidHom).comp <|
      (Pi.evalMonoidHom (fun _ => (PolyS k m × PolyS k m)ˣ) i).comp <|
        MulEquiv.piUnits.toMonoidHom.comp
          (Units.map (RingHom.snd (b0Ring k r m) (Bnodes k r m)).toMonoidHom)

noncomputable def nodeU2 {k : Type} [Field k] {r m : ℕ} (i : Fin (r + 2)) :
    (b0Ring k r m × Bnodes k r m)ˣ →* kˣ :=
  (polySUnitsEquiv m).toMonoidHom.comp <|
    (Units.map (RingHom.snd (PolyS k m) (PolyS k m)).toMonoidHom).comp <|
      (Pi.evalMonoidHom (fun _ => (PolyS k m × PolyS k m)ˣ) i).comp <|
        MulEquiv.piUnits.toMonoidHom.comp
          (Units.map (RingHom.snd (b0Ring k r m) (Bnodes k r m)).toMonoidHom)

noncomputable def b0CU {k : Type} [Field k] {r m : ℕ} (i : Fin (r + 2)) :
    (b0Ring k r m × Bnodes k r m)ˣ →* kˣ :=
  (Pi.evalMonoidHom _ i).comp
    (b0ConstUnits.comp (Units.map (RingHom.fst (b0Ring k r m) (Bnodes k r m)).toMonoidHom))

noncomputable def qNode {k : Type} [Field k] {r m : ℕ} (i : Fin (r + 2)) :
    (b0Ring k r m × Bnodes k r m)ˣ →* kˣ :=
  (b0CU i)⁻¹ * (nodeU1 i * (nodeU2 i)⁻¹)

noncomputable def milnorProdHom {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    (b0Ring k r m × Bnodes k r m)ˣ →*
      (Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → PolyS k m) :=
  MonoidHom.prod
    (MonoidHom.pi fun j => qNode j.succ * (qNode 0)⁻¹)
    ((unipLogHom (c := c) hchar).comp
      (b0UnipPart.comp (Units.map (RingHom.fst (b0Ring k r m) (Bnodes k r m)).toMonoidHom)))

lemma milnorProdHom_surjective {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    Function.Surjective (milnorProdHom (k := k) (r := r) (m := m) (c := c) hchar) := by
  rintro ⟨g, z⟩
  obtain ⟨u, hu⟩ := unipLogHom_surjective (c := c) hchar z
  let cg : Fin (r + 2) → kˣ := Fin.cons (α := fun _ => kˣ) (1 : kˣ) g
  let node : Bnodes k r m := fun i => (MvPolynomial.C (cg i).val, 1)
  let nodeU : (Bnodes k r m)ˣ :=
    ⟨node, fun i => (MvPolynomial.C (cg i)⁻¹.val, 1),
     by funext i; apply Prod.ext
        · change MvPolynomial.C _ * MvPolynomial.C _ = 1; rw [← map_mul, Units.mul_inv, map_one]
        · exact one_mul 1,
     by funext i; apply Prod.ext
        · change MvPolynomial.C _ * MvPolynomial.C _ = 1; rw [← map_mul, Units.inv_mul, map_one]
        · exact one_mul 1⟩
  let w : (b0Ring k r m × Bnodes k r m)ˣ := MulEquiv.prodUnits.symm (u.val, nodeU)
  have hc0 : ∀ i, b0ConstUnits u.val i = 1 := fun i => by
    apply Units.ext
    change MvPolynomial.constantCoeff (evalConstT k r m (u.val.val i)) = 1
    rw [u.property i, map_one]
  refine ⟨w, ?_⟩
  apply Prod.ext
  · funext j
    have hcu : ∀ i, b0CU i w = 1 := hc0
    have hn1 : ∀ i, nodeU1 i w = cg i := fun i =>
      Units.ext (MvPolynomial.constantCoeff_C (σ := Fin m) (R := k) (cg i).val)
    have hn2 : ∀ i, nodeU2 i w = 1 := fun i =>
      Units.ext (map_one (MvPolynomial.constantCoeff (σ := Fin m) (R := k)))
    change (b0CU j.succ w)⁻¹ * (nodeU1 j.succ w * (nodeU2 j.succ w)⁻¹) *
      ((b0CU 0 w)⁻¹ * (nodeU1 0 w * (nodeU2 0 w)⁻¹))⁻¹ = g j
    rw [hcu j.succ, hcu 0, hn1 j.succ, hn1 0, hn2 j.succ, hn2 0]
    have h1 : cg j.succ = g j := Fin.cons_succ (α := fun _ => kˣ) (1 : kˣ) g j
    have h0 : cg 0 = 1 := Fin.cons_zero (α := fun _ => kˣ) (1 : kˣ) g
    rw [h1, h0]
    simp only [inv_one, one_mul, mul_one]
  · have hb0 : b0UnipPart u.val = u := by
      apply Subtype.ext; apply Units.ext; funext i
      change truncMk k r m (pck k m (b0ConstUnits u.val i)⁻¹.val) * u.val.val i = u.val.val i
      rw [hc0 i, inv_one, Units.val_one, map_one]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (u.val.val i)
      rw [← hp]
      change truncMk k r m 1 * truncMk k r m p = truncMk k r m p
      rw [← map_mul, one_mul]
    change unipLogHom hchar (b0UnipPart u.val) = z
    rw [hb0, hu]

noncomputable def condUnitsEquiv {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) :
    (NormRing k r m ⧸ conductor k r m c)ˣ ≃* (b0Ring k r m × Bnodes k r m)ˣ :=
  let e := condQuotEquiv (k := k) (r := r) (m := m) (c := c) hc
  { toFun := fun u =>
      ⟨e u.val, e u⁻¹.val, by rw [← map_mul, u.mul_inv, map_one],
        by rw [← map_mul, u.inv_mul, map_one]⟩
    invFun := fun v =>
      ⟨e.symm v.val, e.symm v⁻¹.val, by rw [← map_mul, v.mul_inv, map_one],
        by rw [← map_mul, v.inv_mul, map_one]⟩
    left_inv := fun u => Units.ext (e.symm_apply_apply u.val)
    right_inv := fun v => Units.ext (e.apply_symm_apply v.val)
    map_mul' := fun u v => Units.ext (map_mul e u.val v.val) }

def fstUnits {R S : Type} [Monoid R] [Monoid S] (u : (R × S)ˣ) : Rˣ :=
  ⟨u.val.1, u⁻¹.val.1, congr_arg Prod.fst u.mul_inv, congr_arg Prod.fst u.inv_mul⟩

set_option maxHeartbeats 400000 in
lemma milnorProdHom_ker_eq {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (hchar : ringChar k = 0 ∨ r < ringChar k) :
    (milnorProdHom (k := k) (r := r) (m := m) (c := c) hchar).ker =
      (milnorSubgroup k r m c).map
        (condUnitsEquiv (k := k) (r := r) (m := m) (c := c) hc).toMonoidHom := by
  let eC := condQuotEquiv (k := k) (r := r) (m := m) (c := c) hc
  let eU := condUnitsEquiv (k := k) (r := r) (m := m) (c := c) hc
  have hproj_eq : ∀ b : NormRing k r m, eC (Ideal.Quotient.mk (conductor k r m c) b) = projB k r m c b :=
    fun _ => rfl
  ext w
  constructor
  · intro hw
    rw [MonoidHom.mem_ker] at hw
    let w0 : (b0Ring k r m)ˣ := Units.map (RingHom.fst (b0Ring k r m) (Bnodes k r m)).toMonoidHom w
    let wn : (Bnodes k r m)ˣ := Units.map (RingHom.snd (b0Ring k r m) (Bnodes k r m)).toMonoidHom w
    let c0 : Fin (r + 2) → kˣ := fun i => b0CU i w
    let n1 : Fin (r + 2) → kˣ := fun i => nodeU1 i w
    let n2 : Fin (r + 2) → kˣ := fun i => nodeU2 i w
    let v : kˣ := (qNode 0 w)⁻¹
    have hq_const : ∀ i : Fin (r + 2), (c0 i)⁻¹ * (n1 i * (n2 i)⁻¹) = v⁻¹ := fun i => by
      cases i using Fin.cases with
      | zero => simp [v, qNode, c0, n1, n2]
      | succ j =>
        have hgj : qNode j.succ w * (qNode 0 w)⁻¹ = 1 := congr_fun (congr_arg Prod.fst hw) j
        simpa [v, qNode, c0, n1, n2] using mul_inv_eq_one.mp hgj
    let bU : (NormRing k r m)ˣ :=
      ⟨(fun i => C (MvPolynomial.C (c0 i).val), C (MvPolynomial.C v.val)),
       (fun i => C (MvPolynomial.C (c0 i)⁻¹.val), C (MvPolynomial.C v⁻¹.val)),
       by apply Prod.ext
          · funext i; change C (MvPolynomial.C _) * C (MvPolynomial.C _) = 1
            rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
          · change C (MvPolynomial.C _) * C (MvPolynomial.C _) = 1
            rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one],
       by apply Prod.ext
          · funext i; change C (MvPolynomial.C _) * C (MvPolynomial.C _) = 1
            rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
          · change C (MvPolynomial.C _) * C (MvPolynomial.C _) = 1
            rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]⟩
    have hu_mem : b0UnipPart w0 ∈ unipA k r m c := by
      rw [← unipLogHom_ker hc hchar, MonoidHom.mem_ker]
      exact congr_arg Prod.snd hw
    have ha0 : (b0UnipPart w0).val.val ∈ a0Ring k r m c := hu_mem
    have ha0_inv : (b0UnipPart w0)⁻¹.val.val ∈ a0Ring k r m c := (unipA k r m c).inv_mem hu_mem
    let nodeVal : Fin (r + 2) → PolyS k m := fun i => MvPolynomial.C (n2 i * v⁻¹).val
    let nodeInv : Fin (r + 2) → PolyS k m := fun i => MvPolynomial.C (n2 i * v⁻¹)⁻¹.val
    obtain ⟨a1, ha1_mem, ha1_proj⟩ := (projB_mem_curve_iff hc
      ((b0UnipPart w0).val.val, fun i => (nodeVal i, nodeVal i))).mpr ⟨ha0, fun _ => rfl⟩
    obtain ⟨a2, ha2_mem, ha2_proj⟩ := (projB_mem_curve_iff hc
      ((b0UnipPart w0)⁻¹.val.val, fun i => (nodeInv i, nodeInv i))).mpr ⟨ha0_inv, fun _ => rfl⟩
    have ha_mul : Ideal.Quotient.mk (conductorA k r m c) ⟨a1, ha1_mem⟩ *
        Ideal.Quotient.mk (conductorA k r m c) ⟨a2, ha2_mem⟩ = 1 := by
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      show a1 * a2 - 1 ∈ conductor k r m c
      rw [← projB_eq_zero_iff hc, map_sub, map_mul, map_one, ha1_proj, ha2_proj]
      apply Prod.ext
      · change (b0UnipPart w0).val.val * (b0UnipPart w0)⁻¹.val.val - 1 = 0
        have h1 : (b0UnipPart w0).val.val * (b0UnipPart w0)⁻¹.val.val = 1 :=
          congr_arg Units.val (mul_inv_cancel (b0UnipPart w0).val)
        rw [h1, sub_self]
      · funext i; apply Prod.ext <;>
        · change MvPolynomial.C (n2 i * v⁻¹).val * MvPolynomial.C (n2 i * v⁻¹)⁻¹.val - 1 = 0
          rw [← map_mul, Units.mul_inv, map_one, sub_self]
    let aU : (curveRing k r m c ⧸ conductorA k r m c)ˣ :=
      ⟨Ideal.Quotient.mk _ ⟨a1, ha1_mem⟩, Ideal.Quotient.mk _ ⟨a2, ha2_mem⟩,
       ha_mul, by
         rw [← map_mul, show (⟨a2, ha2_mem⟩ : curveRing k r m c) * ⟨a1, ha1_mem⟩ =
           ⟨a1, ha1_mem⟩ * ⟨a2, ha2_mem⟩ from Subtype.ext (mul_comm _ _), map_mul, ha_mul]⟩
    refine ⟨Units.map (Ideal.Quotient.mk (conductor k r m c)).toMonoidHom bU *
        Units.map (condInclA k r m c).toMonoidHom aU,
      Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨bU, rfl⟩) (Subgroup.mem_sup_right ⟨aU, rfl⟩), ?_⟩
    apply Units.ext
    change eC (Ideal.Quotient.mk _ bU.val * Ideal.Quotient.mk _ a1) = w.val
    rw [map_mul, hproj_eq, hproj_eq, ha1_proj]
    apply Prod.ext
    · funext i
      change truncMk k r m (C (MvPolynomial.C (c0 i).val)) *
        (truncMk k r m (pck k m (c0 i)⁻¹.val) * w0.val i) = w0.val i
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (w0.val i)
      rw [← hp]
      change truncMk k r m (C (MvPolynomial.C (c0 i).val)) *
        (truncMk k r m (C (MvPolynomial.C (c0 i)⁻¹.val)) * truncMk k r m p) = truncMk k r m p
      rw [← map_mul, ← map_mul, ← mul_assoc, ← map_mul, ← map_mul, Units.mul_inv,
        map_one, map_one, one_mul]
    · funext i
      have hn1_eq : (w.val.2 i).1 = MvPolynomial.C (n1 i).val := by
        rcases (polyS_isUnit_iff _).mp
          ((MulEquiv.piUnits wn i).isUnit.map (RingHom.fst (PolyS k m) (PolyS k m))) with ⟨u, hu⟩
        have hu' : (w.val.2 i).1 = MvPolynomial.C u.val := hu
        change (w.val.2 i).1 = MvPolynomial.C (MvPolynomial.constantCoeff (w.val.2 i).1)
        rw [hu', MvPolynomial.constantCoeff_C]
      have hn2_eq : (w.val.2 i).2 = MvPolynomial.C (n2 i).val := by
        rcases (polyS_isUnit_iff _).mp
          ((MulEquiv.piUnits wn i).isUnit.map (RingHom.snd (PolyS k m) (PolyS k m))) with ⟨u, hu⟩
        have hu' : (w.val.2 i).2 = MvPolynomial.C u.val := hu
        change (w.val.2 i).2 = MvPolynomial.C (MvPolynomial.constantCoeff (w.val.2 i).2)
        rw [hu', MvPolynomial.constantCoeff_C]
      apply Prod.ext
      · dsimp only [projB, bU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, nodeVal,
          Prod.snd_mul, Pi.mul_apply, Prod.fst_mul, eval_C]
        rw [eval_C, hn1_eq, ← map_mul]; congr 1
        have hqi := hq_const i
        have : c0 i * (n2 i * v⁻¹) = n1 i := by
          rw [← hqi, mul_left_comm (n2 i) (c0 i)⁻¹, mul_inv_cancel_left,
            mul_comm (n1 i) (n2 i)⁻¹, mul_inv_cancel_left]
        exact congr_arg Units.val this
      · dsimp only [projB, bU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, nodeVal,
          Prod.snd_mul, Pi.mul_apply, eval_C]
        rw [eval_C, hn2_eq, ← map_mul]; congr 1
        have : v * (n2 i * v⁻¹) = n2 i := by
          rw [mul_left_comm v (n2 i), mul_inv_cancel, mul_one]
        exact congr_arg Units.val this
  · rintro ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker]
    have hsub : milnorSubgroup k r m c ≤
        ((milnorProdHom (c := c) hchar).comp eU.toMonoidHom).ker := by
      refine sup_le ?_ ?_
      · rintro _ ⟨bU, rfl⟩
        rw [MonoidHom.mem_ker]
        have hb1 : ∀ i, ∃ u : kˣ, bU.val.1 i = C (MvPolynomial.C u.val) := fun i =>
          (poly_polyS_isUnit_iff _).mp
            ⟨⟨bU.val.1 i, bU⁻¹.val.1 i,
              congr_fun (congr_arg Prod.fst bU.mul_inv) i,
              congr_fun (congr_arg Prod.fst bU.inv_mul) i⟩, rfl⟩
        choose u1 hu1 using hb1
        rcases (poly_polyS_isUnit_iff bU.val.2).mp
          ⟨⟨bU.val.2, bU⁻¹.val.2,
            congr_arg Prod.snd bU.mul_inv,
            congr_arg Prod.snd bU.inv_mul⟩, rfl⟩ with ⟨u2, hu2⟩
        let wb := eU (Units.map (Ideal.Quotient.mk _).toMonoidHom bU)
        have hc0 : ∀ i, b0CU i wb = u1 i := fun i => by
          apply Units.ext
          change MvPolynomial.constantCoeff ((bU.val.1 i).eval 0) = (u1 i).val
          simp [hu1 i]
        have hn1 : ∀ i, nodeU1 i wb = u1 i := fun i => by
          apply Units.ext
          change MvPolynomial.constantCoeff ((bU.val.1 i).eval 1) = (u1 i).val
          simp [hu1 i]
        have hn2 : ∀ i, nodeU2 i wb = u2 := fun i => by
          apply Units.ext
          change MvPolynomial.constantCoeff (bU.val.2.eval (MvPolynomial.C (c i))) = u2.val
          simp [hu2]
        apply Prod.ext
        · funext j
          change qNode j.succ wb * (qNode 0 wb)⁻¹ = 1
          simp [qNode, hc0, hn1, hn2]
        · change unipLogHom hchar (b0UnipPart (Units.map (RingHom.fst (b0Ring k r m) (Bnodes k r m)).toMonoidHom wb)) = 1
          have h1 : b0UnipPart (Units.map (RingHom.fst (b0Ring k r m) (Bnodes k r m)).toMonoidHom wb) = 1 := by
            apply Subtype.ext; apply Units.ext; funext i
            change truncMk k r m (pck k m (b0CU i wb)⁻¹.val) * truncMk k r m (bU.val.1 i) = 1
            rw [hc0 i, hu1 i, ← map_mul]
            change truncMk k r m (C (MvPolynomial.C (u1 i)⁻¹.val) * C (MvPolynomial.C (u1 i).val)) = 1
            rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, map_one]
          rw [h1, map_one]
      · rintro _ ⟨aU, rfl⟩
        rw [MonoidHom.mem_ker]
        obtain ⟨⟨a, ha⟩, hqa⟩ := Ideal.Quotient.mk_surjective aU.val
        have hmem_a := (projB_mem_curve_iff hc (projB k r m c a)).mp ⟨a, ha, rfl⟩
        let wa := eU (Units.map (condInclA k r m c).toMonoidHom aU)
        have hwa_val : wa.val = projB k r m c a := by
          change eC (condInclA k r m c aU.val) = projB k r m c a
          rw [← hqa]; rfl
        have hc0_const : ∀ i, b0CU i wa = b0CU 0 wa := fun i => by
          rcases hmem_a.1 with ⟨F, hF⟩
          apply Units.ext
          change MvPolynomial.constantCoeff (evalConstT k r m (wa.val.1 i)) =
            MvPolynomial.constantCoeff (evalConstT k r m (wa.val.1 0))
          rw [hwa_val, ← hF, evalConstT_eq_coeffT_zero, evalConstT_eq_coeffT_zero,
            coeffT_ev0Hom c F i ⟨0, Nat.zero_lt_succ r⟩,
            coeffT_ev0Hom c F 0 ⟨0, Nat.zero_lt_succ r⟩]
          have hdeg0 := homogSlice_natDegree_le F 0
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)]
          simp
        have hdiag_u : ∀ i, nodeU1 i wa = nodeU2 i wa := fun i => by
          apply Units.ext
          change MvPolynomial.constantCoeff (wa.val.2 i).1 =
            MvPolynomial.constantCoeff (wa.val.2 i).2
          rw [hwa_val, hmem_a.2 i]
        apply Prod.ext
        · funext j
          change qNode j.succ wa * (qNode 0 wa)⁻¹ = 1
          simp [qNode, hdiag_u, hc0_const j.succ]
        · have hmem_u : b0UnipPart (fstUnits wa) ∈ unipA k r m c := by
            show (b0UnipPart (fstUnits wa)).val.val ∈ a0Ring k r m c
            have hcu_mem : (fun i => truncMk k r m (pck k m (b0CU i wa)⁻¹.val)) ∈ a0Ring k r m c := by
              refine ⟨MvPolynomial.C (MvPolynomial.C (b0CU 0 wa)⁻¹.val), ?_⟩
              funext i; rw [ev0Hom_C, hc0_const i]; rfl
            have hw_mem : (fstUnits wa).val ∈ a0Ring k r m c := by
              change wa.val.1 ∈ a0Ring k r m c
              rw [hwa_val]; exact hmem_a.1
            exact (a0Ring k r m c).mul_mem hcu_mem hw_mem
          have hlog1 : unipLogHom (c := c) hchar (b0UnipPart (fstUnits wa)) = 1 :=
            MonoidHom.mem_ker.mp ((unipLogHom_ker hc hchar).symm ▸ hmem_u)
          exact hlog1
    exact hsub hx

noncomputable def milnorCokerEquiv {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (hchar : ringChar k = 0 ∨ r < ringChar k) :
    milnorCoker k r m c ≃*
      (Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → PolyS k m) :=
  let eU := condUnitsEquiv (k := k) (r := r) (m := m) (c := c) hc
  let φ := (milnorProdHom (c := c) hchar).comp eU.toMonoidHom
  have hker : φ.ker = milnorSubgroup k r m c := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hmem : eU x ∈ (milnorProdHom (c := c) hchar).ker ↔ x ∈ milnorSubgroup k r m c := by
      rw [milnorProdHom_ker_eq hc hchar]
      exact ⟨fun ⟨y, hy, hyx⟩ => eU.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    exact hmem
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((milnorProdHom_surjective hchar).comp eU.surjective))

end MilnorCoker

section PolyExt

noncomputable def targetMapSucc (k : Type) [Field k] (r m : ℕ) :
    (Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → PolyS k m) →*
      (Fin (r + 1) → kˣ) × Multiplicative (Fin ((r + 1).choose 2) → PolyS k (m + 1)) :=
  let ρ : PolyS k m →+ PolyS k (m + 1) :=
    (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toAddMonoidHom
  { toFun := fun p => (p.1, Multiplicative.ofAdd fun idx => ρ (Multiplicative.toAdd p.2 idx))
    map_one' := Prod.ext rfl (Multiplicative.toAdd.injective (funext fun _ => map_zero ρ))
    map_mul' := fun _ _ => Prod.ext rfl (Multiplicative.toAdd.injective (funext fun _ => map_add ρ _ _)) }

lemma mapNormSucc_mem_conductor {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) {b : NormRing k r m} (hb : b ∈ conductor k r m c) :
    mapNormSucc k r m b ∈ conductor k r (m + 1) c := by
  rw [conductor_iff hc] at hb ⊢
  let ρ : PolyS k m →+* PolyS k (m + 1) :=
    (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
  let pρ := Polynomial.mapRingHom ρ
  constructor
  · intro i
    rcases hb.1 i with ⟨q, hq⟩
    refine ⟨pρ q, ?_⟩
    change pρ (b.1 i) = (X - 1) * X ^ (r + 1) * pρ q
    rw [hq, map_mul, map_mul, map_sub, map_pow]
    simp [pρ]
  · rcases hb.2 with ⟨q, hq⟩
    refine ⟨pρ q, ?_⟩
    change pρ b.2 = (∏ i : Fin (r + 2), (X - C (MvPolynomial.C (c i)))) * pρ q
    rw [hq, map_mul, map_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    simp [pρ, ρ]

lemma mapNormSucc_mem_curve {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    {a : NormRing k r m} (ha : a ∈ curveRing k r m c) :
    mapNormSucc k r m a ∈ curveRing k r (m + 1) c := by
  rcases ha with ⟨F, rfl⟩
  let ρ : PolyS k m →+* PolyS k (m + 1) :=
    (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
  refine ⟨MvPolynomial.map ρ F, ?_⟩
  have hcomp : (mapNormSucc k r m).comp (OMA.S_mo_370724.normHom k r m c) =
      (OMA.S_mo_370724.normHom k r (m + 1) c).comp (MvPolynomial.map ρ) := by
    refine MvPolynomial.ringHom_ext (R := PolyS k m) (σ := Fin 2) (fun s => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, normHom_C]
      apply Prod.ext
      · funext i; simp [mapNormSucc, ρ]
      · simp [mapNormSucc, ρ]
    · fin_cases j
      · simp only [RingHom.comp_apply, Fin.isValue, Fin.zero_eta, MvPolynomial.map_X, normHom_X0]
        apply Prod.ext
        · funext i; simp [mapNormSucc, ρ]
        · simp [mapNormSucc, ρ]
      · simp only [RingHom.comp_apply, Fin.isValue, Fin.mk_one, MvPolynomial.map_X, normHom_X1]
        apply Prod.ext
        · funext i; simp [mapNormSucc]
        · simp [mapNormSucc]
  exact (congr_fun (congr_arg DFunLike.coe hcomp) F).symm

noncomputable def mapCondQuotSucc {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) :
    (NormRing k r m ⧸ conductor k r m c) →+*
      (NormRing k r (m + 1) ⧸ conductor k r (m + 1) c) :=
  Ideal.Quotient.lift (conductor k r m c)
    ((Ideal.Quotient.mk (conductor k r (m + 1) c)).comp (mapNormSucc k r m))
    (fun _ hb => Ideal.Quotient.eq_zero_iff_mem.mpr (mapNormSucc_mem_conductor hc hb))

set_option maxHeartbeats 400000 in
lemma mapCondQuotSucc_comm {k : Type} [Field k] {r m : ℕ} {c : Fin (r + 2) → k}
    (hc : Function.Injective c) (hchar : ringChar k = 0 ∨ r < ringChar k)
    (x : (NormRing k r m ⧸ conductor k r m c)ˣ) :
    milnorCokerEquiv hc hchar (QuotientGroup.mk (Units.map (mapCondQuotSucc hc).toMonoidHom x)) =
      targetMapSucc k r m (milnorCokerEquiv hc hchar (QuotientGroup.mk x)) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.val
  let ρ : PolyS k m →+* PolyS k (m + 1) :=
    (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
  let pρ := Polynomial.mapRingHom ρ
  let tρ : truncRing k r m →+* truncRing k r (m + 1) :=
    Ideal.Quotient.lift _ ((truncMk k r (m + 1)).comp pρ) (by
      intro p hp
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      exact ⟨pρ q, by simp [pρ]⟩)
  have hρ_C : ∀ a : k, ρ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [ρ]
  have hρ_const : ∀ s : PolyS k m,
      MvPolynomial.constantCoeff (ρ s) = MvPolynomial.constantCoeff s := fun s => by
    have h : MvPolynomial.constantCoeff.comp ρ = MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [ρ]
    exact congr_fun (congr_arg DFunLike.coe h) s
  have htρ_coeff : ∀ (d : Fin (r + 1)) (t : truncRing k r m),
      coeffT d (tρ t) = ρ (coeffT d t) := fun d t => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    change (p.map ρ).coeff d.val = ρ (p.coeff d.val)
    exact Polynomial.coeff_map ρ d.val
  have htρ_log : ∀ (t : truncRing k r m), tρ (truncLogT t) = truncLogT (tρ t) := fun t => by
    rw [truncLogT_eq_sum, map_sum, truncLogT_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    congr 1
    change truncMk k r (m + 1) (pρ (pck k m _)) = truncMk k r (m + 1) (pck k (m + 1) _)
    congr 1; simp [pρ, ρ]
  have htρ_eval0 : ∀ (t : truncRing k r m),
      evalConstT k r (m + 1) (tρ t) = ρ (evalConstT k r m t) := fun t => by
    rw [evalConstT_eq_coeffT_zero, evalConstT_eq_coeffT_zero, htρ_coeff]
  have hρ_rem : ∀ (w : b0Ring k r m) (idx : UnipIdx r),
      lagrangeRem c (fun i => tρ (w i)) idx = ρ (lagrangeRem c w idx) := fun w idx => by
    simp only [lagrangeRem, htρ_coeff, map_sub]
    congr 1
    unfold lagrangeK
    rw [eval_finsetSum, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, map_mul, map_prod, map_sub,
      hρ_C]
  have hpb : projB k r (m + 1) c (mapNormSucc k r m b) =
      (fun i => tρ ((projB k r m c b).1 i),
       fun i => (ρ ((projB k r m c b).2 i).1, ρ ((projB k r m c b).2 i).2)) := by
    apply Prod.ext
    · funext i; rfl
    · funext i; apply Prod.ext
      · change ((b.1 i).map ρ).eval 1 = ρ ((b.1 i).eval 1)
        rw [← map_one ρ, Polynomial.eval_map_apply]
      · change (b.2.map ρ).eval (MvPolynomial.C (c i)) = ρ (b.2.eval (MvPolynomial.C (c i)))
        rw [← hρ_C (c i), Polynomial.eval_map_apply]
  let xL := condUnitsEquiv (k := k) (r := r) (m := m + 1) (c := c) hc
    (Units.map (mapCondQuotSucc hc).toMonoidHom x)
  let xR := condUnitsEquiv (k := k) (r := r) (m := m) (c := c) hc x
  have hval_l : xL.val =
      (fun i => tρ ((projB k r m c b).1 i),
       fun i => (ρ ((projB k r m c b).2 i).1, ρ ((projB k r m c b).2 i).2)) := by
    change condQuotEquiv hc (mapCondQuotSucc hc x.val) = _
    rw [← hb]; exact hpb
  have hval_r : xR.val = projB k r m c b := by
    change condQuotEquiv hc x.val = _; rw [← hb]; rfl
  have hc0_eq : ∀ i, b0CU i xL = b0CU i xR := fun i => by
    apply Units.ext
    change MvPolynomial.constantCoeff (evalConstT k r (m + 1) (xL.val.1 i)) =
      MvPolynomial.constantCoeff (evalConstT k r m (xR.val.1 i))
    rw [hval_l, hval_r, htρ_eval0, hρ_const]
  have hn1_eq : ∀ i, nodeU1 i xL = nodeU1 i xR := fun i => by
    apply Units.ext
    change MvPolynomial.constantCoeff (xL.val.2 i).1 = MvPolynomial.constantCoeff (xR.val.2 i).1
    rw [hval_l, hval_r, hρ_const]
  have hn2_eq : ∀ i, nodeU2 i xL = nodeU2 i xR := fun i => by
    apply Units.ext
    change MvPolynomial.constantCoeff (xL.val.2 i).2 = MvPolynomial.constantCoeff (xR.val.2 i).2
    rw [hval_l, hval_r, hρ_const]
  apply Prod.ext
  · funext j
    change qNode j.succ xL * (qNode 0 xL)⁻¹ = qNode j.succ xR * (qNode 0 xR)⁻¹
    simp only [qNode, MonoidHom.mul_apply, MonoidHom.inv_apply, hc0_eq, hn1_eq, hn2_eq]
  · apply Multiplicative.toAdd.injective; funext idx
    let fL := fstUnits xL
    let fR := fstUnits xR
    change lagrangeRem c (fun i => truncLogT ((b0UnipPart fL).val.val i - 1)) _ =
      ρ (lagrangeRem c (fun i => truncLogT ((b0UnipPart fR).val.val i - 1)) _)
    have hlog_eq : (fun i => truncLogT ((b0UnipPart fL).val.val i - 1)) =
      fun i => tρ (truncLogT ((b0UnipPart fR).val.val i - 1)) := by
      funext i
      rw [htρ_log]
      congr 1
      change truncMk k r (m + 1) (pck k (m + 1) (b0CU i xL)⁻¹.val) * xL.val.1 i - 1 =
        tρ (truncMk k r m (pck k m (b0CU i xR)⁻¹.val) * xR.val.1 i - 1)
      rw [hc0_eq i, hval_l, hval_r, map_sub, map_one, map_mul]
      congr 2
      change truncMk k r (m + 1) (pck k (m + 1) _) = truncMk k r (m + 1) (pρ (pck k m _))
      congr 1; simp [pρ, ρ]
    rw [hlog_eq, hρ_rem]

end PolyExt

end OMA_P_370724

theorem OMA.solution : type_of% @OMA.S_mo_370724.main := by
  intro k _ r m c hc
  refine ⟨OMA_P_370724.conductor_iff hc, ?_, ?_⟩
  · intro hchar
    exact ⟨⟨OMA_P_370724.unipQuotEquiv hc hchar⟩, ⟨OMA_P_370724.milnorCokerEquiv hc hchar⟩⟩
  · intro hchar
    let e0 := OMA_P_370724.milnorCokerEquiv (k := k) (r := r) (m := m) (c := c) hc hchar
    let e1 := OMA_P_370724.milnorCokerEquiv (k := k) (r := r) (m := m + 1) (c := c) hc hchar
    let mapU := Units.map (OMA_P_370724.mapCondQuotSucc (k := k) (r := r) (m := m) (c := c) hc).toMonoidHom
    let f : OMA.S_mo_370724.milnorCoker k r m c →* OMA.S_mo_370724.milnorCoker k r (m + 1) c :=
      QuotientGroup.map _ _ mapU (by
        intro y hy
        have hle : OMA.S_mo_370724.milnorSubgroup k r m c ≤
            (OMA.S_mo_370724.milnorSubgroup k r (m + 1) c).comap mapU := sup_le
          (by
            rintro _ ⟨bU, rfl⟩
            exact Subgroup.mem_sup_left ⟨Units.map (OMA.S_mo_370724.mapNormSucc k r m).toMonoidHom bU, by
              apply Units.ext; rfl⟩)
          (by
            rintro _ ⟨aU, rfl⟩
            obtain ⟨⟨a, ha⟩, hqa⟩ := Ideal.Quotient.mk_surjective aU.val
            obtain ⟨⟨a', ha'⟩, hqa'⟩ := Ideal.Quotient.mk_surjective aU⁻¹.val
            have ha_s := OMA_P_370724.mapNormSucc_mem_curve ha
            have ha'_s := OMA_P_370724.mapNormSucc_mem_curve ha'
            have hmul1 : Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                ⟨OMA.S_mo_370724.mapNormSucc k r m a, ha_s⟩ *
                Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                ⟨OMA.S_mo_370724.mapNormSucc k r m a', ha'_s⟩ = 1 := by
              rw [← map_mul]
              have hmem : a * a' - 1 ∈ OMA.S_mo_370724.conductor k r m c := by
                have hq1 : Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r m c) (⟨a, ha⟩ * ⟨a', ha'⟩) = 1 := by
                  rw [map_mul, hqa, hqa', Units.mul_inv]
                have hq1' := congr_arg (OMA.S_mo_370724.condInclA k r m c) hq1
                exact Ideal.Quotient.eq_zero_iff_mem.mp (by
                  change OMA.S_mo_370724.condInclA k r m c
                    (Ideal.Quotient.mk _ (⟨a, ha⟩ * ⟨a', ha'⟩)) - 1 = 0
                  rw [hq1', map_one, sub_self])
              exact Ideal.Quotient.eq.mpr (by
                show OMA.S_mo_370724.mapNormSucc k r m a * OMA.S_mo_370724.mapNormSucc k r m a' - 1 ∈
                  OMA.S_mo_370724.conductor k r (m + 1) c
                simpa [map_sub, map_mul, map_one] using OMA_P_370724.mapNormSucc_mem_conductor hc hmem)
            let aU' : (OMA.S_mo_370724.curveRing k r (m + 1) c ⧸
                OMA.S_mo_370724.conductorA k r (m + 1) c)ˣ :=
              ⟨Ideal.Quotient.mk _ ⟨OMA.S_mo_370724.mapNormSucc k r m a, ha_s⟩,
               Ideal.Quotient.mk _ ⟨OMA.S_mo_370724.mapNormSucc k r m a', ha'_s⟩,
               hmul1, by
                 have hc' : Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                     ⟨OMA.S_mo_370724.mapNormSucc k r m a', ha'_s⟩ *
                     Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                     ⟨OMA.S_mo_370724.mapNormSucc k r m a, ha_s⟩ =
                     Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                     ⟨OMA.S_mo_370724.mapNormSucc k r m a, ha_s⟩ *
                     Ideal.Quotient.mk (OMA.S_mo_370724.conductorA k r (m + 1) c)
                     ⟨OMA.S_mo_370724.mapNormSucc k r m a', ha'_s⟩ := by
                   rw [← map_mul, ← map_mul]
                   congr 1; ext1; exact mul_comm _ _
                 exact hc'.trans hmul1⟩
            exact Subgroup.mem_sup_right ⟨aU', by
              apply Units.ext
              change OMA.S_mo_370724.condInclA k r (m + 1) c aU'.val =
                OMA_P_370724.mapCondQuotSucc hc (OMA.S_mo_370724.condInclA k r m c aU.val)
              rw [← hqa]; rfl⟩)
        exact hle hy)
    have hf_eq : e1.toMonoidHom.comp f = (OMA_P_370724.targetMapSucc k r m).comp e0.toMonoidHom := by
      apply MonoidHom.ext
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact OMA_P_370724.mapCondQuotSucc_comm hc hchar x
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x y hxy
      change QuotientGroup.mk (mapU x) = QuotientGroup.mk y
      congr 1; apply Units.ext
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.val
      exact (congr_arg (OMA_P_370724.mapCondQuotSucc hc) hb.symm).trans (hxy b hb)
    · intro hr0
      have hbi : Function.Bijective (OMA_P_370724.targetMapSucc k r m) := by
        subst hr0
        constructor
        · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
          exact Prod.ext (show a1 = a2 from congr_arg Prod.fst h)
            (Multiplicative.toAdd.injective (funext fun i => Fin.elim0 i))
        · rintro ⟨a, _⟩
          exact ⟨(a, 1), Prod.ext rfl (Multiplicative.toAdd.injective (funext fun i => Fin.elim0 i))⟩
      have hcomp_bi : Function.Bijective (e1.toMonoidHom.comp f) := by
        rw [hf_eq]; exact hbi.comp e0.bijective
      exact ⟨Function.Injective.of_comp (f := e1.toMonoidHom) hcomp_bi.1, fun y => by
        obtain ⟨x, hx⟩ := hcomp_bi.2 (e1 y)
        exact ⟨x, e1.injective hx⟩⟩
    · intro hr1
      let σ : OMA.S_mo_370724.PolyS k (m + 1) →+ OMA.S_mo_370724.PolyS k m :=
        (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 0)).toAddMonoidHom
      let retT : (Fin (r + 1) → kˣ) ×
          Multiplicative (Fin ((r + 1).choose 2) → OMA.S_mo_370724.PolyS k (m + 1)) →*
          (Fin (r + 1) → kˣ) ×
          Multiplicative (Fin ((r + 1).choose 2) → OMA.S_mo_370724.PolyS k m) :=
        { toFun := fun p => (p.1, Multiplicative.ofAdd fun idx => σ (Multiplicative.toAdd p.2 idx))
          map_one' := Prod.ext rfl (Multiplicative.toAdd.injective (funext fun _ => map_zero σ))
          map_mul' := fun _ _ => Prod.ext rfl (Multiplicative.toAdd.injective (funext fun _ => map_add σ _ _)) }
      have hret_t : retT.comp (OMA_P_370724.targetMapSucc k r m) = MonoidHom.id _ := by
        apply MonoidHom.ext
        intro p
        refine Prod.ext rfl ?_
        apply Multiplicative.toAdd.injective; funext idx
        have hcomp : (MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* OMA.S_mo_370724.PolyS k m)
            (Fin.snoc (MvPolynomial.X : Fin m → OMA.S_mo_370724.PolyS k m) 0)).comp
            (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom =
            RingHom.id (OMA.S_mo_370724.PolyS k m) := by
          refine MvPolynomial.ringHom_ext (R := k) (σ := Fin m) (A := OMA.S_mo_370724.PolyS k m)
            (fun a => by simp) (fun i => by simp)
        exact congr_fun (congr_arg DFunLike.coe hcomp) _
      refine ⟨⟨e0.symm.toMonoidHom.comp (retT.comp e1.toMonoidHom), ?_⟩, ?_⟩
      · apply MonoidHom.ext
        intro x
        change e0.symm (retT (e1 (f x))) = x
        have h1 : e1 (f x) = OMA_P_370724.targetMapSucc k r m (e0 x) :=
          DFunLike.congr_fun hf_eq x
        have h2 : retT (OMA_P_370724.targetMapSucc k r m (e0 x)) = e0 x :=
          congr_fun (congr_arg DFunLike.coe hret_t) (e0 x)
        rw [h1, h2, e0.symm_apply_apply]
      · intro hsurj
        have hpos : 0 < (r + 1).choose 2 := Nat.choose_pos (by omega : 2 ≤ r + 1)
        let idx0 : Fin ((r + 1).choose 2) := ⟨0, hpos⟩
        let bad : (Fin (r + 1) → kˣ) ×
            Multiplicative (Fin ((r + 1).choose 2) → OMA.S_mo_370724.PolyS k (m + 1)) :=
          (1, Multiplicative.ofAdd (fun idx => if idx = idx0 then MvPolynomial.X (Fin.last m) else 0))
        obtain ⟨x, hx⟩ := hsurj (e1.symm bad)
        have hfx : OMA_P_370724.targetMapSucc k r m (e0 x) = bad := by
          have h1 : e1 (f x) = OMA_P_370724.targetMapSucc k r m (e0 x) :=
            DFunLike.congr_fun hf_eq x
          rw [← h1, hx, e1.apply_symm_apply]
        have hcoord : MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))
            (Multiplicative.toAdd (e0 x).2 idx0) = MvPolynomial.X (Fin.last m) := by
          have := congr_fun (congr_arg (fun p => Multiplicative.toAdd p.2) hfx) idx0
          simpa [OMA_P_370724.targetMapSucc, bad] using this
        have heval_eq : ∀ p : OMA.S_mo_370724.PolyS k m,
            MvPolynomial.eval (Fin.snoc 0 (1 : k)) (MvPolynomial.rename Fin.castSucc p) =
            MvPolynomial.eval (Fin.snoc 0 (0 : k)) (MvPolynomial.rename Fin.castSucc p) := fun p => by
          have h1 : (MvPolynomial.eval (Fin.snoc (0 : Fin m → k) (1 : k))).comp
              (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom =
              (MvPolynomial.eval (Fin.snoc (0 : Fin m → k) (0 : k))).comp
              (MvPolynomial.rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp
            · intro i; simp
          exact congr_fun (congr_arg DFunLike.coe h1) p
        have hcontra := heval_eq (Multiplicative.toAdd (e0 x).2 idx0)
        rw [hcoord] at hcontra
        simp at hcontra
