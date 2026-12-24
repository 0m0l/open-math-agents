import OMAStatements.S_arxiv_1807_11126
import Mathlib

open Polynomial Finset
open OMA.S_arxiv_1807_11126

namespace OMA_H_S

theorem elemSym_eq {ι R : Type} [Fintype ι] [CommSemiring R] (x : ι → R) (m : ℕ) :
    elemSym x m = (Finset.univ.val.map x).esymm m := by
  rw [Finset.esymm_map_val]; rfl

theorem prod_coeff {R : Type} [CommRing R] {n : ℕ} (y : Fin (n+1) → R) (i : Fin (n+1)) (j : Fin (n+1)) :
    (∏ s : {s : Fin (n+1) // s ≠ i}, (X + C (y s.val))).coeff (n - j.val)
      = elemSym (fun s : {s : Fin (n+1) // s ≠ i} => y s.val) j.val := by
  have hc : Fintype.card {s : Fin (n+1) // s ≠ i} = n := by
    rw [Fintype.card_subtype_compl]; simp
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [elemSym_eq]
  have := Multiset.prod_X_add_C_coeff (Finset.univ.val.map (fun s : {s : Fin (n+1) // s ≠ i} => y s.val)) (k := n - j.val)
    (by simp [hc])
  rw [Multiset.map_map] at this
  rw [Finset.prod_eq_multiset_prod]
  simp only [Function.comp_def] at this
  rw [this]
  congr 1
  simp [hc]
  omega

theorem det_dom {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (x : Fin k → R) (hx : Function.Injective x) :
    Matrix.det (elemSymOmitMatrix x) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), (x p.1 - x p.2) := by
  cases k with
  | zero => simp
  | succ n =>
    have hprod : ∏ p ∈ Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2), (x p.1 - x p.2)
        = ∏ i : Fin (n+1), ∏ j ∈ Ioi i, (x i - x j) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext; simp
    rw [hprod]
    let M := elemSymOmitMatrix x
    have h : M * Matrix.of (fun (j l : Fin (n+1)) => (-x l) ^ (n - j.val))
        = Matrix.diagonal (fun i => ∏ s ∈ univ.erase i, (x s - x i)) := by
      ext i l
      rw [Matrix.mul_apply]
      have hdeg : (∏ s : {s : Fin (n+1) // s ≠ i}, (X + C (x s.val))).natDegree < n+1 := by
        refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
        refine (Finset.sum_le_sum fun s _ => (natDegree_X_add_C _).le).trans ?_
        simp [Fintype.card_subtype_compl]
      have hev : (∏ s : {s : Fin (n+1) // s ≠ i}, (X + C (x s.val))).eval (-x l)
          = ∑ j : Fin (n+1), M i j * (-x l) ^ (n - j.val) := by
        rw [eval_eq_sum_range' hdeg, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : n + 1 - 1 - j.val = n - j.val := by omega
        rw [this, prod_coeff]
        rfl
      simp only [Matrix.of_apply]
      rw [← hev, eval_prod]
      simp only [eval_add, eval_X, eval_C]
      have hsub : ∏ s : {s : Fin (n+1) // s ≠ i}, (-x l + x s.val) = ∏ s ∈ univ.erase i, (x s - x l) := by
        rw [← Finset.prod_subtype (univ.erase i) (p := fun s => s ≠ i) (by simp) (fun s => -x l + x s)]
        exact Finset.prod_congr rfl fun _ _ => by ring
      rw [hsub]
      by_cases hil : i = l
      · subst hil; simp
      · rw [Matrix.diagonal_apply_ne _ hil]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hil, mem_univ l⟩) (sub_self _)
    have hN : Matrix.of (fun (j l : Fin (n+1)) => (-x l) ^ (n - j.val))
        = (Matrix.projVandermonde (fun _ => 1) (fun i => -x i)).transpose := by
      ext j l
      simp [Matrix.projVandermonde_apply, Fin.val_rev]
    have hW : (Matrix.of (fun (j l : Fin (n+1)) => (-x l) ^ (n - j.val))).det
        = ∏ i : Fin (n+1), ∏ j ∈ Ioi i, (x j - x i) := by
      rw [hN, Matrix.det_transpose, Matrix.det_projVandermonde]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
    have hD : ∏ i : Fin (n+1), ∏ s ∈ univ.erase i, (x s - x i)
        = (∏ i : Fin (n+1), ∏ j ∈ Ioi i, (x i - x j)) * ∏ i : Fin (n+1), ∏ j ∈ Ioi i, (x j - x i) := by
      have h1 : ∀ i : Fin (n+1), univ.erase i = Iio i ∪ Ioi i := by
        intro i; ext s; simp [lt_or_lt_iff_ne]
      have h2 : ∀ i : Fin (n+1), ∏ s ∈ univ.erase i, (x s - x i)
          = (∏ s ∈ Iio i, (x s - x i)) * ∏ s ∈ Ioi i, (x s - x i) := by
        intro i
        rw [h1, Finset.prod_union]
        rw [Finset.disjoint_left]
        intro s hs ht
        simp only [mem_Iio, mem_Ioi] at hs ht
        exact lt_asymm hs ht
      rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_comm' (by simp)
    have h3 := congrArg Matrix.det h
    rw [Matrix.det_mul, hW, Matrix.det_diagonal, hD] at h3
    refine mul_right_cancel₀ ?_ h3
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun e => (mem_Ioi.mp hj).ne' (hx e)

theorem det_omit {k : ℕ} {R : Type} [CommRing R] (x : Fin k → R) :
    Matrix.det (elemSymOmitMatrix x) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), (x p.1 - x p.2) := by
  have := det_dom (R := MvPolynomial (Fin k) ℤ) (fun i => MvPolynomial.X i) (MvPolynomial.X_injective)
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) this
  rw [RingHom.map_det, map_prod] at this
  convert this using 2
  · ext i j
    simp [elemSymOmitMatrix, elemSym, map_sum, map_prod]
  · simp

theorem paths {S R : Type} [Fintype S] [DecidableEq S] [Semiring R] {k : ℕ} (M : Fin k → Matrix S S R) (i j : S) :
    (List.ofFn M).prod i j = ∑ I : Fin (k+1) → S,
      if I 0 = i ∧ I (Fin.last k) = j then (List.ofFn fun r => M r (I r.castSucc) (I r.succ)).prod else 0 := by
  induction k generalizing i with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [Matrix.one_apply, ite_and]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+2) => S)).sum_comp, Fintype.sum_prod_type]
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih, Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, List.ofFn_succ,
      List.prod_cons, Fin.castSucc_zero, ← Fin.succ_castSucc]
    symm
    rw [Finset.sum_eq_single i]
    · simp only [true_and, Finset.mul_sum, mul_ite, mul_zero]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_eq_single (I 0)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [hb]
    · simp

section
variable {A : Type} [Ring A] [Algebra ℂ A]

noncomputable def ψ0 : A[X] →+* (A[X])[X] :=
  eval₂RingHom' ((C : A[X] →+* (A[X])[X]).comp (C : A →+* A[X])) (C X * X) (fun a => by
    refine Commute.mul_right ?_ (commute_X _).symm
    show Commute (C (C a)) (C X)
    exact (show Commute (C a) (X : A[X]) from (commute_X _).symm).map C)

noncomputable def ψ : (A[X])[X] →+* (A[X])[X] :=
  eval₂RingHom' ψ0 X (fun a => (commute_X _).symm)

theorem ψ_mono (j d : ℕ) (a : A) :
    ψ (monomial j (monomial d a)) = monomial (d+j) (monomial d a) := by
  have h0 : ψ0 (monomial d a) = monomial d (monomial d a) := by
    have e1 : ψ0 (monomial d a) = C (C a) * (C X * X) ^ d := by
      unfold ψ0
      exact eval₂_monomial _ _
    rw [e1, (show Commute (C (X : A[X])) X from (commute_X _).symm).mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
  unfold ψ
  rw [eval₂RingHom']
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, eval₂_monomial]
  rw [h0, monomial_mul_X_pow]

theorem ψ_coeff (p : (A[X])[X]) (n d : ℕ) :
    ((ψ p).coeff n).coeff d = if d ≤ n then (p.coeff (n-d)).coeff d else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]; split_ifs <;> simp
  | monomial j q =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add, coeff_add, hq, hr]; split_ifs <;> simp
    | monomial e a =>
      rw [ψ_mono]
      simp only [coeff_monomial]
      by_cases h1 : e + j = n
      · by_cases h2 : e = d
        · subst h2
          have : e ≤ n := by omega
          have h3 : j = n - e := by omega
          simp [h1, this, ← h3, coeff_monomial]
        · simp only [h1, if_true, coeff_monomial, h2, if_false]
          split_ifs <;> simp [coeff_monomial, h2]
      · simp only [h1, if_false, coeff_zero]
        split_ifs with h3 h4 <;> try simp
        rw [coeff_monomial, if_neg]
        omega

variable {k : ℕ} (h e f : Fin k → A) (u c : Fin k → ℂ)

noncomputable def F (r : Fin k) (a b : Bool) : A :=
  match a, b with
  | true, true => c r • (1 : A) + ((2 : ℂ)⁻¹) • h r
  | false, false => c r • (1 : A) - ((2 : ℂ)⁻¹) • h r
  | true, false => e r
  | false, true => f r

noncomputable def al (r : Fin k) (a b : Bool) : A[X] := if a = b then 1 + C (u r • (1:A)) * X else 0
noncomputable def be (r : Fin k) (a b : Bool) : A[X] := if a = b then 1 - C (u r • (1:A)) * X else 0

noncomputable def T (r : Fin k) : Matrix (Bool × Bool) (Bool × Bool) ((A[X])[X]) :=
  Matrix.of fun s t => (C (al u r s.1 t.1) + C (C (F h e f c r s.1 t.1)) * X) *
    (C (be u r s.2 t.2) - C (C (F h e f c r s.2 t.2)) * X)

theorem ψ_C (p : A[X]) : ψ (C p) = ψ0 p := by
  unfold ψ; rw [eval₂RingHom']; simp
theorem ψ_X : ψ (X : (A[X])[X]) = X := by
  unfold ψ; rw [eval₂RingHom']; simp
theorem ψ0_C (a : A) : ψ0 (C a) = C (C a) := by
  unfold ψ0; rw [eval₂RingHom']; simp
theorem ψ0_X : ψ0 (X : A[X]) = C X * X := by
  unfold ψ0; rw [eval₂RingHom']; simp

theorem ψ_T (r : Fin k) (a b c' d' : Bool) :
    ψ (T h e f u c r (a, c') (b, d')) = slotFactor h e f u c r a b c' d' := by
  have h1 : ∀ a b, ψ (C (al u r a b) + C (C (F h e f c r a b)) * X)
      = C (if a = b then (1 : A[X]) else 0) + C (evalEntry h e f u c r a b) * X := by
    intro a b
    rw [map_add, map_mul, ψ_C, ψ_C, ψ_X, ψ0_C]
    cases a <;> cases b <;>
      simp [al, F, evalEntry, ψ0_C, ψ0_X, add_mul, mul_assoc, add_assoc, add_comm, add_left_comm]
  have h2 : ∀ a b, ψ (C (be u r a b) - C (C (F h e f c r a b)) * X)
      = C (if a = b then (1 : A[X]) else 0) - C (evalEntry h e f u c r a b) * X := by
    intro a b
    rw [map_sub, map_mul, ψ_C, ψ_C, ψ_X, ψ0_C]
    cases a <;> cases b <;>
      simp [be, F, evalEntry, ψ0_C, ψ0_X, add_mul, mul_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have e0 : T h e f u c r (a, c') (b, d') = (C (al u r a b) + C (C (F h e f c r a b)) * X) *
      (C (be u r c' d') - C (C (F h e f c r c' d')) * X) := rfl
  rw [e0, map_mul, h1, h2]
  rfl

theorem s11_eq : s11Poly h e f u c = ψ ((List.ofFn (T h e f u c)).prod (true,false) (true,false)
    - (List.ofFn (T h e f u c)).prod (true,false) (false,true)) := by
  have key : ∀ iE jE : Bool, ψ ((List.ofFn (T h e f u c)).prod (true,false) (iE, jE)) =
      ∑ I : Fin (k + 1) → Bool, ∑ J : Fin (k + 1) → Bool,
      if I 0 = true ∧ J 0 = false ∧ I ⟨k, Nat.lt_succ_self k⟩ = iE ∧ J ⟨k, Nat.lt_succ_self k⟩ = jE then
        (List.ofFn fun r : Fin k =>
          slotFactor h e f u c r (I r.castSucc) (I r.succ) (J r.castSucc) (J r.succ)).prod
      else 0 := by
    intro iE jE
    rw [paths, map_sum, ← Fintype.sum_prod_type' (f := fun (I J : Fin (k+1) → Bool) => 
      if I 0 = true ∧ J 0 = false ∧ I ⟨k, Nat.lt_succ_self k⟩ = iE ∧ J ⟨k, Nat.lt_succ_self k⟩ = jE then
        (List.ofFn fun r : Fin k =>
          slotFactor h e f u c r (I r.castSucc) (I r.succ) (J r.castSucc) (J r.succ)).prod
      else 0), ← (Equiv.arrowProdEquivProdArrow (Fin (k+1)) (fun _ => Bool) (fun _ => Bool)).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [apply_ite ψ, map_zero, map_list_prod, List.map_ofFn]
    refine if_congr ?_ ?_ rfl
    · simp only [Prod.ext_iff, Equiv.arrowProdEquivProdArrow_apply, Fin.last]
      tauto
    · congr 2
      funext r
      exact ψ_T h e f u c r _ _ _ _
  rw [map_sub, key, key]
  rfl

noncomputable def g : ℂ[X] →+* A[X] := mapRingHom (algebraMap ℂ A)
noncomputable def q (r : Fin k) : ℂ[X] := 1 - C (u r ^ 2) * X ^ 2

theorem T0 (r : Fin k) (s t) : (T h e f u c r s t).coeff 0 = if s = t then g (q u r) else 0 := by
  obtain ⟨a, c'⟩ := s
  obtain ⟨b, d'⟩ := t
  have : (T h e f u c r (a,c') (b,d')).coeff 0 = al u r a b * be u r c' d' := by
    simp [T, mul_coeff_zero]
  rw [this]
  unfold al be
  by_cases h1 : a = b
  · by_cases h2 : c' = d'
    · have hc : Commute (C (u r • (1:A)) * X) (1 : A[X]) := Commute.one_right _
      simp only [h1, h2, if_true, g, q, map_sub, map_one, map_mul, map_pow, coe_mapRingHom, map_C, map_X]
      have : (C (algebraMap ℂ A (u r ^ 2)) : A[X]) * X ^ 2 = (C (u r • (1:A)) * X) * (C (u r • (1:A)) * X) := by
        rw [map_pow, map_pow, Algebra.algebraMap_eq_smul_one, sq, sq]
        rw [mul_assoc (C _) X, ← mul_assoc X (C _), X_mul_C]
        simp only [mul_assoc]
      rw [map_pow, map_pow] at this
      rw [this]
      noncomm_ring
    · simp [h2]
  · simp [h1]

theorem prod01 (n : ℕ) (M : Fin n → Matrix (Bool × Bool) (Bool × Bool) ((A[X])[X])) (d : Fin n → ℂ[X])
    (h0 : ∀ r s t, (M r s t).coeff 0 = if s = t then g (d r) else 0) :
    (∀ s t, ((List.ofFn M).prod s t).coeff 0 = if s = t then g (∏ r, d r) else 0) ∧
    (∀ s t, ((List.ofFn M).prod s t).coeff 1 = ∑ r, g (∏ x ∈ univ.erase r, d x) * (M r s t).coeff 1) := by
  induction n with
  | zero =>
    constructor <;> intro s t <;> by_cases hst : s = t <;> simp [hst, coeff_one]
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih (fun r => M r.succ) (fun r => d r.succ) (fun r => h0 r.succ)
    have hcomm : ∀ (p : ℂ[X]) (a : A[X]), a * g p = g p * a := by
      intro p a
      refine (Commute.eq ?_).symm
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial m z =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        refine Commute.mul_left ?_ (Commute.pow_left (by simp [g, commute_iff_eq, X_mul]) _)
        have : g (C z) = algebraMap ℂ (A[X]) z := by simp [g, Polynomial.algebraMap_apply]
        rw [this]; exact Algebra.commutes z a
    constructor
    · intro s t
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, finset_sum_coeff]
      simp only [mul_coeff_zero, h0, i0, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [mem_univ, if_true, mul_ite, mul_zero, Fin.prod_univ_succ, map_mul]
    · intro s t
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, finset_sum_coeff]
      simp only [mul_coeff_one, h0, i0, i1, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
      simp only [mem_univ, if_true]
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · rw [hcomm]
        congr 2
        have : univ.erase (0 : Fin (n+1)) = univ.map (Fin.succEmb n) := by
          ext x; simp [Fin.exists_succ_eq]
        rw [this, prod_map]; rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, ← map_mul]
        congr 2
        have : univ.erase r.succ = insert 0 ((univ.erase r).map (Fin.succEmb n)) := by
          ext x
          refine Fin.cases ?_ (fun y => ?_) x
          · simp [(Fin.succ_ne_zero r).symm]
          · simp [Fin.succ_ne_zero]
        rw [this, prod_insert (by simp [Fin.succ_ne_zero]), prod_map]; rfl

end

theorem expand_q {ι : Type} [DecidableEq ι] (s : Finset ι) (y : ι → ℂ) :
    ∏ i ∈ s, (1 - C (y i ^ 2) * X ^ 2) = expand ℂ 2 (∏ i ∈ s, (1 + C (-(y i ^ 2)) * X)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [sub_eq_add_neg]

theorem coeff_lin {ι : Type} [Fintype ι] (y : ι → ℂ) (m : ℕ) :
    (∏ i, (1 + C (y i) * X)).coeff m = elemSym y m := by
  classical
  rw [Finset.prod_one_add, finset_sum_coeff]
  unfold elemSym
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  simp only [eq_comm]

end OMA_H_S

open OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11126.main := by
  refine ⟨fun k R _ x => det_omit x, ?_⟩
  intro k A _ _ h e f u c
  have P := prod01 (A := A) k (T h e f u c) (q u) (T0 h e f u c)
  set p := (List.ofFn (T h e f u c)).prod (true,false) (true,false)
    - (List.ofFn (T h e f u c)).prod (true,false) (false,true) with hp
  have p0 : p.coeff 0 = g (∏ r, q u r) := by
    rw [hp, coeff_sub, P.1, P.1]; simp
  have p1 : p.coeff 1 = ∑ r, g (∏ x ∈ univ.erase r, q u x) * (C (h r) - C ((2 * u r * c r) • (1:A)) * X) := by
    rw [hp, coeff_sub, P.2, P.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub]
    congr 1
    have a1 : (T h e f u c r (true,false) (false,true)).coeff 1 = 0 := by
      simp [T, al, be, mul_coeff_one]
    have a2 : (T h e f u c r (true,false) (true,false)).coeff 1 =
        C (F h e f c r true true) * (1 - C (u r • (1:A)) * X)
          - (1 + C (u r • (1:A)) * X) * C (F h e f c r false false) := by
      simp [T, al, be, mul_coeff_one, mul_coeff_zero, coeff_one, sub_eq_add_neg, add_comm]
    rw [a1, a2, sub_zero]
    have b1 : F h e f c r true true = c r • (1:A) + (2:ℂ)⁻¹ • h r := rfl
    have b2 : F h e f c r false false = c r • (1:A) - (2:ℂ)⁻¹ • h r := rfl
    have hh : h r = F h e f c r true true - F h e f c r false false := by
      rw [b1, b2]
      have : h r = (2:ℂ)⁻¹ • h r + (2:ℂ)⁻¹ • h r := by
        rw [← add_smul]; norm_num
      conv_lhs => rw [this]
      abel
    have hc : (2 * u r * c r) • (1:A) = u r • (F h e f c r true true + F h e f c r false false) := by
      rw [b1, b2]
      have : c r • (1:A) + (2:ℂ)⁻¹ • h r + (c r • (1:A) - (2:ℂ)⁻¹ • h r) = (2 * c r) • (1:A) := by
        rw [two_mul, add_smul]; abel
      rw [this, smul_smul]; ring_nf
    rw [hh, hc]
    generalize F h e f c r true true = a
    generalize F h e f c r false false = b
    have k1 : C a * (C (u r • (1:A)) * X) = C (u r • a) * X := by
      rw [← mul_assoc, ← map_mul, mul_smul_comm, mul_one]
    have k2 : C (u r • (1:A)) * X * C b = C (u r • b) * X := by
      rw [mul_assoc, X_mul_C, ← mul_assoc, ← map_mul, smul_mul_assoc, one_mul]
    rw [mul_sub, add_mul, mul_one, one_mul, k1, k2, smul_add, map_add, map_sub, add_mul]
    abel
  have ev : ∀ (s : Finset (Fin k)) (m : ℕ), (∏ x ∈ s, q u x).coeff (2*m+1) = 0 := by
    intro s m
    unfold q
    rw [expand_q, coeff_expand (by norm_num), if_neg (by omega)]
  have gc : ∀ (w : ℂ[X]) (n : ℕ), (g (A := A) w).coeff n = algebraMap ℂ A (w.coeff n) := by
    intro w n; simp [g]
  have lead : ∀ m : ℕ, ((s11Poly h e f u c).coeff (2 * m + 1)).coeff (2 * m) =
      (-1 : ℂ) ^ m • ∑ i : Fin k, elemSym (fun s : {s : Fin k // s ≠ i} => (u s.val) ^ 2) m • h i := by
    intro m
    rw [s11_eq, ← hp, ψ_coeff, if_pos (by omega), show 2*m+1 - 2*m = 1 by omega, p1,
      finset_sum_coeff, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have z : (g (A := A) (∏ x ∈ univ.erase r, q u x) * (C ((2 * u r * c r) • (1:A)) * X)).coeff (2*m) = 0 := by
      rw [← mul_assoc]
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by ring, coeff_mul_X, coeff_mul_C, gc, ev, map_zero, zero_mul]
    rw [mul_sub, coeff_sub, z, sub_zero, coeff_mul_C, gc, ← Algebra.smul_def, smul_smul]
    congr 1
    unfold q
    rw [expand_q, coeff_expand_mul' (by norm_num)]
    rw [Finset.prod_subtype (univ.erase r) (p := fun s => s ≠ r) (by simp) (fun i => (1 + C (-(u i ^ 2)) * X)),
      coeff_lin]
    unfold elemSym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2]
  refine ⟨?_, lead, ?_⟩
  · intro m d hd
    rw [s11_eq, ← hp, ψ_coeff]
    split_ifs with h1
    · have : d = 2*m+1 := by omega
      subst this
      rw [Nat.sub_self, p0, gc, ev, map_zero]
    · rfl
  · intro hu
    set a := fun m : Fin k => ((s11Poly h e f u c).coeff (2 * m.val + 1)).coeff (2 * m.val) with ha
    set M := elemSymOmitMatrix (fun i => u i ^ 2) with hM
    have hdet : IsUnit M.det := by
      rw [isUnit_iff_ne_zero, hM, det_omit]
      refine Finset.prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (hu _ _ ?_)
      exact (Finset.mem_filter.mp hx).2.ne
    have am : ∀ m : Fin k, a m = (-1:ℂ)^m.val • ∑ i, M i m • h i := fun m => lead m.val
    have s1 : Submodule.span ℂ (Set.range a) = Submodule.span ℂ (Set.range h) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        rw [am]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have : h i = ∑ m : Fin k, M⁻¹ m i • ((-1:ℂ)^m.val • a m) := by
          have e1 : ∀ m : Fin k, (-1:ℂ)^m.val • a m = ∑ j, M j m • h j := by
            intro m
            rw [am, smul_smul, ← mul_pow]; simp
          simp only [e1, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have e2 : ∀ j, ∑ m, (M⁻¹ m i * M j m) • h j = (1 : Matrix (Fin k) (Fin k) ℂ) j i • h j := by
            intro j
            rw [← Finset.sum_smul, ← Matrix.mul_nonsing_inv M hdet, Matrix.mul_apply]
            simp only [mul_comm]
          simp [e2, Matrix.one_apply, ite_smul]
        rw [this]
        exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨m, rfl⟩))
    refine ⟨?_, s1⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      have := s1 ▸ Submodule.subset_span (R := ℂ) hx
      exact Algebra.span_le_adjoin ℂ _ this
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      have := s1.symm ▸ Submodule.subset_span (R := ℂ) hx
      exact Algebra.span_le_adjoin ℂ _ this

