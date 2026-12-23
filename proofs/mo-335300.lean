import OMAStatements.S_mo_335300
open OMA.S_mo_335300

namespace Mo335300
open Polynomial
open scoped BigOperators
universe u
variable {k : Type u} [Field k] [CharZero k]

lemma rel : Y k * OMA.S_mo_335300.X k = OMA.S_mo_335300.X k * Y k + 1 := by
  simpa only [OMA.S_mo_335300.X, Y, map_mul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (WeylRel.comm (k := k))

noncomputable def lift {R : Type u} [Ring R] [Algebra k R]
    (x y : R) (h : y*x = x*y+1) : Weyl k →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun i => if i = 0 then x else y), by
    intro _ _ hr
    cases hr
    simpa using h⟩

@[simp] lemma lift_x {R : Type u} [Ring R] [Algebra k R] (x y : R) (h) :
    lift x y h (OMA.S_mo_335300.X k) = x := by simp [lift, OMA.S_mo_335300.X]

@[simp] lemma lift_y {R : Type u} [Ring R] [Algebra k R] (x y : R) (h) :
    lift x y h (Y k) = y := by simp [lift, Y]

lemma hom_ext {R : Type u} [Ring R] [Algebra k R] {f g : Weyl k →ₐ[k] R}
    (hx : f (OMA.S_mo_335300.X k) = g (OMA.S_mo_335300.X k))
    (hy : f (Y k) = g (Y k)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hx
  · exact hy

noncomputable def mx : Module.End k k[X] where
  toFun p := Polynomial.X * p
  map_add' := mul_add _
  map_smul' a p := mul_smul_comm _ _ _

set_option maxHeartbeats 1000000 in
noncomputable def rep : Weyl k →ₐ[k] Module.End k k[X] :=
  lift (mx (k := k)) ((derivative : Module.End k k[X])) (by
    apply LinearMap.ext
    intro p
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
    have mp (q : k[X]) : mx q = Polynomial.X * q := rfl
    rw [mp, mp, derivative_mul, derivative_X, one_mul, add_comm])

@[simp] lemma rep_x : rep (OMA.S_mo_335300.X k) = mx := lift_x _ _ _
@[simp] lemma rep_y : rep (Y k) = derivative := lift_y _ _ _

abbrev Ix := ℕ × ℕ
abbrev Form (k : Type u) [Field k] := Ix →₀ k
noncomputable def term (a : Ix) : Weyl k := OMA.S_mo_335300.X k ^ a.1 * Y k ^ a.2
noncomputable def form : Form k →ₗ[k] Weyl k := Finsupp.linearCombination k term

@[simp] lemma form_single (a : Ix) (c : k) : form (Finsupp.single a c) = c • term a := by
  simp [form]
lemma form_sum (A : Form k) : form A = ∑ a ∈ A.support, A a • term a :=
  Finsupp.linearCombination_apply _ _

lemma y_xpow (i : ℕ) :
    Y k * OMA.S_mo_335300.X k ^ i =
      OMA.S_mo_335300.X k ^ i * Y k +
      (i : k) • OMA.S_mo_335300.X k ^ (i-1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' _ i, ← mul_assoc, rel, add_mul, one_mul, mul_assoc, ih]
    rw [mul_add, ← mul_assoc, ← pow_succ', Nat.cast_succ, add_smul, one_smul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_sub_one, mul_smul_comm]
      rw [← pow_succ']
      abel

lemma span_form : Function.Surjective (form (k := k)) := by
  let S := (form (k := k)).range
  have ht (a : Ix) : term (k := k) a ∈ S := ⟨Finsupp.single a 1, by simp⟩
  have hx : ∀ z ∈ S, OMA.S_mo_335300.X k * z ∈ S := by
    rintro z ⟨A,rfl⟩
    rw [form_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro a ha
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    convert ht (a.1+1,a.2) using 1
    simp [term, pow_succ', mul_assoc]
  have hy : ∀ z ∈ S, Y k * z ∈ S := by
    rintro z ⟨A,rfl⟩
    rw [form_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro a ha
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    simp only [term, ← mul_assoc, y_xpow, add_mul, smul_mul_assoc]
    apply Submodule.add_mem
    · convert ht (a.1,a.2+1) using 1
      simp [term, pow_succ', mul_assoc]
    · exact S.smul_mem _ (ht (a.1-1,a.2))
  intro z
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylRel k) z
  let m := RingQuot.mkAlgHom k (WeylRel k)
  have h : ∀ w : FreeAlgebra k (Fin 2), ∀ z ∈ S, m w * z ∈ S := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      intro z hz
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem _ hz
    | grade1 i =>
      fin_cases i
      · exact hx
      · exact hy
    | mul a b ha hb =>
      intro z hz
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hz)
    | add a b ha hb =>
      intro z hz
      rw [map_add, add_mul]
      exact S.add_mem (ha _ hz) (hb _ hz)
  have h1 : (1 : Weyl k) ∈ S := by simpa [term] using ht (0,0)
  simpa [S, m] using h w 1 h1

noncomputable def fall : ℕ → k[X]
  | 0 => 1
  | j+1 => (Polynomial.X - C (j : k)) * fall j

lemma fall_monic (j : ℕ) : (fall (k := k) j).Monic := by
  induction j with
  | zero => simp [fall]
  | succ j ih => exact (monic_X_sub_C _).mul ih

@[simp] lemma fall_deg (j : ℕ) : (fall (k := k) j).natDegree = j := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall, natDegree_mul (monic_X_sub_C _).ne_zero (fall_monic j).ne_zero,
      natDegree_X_sub_C, ih, Nat.add_comm]

lemma fall_eval (n j : ℕ) : (fall (k := k) j).eval (n : k) = (n.descFactorial j : k) := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : j ≤ n
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

lemma deriv_pow (j n : ℕ) :
    (derivative ^ j : Module.End k k[X]) (Polynomial.X ^ n) =
      C (n.descFactorial j : k) * Polynomial.X ^ (n-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, derivative_C_mul, derivative_X_pow,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul]
    rw [mul_left_comm]
    rw [show n - j - 1 = n - (j + 1) by omega]
    ring

def sh (a : Ix) : ℤ := (a.1 : ℤ) - a.2

lemma act_term (a : Ix) (n : ℕ) :
    rep (term (k := k) a) (Polynomial.X ^ n) =
    C (n.descFactorial a.2 : k) * Polynomial.X ^ (a.1 + (n-a.2)) := by
  have hm (i : ℕ) (p : k[X]) : (mx ^ i : Module.End k k[X]) p = Polynomial.X ^ i * p := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change Polynomial.X * (Polynomial.X ^ i * p) = _
      rw [pow_succ', mul_assoc]
  simp only [term, map_mul, map_pow, rep_x, rep_y, Module.End.mul_apply, deriv_pow, hm,
    ]
  rw [mul_left_comm, ← pow_add]

lemma act_form (A : Form k) (p : k[X]) :
    rep (form A) p = ∑ a ∈ A.support, A a • rep (term (k := k) a) p := by
  rw [form_sum, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]

lemma coeff_CX (c : k) (i j : ℕ) :
    (C c * Polynomial.X ^ i).coeff j = if j=i then c else 0 := by
  simp [coeff_C_mul, coeff_X_pow, mul_ite]

lemma act_coeff (A : Form k) (n m : ℕ) :
    (rep (form A) (Polynomial.X ^ n)).coeff m =
      ∑ a ∈ A.support, if (m:ℤ) = n + sh a then A a * (n.descFactorial a.2 : k) else 0 := by
  rw [act_form, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_smul, act_term, coeff_CX]
  by_cases hn : a.2 ≤ n
  · have he : (m:ℤ) = n + sh a ↔ m = a.1 + (n-a.2) := by unfold sh; omega
    by_cases hm : m = a.1 + (n-a.2)
    · rw [if_pos hm, if_pos (he.mpr hm), smul_eq_mul]
    · simp [hm, mt he.mp hm]
  · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < a.2)
    simp [hz]

noncomputable def sym (A : Form k) (s : ℤ) : k[X] :=
  ∑ a ∈ A.support, if sh a = s then C (A a) * fall a.2 else 0

lemma act_coeff_sym (A : Form k) (n m : ℕ) :
    (rep (form A) (Polynomial.X ^ n)).coeff m = (sym A ((m:ℤ)-n)).eval (n:k) := by
  classical
  rw [act_coeff, sym, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : sh a = (m:ℤ)-n
  · rw [if_pos h, if_pos (by omega), eval_mul, eval_C, fall_eval]
  · rw [if_neg h, if_neg (by omega), eval_zero]

lemma coeff_sym_top (A : Form k) (a : Ix)
    (ha : a ∈ A.support) (h : ∀ b ∈ A.support, sh b = sh a → b.2 ≤ a.2) :
    (sym A (sh a)).coeff a.2 = A a := by
  classical
  rw [sym, finset_sum_coeff, Finset.sum_eq_single a]
  · have e := (fall_monic (k:=k) a.2).coeff_natDegree
    rw [fall_deg] at e
    simp [coeff_C_mul,e]
  · intro b hb hba
    by_cases he : sh b = sh a
    · have hlt : b.2 < a.2 := by
        have := h b hb he
        by_contra! hh
        apply hba
        apply Prod.ext <;> simp_all [sh] <;> omega
      simp [he, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by simpa using hlt : (fall (k:=k) b.2).natDegree < _)]
    · simp [he]
  · tauto

lemma eventually_eval_ne_zero (p : k[X]) (hp : p ≠ 0) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → p.eval (n:k) ≠ 0 := by
  classical
  let S := p.roots.toFinset.preimage (fun n : ℕ => (n:k)) (Nat.cast_injective (R:=k)).injOn
  obtain ⟨B,hB⟩ := Finset.exists_nat_subset_range S
  refine ⟨B, fun n hn hz => ?_⟩
  have hm : n ∈ S := by simpa [S, mem_roots hp, IsRoot] using hz
  exact (not_lt_of_ge hn) (Finset.mem_range.mp (hB hm))

lemma eval_ext_tail (p q : k[X]) (h : ∃ B : ℕ, ∀ n : ℕ, B ≤ n → p.eval (n:k) = q.eval (n:k)) :
    p = q := by
  by_contra hn
  obtain ⟨B,hB⟩ := h
  obtain ⟨D,hD⟩ := eventually_eval_ne_zero (p-q) (sub_ne_zero.mpr hn)
  exact hD (max B D) (le_max_right _ _) (by simp [hB _ (le_max_left _ _)])

lemma act_top (A : Form k) (s : ℤ) (hs : ∀ a ∈ A.support, sh a ≤ s) (p : k[X]) (m : ℕ)
    (hm : (p.natDegree:ℤ) + s ≤ m) :
    (rep (form A) p).coeff m =
      if (m:ℤ) = p.natDegree + s then p.leadingCoeff * (sym A s).eval (p.natDegree:k) else 0 := by
  classical
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum, finset_sum_coeff, Finset.sum_eq_single p.natDegree]
  · rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul,
      act_coeff_sym, coeff_natDegree]
    split
    · congr 3
      omega
    · rw [sym, eval_finset_sum, Finset.sum_eq_zero, mul_zero]
      intro a ha
      rw [if_neg (by have := hs a ha; omega), eval_zero]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul,
      act_coeff, Finset.sum_eq_zero, smul_zero]
    intro a ha
    rw [if_neg (by have := hs a ha; omega)]
  · simp

lemma orbit (P Q : Module.End k k[X]) (h : Q*P-P*Q = 1) (hz : P 1 = 0) (n : ℕ) :
    P ((Q^n) 1) = -(n:k) • (Q^(n-1)) 1 := by
  have hc (z : k[X]) : P (Q z) = Q (P z) - z := by
    have e := LinearMap.congr_fun h z
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at e
    exact eq_sub_of_add_eq (by simpa [add_comm] using (sub_eq_iff_eq_add.mp e).symm)
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ' Q n, Module.End.mul_apply, hc, ih, map_smul, Nat.cast_succ, neg_add, add_smul]
    cases n with
    | zero => simp
    | succ n =>
      have eq : Q ((Q^n) 1) = (Q^(n+1)) 1 := by rw [pow_succ', Module.End.mul_apply]
      simp [sub_eq_add_neg, eq, add_comm, add_smul]

lemma lowering (A : Form k) (Q : Module.End k k[X])
    (h : Q * rep (form A) - rep (form A) * Q = 1) (hz : rep (form A) 1 = 0) :
    ∀ a ∈ A.support, sh a < 0 := by
  classical
  intro a ha
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image A.support
    (fun b => toLex (sh b,b.2)) ⟨a,ha⟩
  have hh c (hc : c ∈ A.support) :
      sh c < sh b ∨ sh c = sh b ∧ c.2 ≤ b.2 := Prod.Lex.le_iff.mp (hmax c hc)
  have hs c (hc : c ∈ A.support) : sh c ≤ sh b := by rcases hh c hc with h|⟨h,_⟩ <;> omega
  by_contra! hsa
  have hsb := hs a ha
  have hne : sym A (sh b) ≠ 0 := by
    intro hz
    have e := coeff_sym_top A b hb (fun c hc he => ((hh c hc).resolve_left (by omega)).2)
    rw [hz, coeff_zero] at e
    exact (Finsupp.mem_support_iff.mp hb) e.symm
  obtain ⟨B,hB⟩ := eventually_eval_ne_zero _ hne
  let P := rep (form A)
  have step (p : k[X]) (hp : p ≠ 0) (hd : B ≤ p.natDegree) :
      P p ≠ 0 ∧ p.natDegree ≤ (P p).natDegree := by
    let m := (p.natDegree + sh b).toNat
    have hm : (m:ℤ) = p.natDegree + sh b := Int.toNat_of_nonneg (by omega)
    have hc : (P p).coeff m ≠ 0 := by
      change (rep (form A) p).coeff m ≠ 0
      rw [act_top A _ hs p m (by omega), if_pos hm]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (hB _ hd)
    exact ⟨fun hz => hc (by simp [hz]), by
      have := le_natDegree_of_ne_zero hc
      omega⟩
  have iter (p : k[X]) (hp : p ≠ 0) (hd : B ≤ p.natDegree) (n : ℕ) :
      (P^n) p ≠ 0 ∧ B ≤ ((P^n) p).natDegree := by
    induction n with
    | zero => simpa using And.intro hp hd
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨(step _ ih.1 ih.2).1, ih.2.trans (step _ ih.1 ih.2).2⟩
  have nil (n : ℕ) : (P^(n+1)) ((Q^n) 1) = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, orbit P Q h hz, map_smul]
      simpa [ih]
  have diag (n : ℕ) : (P^n) ((Q^n) 1) ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, orbit P Q h hz, map_smul]
      simpa using smul_ne_zero (show -(↑(n+1):k) ≠ 0 from neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) ih
  have indep : LinearIndependent k (fun n : ℕ => (Q^n) (1 : k[X])) := by
    rw [linearIndependent_iff']
    intro s g he i hi
    by_contra hgi
    let t := s.filter (fun j => g j ≠ 0)
    obtain ⟨n,hn,hN⟩ := Finset.exists_max_image t id ⟨i,Finset.mem_filter.mpr ⟨hi,hgi⟩⟩
    obtain ⟨hns,hgn⟩ := Finset.mem_filter.mp hn
    have hh := congrArg (fun z : k[X] => (P^n) z) he
    simp only [map_sum, map_smul, map_zero] at hh
    rw [Finset.sum_eq_single n] at hh
    · exact (smul_ne_zero hgn (diag n)) hh
    · intro j hj hne
      by_cases hg : g j=0
      · simp [hg]
      · have hjn : j ≤ n := hN j (Finset.mem_filter.mpr ⟨hj,hg⟩)
        have eq : n = (n-(j+1))+(j+1) := by omega
        have hzj : (P^n) ((Q^j) 1) = 0 := by
          rw [eq, pow_add, Module.End.mul_apply, nil, map_zero]
        simp [hzj]
    · tauto
  have high : ∃ n : ℕ, (Q^n) (1 : k[X]) ≠ 0 ∧ B ≤ ((Q^n) (1 : k[X])).natDegree := by
    by_contra! hlow
    have mem (n : ℕ) : (Q^n) (1 : k[X]) ∈ degreeLT k B := by
      rw [mem_degreeLT]
      by_cases hz' : (Q^n) (1 : k[X]) = 0
      · simp [hz']
      · rw [degree_eq_natDegree hz']
        exact_mod_cast hlow n hz'
    let v (n : ℕ) : degreeLT k B := ⟨_,mem n⟩
    have hi : LinearIndependent k v := LinearIndependent.of_comp (degreeLT k B).subtype indep
    exact Infinite.not_finite hi.finite
  obtain ⟨n,hn,hd⟩ := high
  exact (iter _ hn hd (n+1)).1 (nil n)

noncomputable def shifted (j : ℕ) (s : ℤ) : k[X] :=
  (fall j).comp (Polynomial.X + C (s:k))

lemma shifted_monic (j : ℕ) (s : ℤ) : (shifted (k:=k) j s).Monic :=
  (fall_monic j).comp (monic_X_add_C _) (by rw [natDegree_X_add_C]; decide)

@[simp] lemma shifted_deg (j : ℕ) (s : ℤ) : (shifted (k:=k) j s).natDegree = j := by
  rw [shifted, natDegree_comp, fall_deg, natDegree_X_add_C, mul_one]

lemma shifted_rec (j : ℕ) (s : ℤ) :
    shifted (k:=k) (j+1) s = (Polynomial.X + C ((s:k)-j)) * shifted j s := by
  simp only [shifted, fall, mul_comp, sub_comp, X_comp, C_comp]
  rw [add_sub_assoc, ← map_sub]

lemma shifted_sub (j : ℕ) (s t : ℤ) :
    (shifted (k:=k) j s - shifted j t).natDegree ≤ j-1 ∧
    (shifted (k:=k) j s - shifted j t).coeff (j-1) = (j:k)*((s:k)-t) := by
  have top (i : ℕ) (z : ℤ) : (shifted (k:=k) i z).coeff i = 1 := by
    simpa using (shifted_monic (k:=k) i z).coeff_natDegree
  induction j with
  | zero => simp [shifted, fall]
  | succ j ih =>
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro N hN
      rw [coeff_sub]
      by_cases he : N = j+1
      · simp [he, top]
      · have hh (z : ℤ) : (shifted (k:=k) (j+1) z).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [shifted_deg]; omega)
        rw [hh,hh,sub_zero]
    · simp only [Nat.succ_sub_one, coeff_sub, shifted_rec, add_mul, coeff_add, coeff_C_mul, top]
      cases j with
      | zero => simp
      | succ j =>
        simp only [coeff_X_mul, Nat.cast_succ]
        have e := ih.2
        simp only [Nat.succ_sub_one, coeff_sub, Nat.cast_succ] at e
        linear_combination e

noncomputable def bracket (a b : Ix) : k[X] :=
  shifted a.2 (sh b) * fall b.2 - shifted b.2 (sh a) * fall a.2

lemma mul_coeff_top_bound (p q : k[X]) (i j : ℕ) (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j) :
    (p*q).coeff (i+j) = p.coeff i * q.coeff j := by
  by_cases hi : p.natDegree = i
  · by_cases hj : q.natDegree = j
    · rw [← hi, ← hj, coeff_mul_degree_add_degree, coeff_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by have := natDegree_mul_le (p:=p) (q:=q); omega),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by have := natDegree_mul_le (p:=p) (q:=q); omega),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), zero_mul]

lemma bracket_bound (a b : Ix) (N : ℕ) (hN : a.2 + b.2 ≤ N) :
    (bracket (k:=k) a b).coeff N = 0 := by
  have deg (a b : Ix) : (shifted (k:=k) a.2 (sh b) * fall b.2).natDegree ≤ a.2+b.2 := by
    simpa using (natDegree_mul_le (p:=shifted (k:=k) a.2 (sh b)) (q:=fall b.2))
  rw [bracket, coeff_sub]
  by_cases he : N = a.2+b.2
  · rw [he, mul_coeff_top_bound _ _ a.2 b.2 (by simp) (by simp), Nat.add_comm,
      mul_coeff_top_bound _ _ b.2 a.2 (by simp) (by simp)]
    have f (i : ℕ) : (fall (k:=k) i).coeff i = 1 := by simpa using (fall_monic (k:=k) i).coeff_natDegree
    have g (i : ℕ) (s : ℤ) : (shifted (k:=k) i s).coeff i = 1 := by
      simpa using (shifted_monic (k:=k) i s).coeff_natDegree
    simp [f,g]
  · rw [coeff_eq_zero_of_natDegree_lt (by have := deg a b; omega),
      coeff_eq_zero_of_natDegree_lt (by have := deg b a; omega), sub_self]

lemma bracket_top (a b : Ix) (h : 0 < a.2+b.2) :
    (bracket (k:=k) a b).coeff (a.2+b.2-1) =
      ((a.2:ℤ)*sh b - (b.2:ℤ)*sh a : ℤ) := by
  have f (i : ℕ) : (fall (k:=k) i).coeff i = 1 := by simpa using (fall_monic (k:=k) i).coeff_natDegree
  have z (i : ℕ) : shifted (k:=k) i 0 = fall i := by simp [shifted]
  have e : bracket (k:=k) a b =
      (shifted a.2 (sh b)-shifted a.2 0)*fall b.2 -
      (shifted b.2 (sh a)-shifted b.2 0)*fall a.2 := by
    simp only [bracket,z]
    ring
  have aux (i j : ℕ) (s : ℤ) :
      ((shifted (k:=k) i s - shifted i 0)*fall j).coeff (i+j-1) = (i:k)*(s:k) := by
    cases i with
    | zero => simp [shifted, fall]
    | succ i =>
      rw [show i+1+j-1 = i+j by omega, mul_coeff_top_bound]
      · have hh := (shifted_sub (k:=k) (i+1) s 0).2
        simpa [f] using hh
      · exact (shifted_sub (k:=k) (i+1) s 0).1
      · simp
  rw [e, coeff_sub, aux, Nat.add_comm, aux]
  push_cast
  rfl

noncomputable def commSym (A B : Form k) (s : ℤ) : k[X] :=
  ∑ a ∈ A.support, ∑ b ∈ B.support,
    if sh a + sh b = s then C (A a * B b) * bracket a b else 0

lemma apply_two (A B : Form k) (n m : ℕ) (hn : ∀ b ∈ B.support, b.2 ≤ n) :
    (rep (form A) (rep (form B) (Polynomial.X ^ n))).coeff m =
    ∑ a ∈ A.support, ∑ b ∈ B.support,
      if sh a + sh b = (m:ℤ)-n then
        A a * B b * ((shifted (k:=k) a.2 (sh b)).eval (n:k) * (fall b.2).eval (n:k))
      else 0 := by
  classical
  rw [act_form B, map_sum, finset_sum_coeff, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [act_term, ← smul_eq_C_mul, map_smul, map_smul, coeff_smul, coeff_smul, act_coeff]
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hn' := hn b hb
  have he : (↑(b.1+(n-b.2)) : ℤ) = ↑n + sh b := by unfold sh; omega
  by_cases hh : sh a + sh b = (m:ℤ)-n
  · rw [if_pos hh, if_pos (by omega)]
    have hc : ((b.1+(n-b.2):ℕ):k) = (n:k)+(sh b:k) := by exact_mod_cast he
    simp only [shifted, eval_comp, eval_add, eval_X, eval_C, ← hc, fall_eval]
    ring
  · rw [if_neg hh, if_neg (by omega)]
    simp

lemma comm_sym_eq (A B : Form k) (h : form A * form B - form B * form A = 1) (s : ℤ) :
    commSym A B s = if s=0 then 1 else 0 := by
  classical
  apply eval_ext_tail
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range ((A.support ∪ B.support).image Prod.snd)
  refine ⟨N + s.natAbs, fun n hn => ?_⟩
  let m := (n+s).toNat
  have hm : (m:ℤ) = n+s := Int.toNat_of_nonneg (by omega)
  have hc := congrArg (fun z : Weyl k => (rep z (Polynomial.X ^ n)).coeff m) h
  have hna : ∀ a ∈ A.support, a.2 ≤ n := fun a ha => by
    have := Finset.mem_range.mp (hN (Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha)))
    omega
  have hnb : ∀ b ∈ B.support, b.2 ≤ n := fun b hb => by
    have := Finset.mem_range.mp (hN (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hb)))
    omega
  simp only [map_sub, map_mul, map_one, LinearMap.sub_apply, Module.End.one_apply, coeff_sub,
    Module.End.mul_apply] at hc
  rw [apply_two A B _ _ hnb, apply_two B A _ _ hna, Finset.sum_comm (s:=B.support)] at hc
  rw [← Finset.sum_sub_distrib] at hc
  simp_rw [← Finset.sum_sub_distrib] at hc
  have hh : (m:ℤ)-n = s := by omega
  rw [hh, coeff_X_pow] at hc
  have he : m = n ↔ s=0 := by omega
  simp only [he] at hc
  rw [commSym, eval_finset_sum]
  simp_rw [eval_finset_sum]
  convert hc using 1
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : sh a + sh b = s
    · have hba : sh b + sh a = s := by omega
      simp only [hab,hba,if_true,eval_mul,eval_C,bracket,eval_sub]
      ring
    · have hba : sh b + sh a ≠ s := by omega
      simp [hab,hba]
  · split <;> simp

def wt (r : ℚ) (a : Ix) : ℚ := (a.1:ℚ) - r*a.2

lemma leading_pair (A B : Form k) (r : ℚ) (hr : r ≤ 1) (a b : Ix)
    (ha : a ∈ A.support) (hb : b ∈ B.support)
    (hA : ∀ c ∈ A.support, toLex (wt r c,c.2) ≤ toLex (wt r a,a.2))
    (hB : ∀ c ∈ B.support, toLex (wt r c,c.2) ≤ toLex (wt r b,b.2))
    (hn : 0 < a.2+b.2) (hd : (a.2:ℤ)*sh b - (b.2:ℤ)*sh a ≠ 0)
    (h : form A * form B - form B * form A = 1) :
    sh a + sh b = 0 ∧ a.2+b.2=1 := by
  classical
  let s := sh a + sh b
  let N := a.2+b.2-1
  have H (c d : Ix) (hc : c ∈ A.support) (he : d ∈ B.support)
      (hs : sh c + sh d = s) (hne : (c,d) ≠ (a,b)) : c.2+d.2 ≤ N := by
    have wh (x : Ix) : wt r x = (sh x:ℚ)+(1-r)*x.2 := by simp [wt,sh]; ring
    have hs' : (sh c:ℚ)+(sh d:ℚ) = (sh a:ℚ)+(sh b:ℚ) := by exact_mod_cast hs
    have h1 := Prod.Lex.le_iff.mp (hA c hc)
    have h2 := Prod.Lex.le_iff.mp (hB d he)
    change wt r c < wt r a ∨ wt r c = wt r a ∧ c.2 ≤ a.2 at h1
    change wt r d < wt r b ∨ wt r d = wt r b ∧ d.2 ≤ b.2 at h2
    have eqix (x y : Ix) (hw : wt r x = wt r y) (hj : x.2=y.2) : x=y := by
      apply Prod.ext _ hj
      simp only [wt,hj,sub_left_inj] at hw
      exact_mod_cast hw
    by_cases hlt : c.2+d.2 < a.2+b.2
    · omega
    have hj : (a.2:ℚ)+(b.2:ℚ) ≤ (c.2:ℚ)+(d.2:ℚ) := by exact_mod_cast (Nat.le_of_not_gt hlt)
    have hw : wt r a + wt r b ≤ wt r c + wt r d := by
      simp only [wh]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hj)]
    rcases h1 with h1|⟨h1,h1'⟩ <;> rcases h2 with h2|⟨h2,h2'⟩
    · linarith
    · linarith
    · linarith
    · exfalso
      exact hne (Prod.ext (eqix c a h1 (by omega)) (eqix d b h2 (by omega)))
  have ht : (commSym A B s).coeff N ≠ 0 := by
    rw [commSym, ← Finset.sum_product A.support B.support (fun x =>
      if sh x.1 + sh x.2 = s then C (A x.1 * B x.2) * bracket x.1 x.2 else 0),
      finset_sum_coeff, Finset.sum_eq_single (a,b)]
    · simp only [s, Prod.fst, Prod.snd, eq_self, if_true, coeff_C_mul, N, bracket_top a b hn]
      exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb))
        (Int.cast_ne_zero.mpr hd)
    · intro x hx hne
      rcases x with ⟨c,d⟩
      obtain ⟨hc,he⟩ := Finset.mem_product.mp hx
      by_cases hs : sh c + sh d = s
      · simp only [Prod.fst, Prod.snd, if_pos hs, coeff_C_mul, bracket_bound c d N (H c d hc he hs hne), mul_zero]
      · simp only [Prod.fst, Prod.snd, if_neg hs, coeff_zero]
    · simp [ha,hb]
  rw [comm_sym_eq A B h] at ht
  by_cases hs : s=0
  · rw [if_pos hs] at ht
    have hN : N=0 := by simpa [coeff_one] using ht
    exact ⟨hs, by omega⟩
  · simp [hs] at ht

lemma corner (P Q : Form k) (h : form Q * form P - form P * form Q = 1)
    (hp : (0,1) ∈ P.support) (hq : (1,0) ∈ Q.support)
    (hpj : ∀ a ∈ P.support, a=(0,1) ∨ 2 ≤ a.2)
    (hqj : ∀ a ∈ Q.support, a=(1,0) ∨ 1 ≤ a.2)
    (r : ℚ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : ∀ a ∈ P.support, wt r a ≤ -r) :
    (∀ a ∈ P.support, a ≠ (0,1) → wt r a < -r) ∧
    (∀ a ∈ Q.support, a ≠ (1,0) → wt r a < 1) := by
  obtain ⟨a,ha,hA⟩ := Finset.exists_max_image Q.support (fun a => toLex (wt r a,a.2)) ⟨_,hq⟩
  obtain ⟨b,hb,hB⟩ := Finset.exists_max_image P.support (fun a => toLex (wt r a,a.2)) ⟨_,hp⟩
  have wa : 1 ≤ wt r a := by
    have e := Prod.Lex.le_iff.mp (hA _ hq)
    change wt r (1,0) < wt r a ∨ wt r (1,0) = wt r a ∧ _ at e
    simp [wt] at e
    exact e.elim (fun h => le_of_lt h) (fun h => h.le)
  have wb := hw b hb
  have bj : 1 ≤ b.2 := by rcases hpj b hb with rfl|e <;> omega
  have hj : (1:ℚ) ≤ b.2 := by exact_mod_cast bj
  have hd : (a.2:ℤ)*sh b - (b.2:ℤ)*sh a ≠ 0 := by
    intro he
    have e : (a.2:ℚ)*(sh b:ℚ) - (b.2:ℚ)*(sh a:ℚ) = 0 := by exact_mod_cast he
    have e' : (a.2:ℚ)*wt r b - (b.2:ℚ)*wt r a = 0 := by
      simp only [wt,sh,Int.cast_sub,Int.cast_natCast] at *
      linear_combination e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ a.2 by positivity)
      (show wt r b ≤ 0 by linarith), mul_pos (show (0:ℚ) < b.2 by linarith) (show 0 < wt r a by linarith)]
  obtain ⟨hs,hj'⟩ := leading_pair Q P r hr' a b ha hb hA hB (by omega) hd h
  have ea : a=(1,0) := (hqj a ha).resolve_right (by omega)
  have eb : b=(0,1) := (hpj b hb).resolve_right (by omega)
  subst a b
  constructor
  · intro c hc hne
    have e := Prod.Lex.le_iff.mp (hB c hc)
    change wt r c < wt r (0,1) ∨ wt r c = wt r (0,1) ∧ c.2 ≤ 1 at e
    have hj := (hpj c hc).resolve_left hne
    simpa [wt] using e.resolve_right (by omega)
  · intro c hc hne
    have e := Prod.Lex.le_iff.mp (hA c hc)
    change wt r c < wt r (1,0) ∨ wt r c = wt r (1,0) ∧ c.2 ≤ 0 at e
    have hj := (hqj c hc).resolve_left hne
    simpa [wt] using e.resolve_right (by omega)

lemma finish_support (P Q : Form k) (h : form Q * form P - form P * form Q = 1)
    (hp : (0,1) ∈ P.support) (hq : (1,0) ∈ Q.support)
    (hpj : ∀ a ∈ P.support, a=(0,1) ∨ 2 ≤ a.2)
    (hqj : ∀ a ∈ Q.support, a=(1,0) ∨ 1 ≤ a.2)
    (hl : ∀ a ∈ P.support, sh a < 0) :
    (∀ a ∈ P.support, a=(0,1)) ∧ (∀ a ∈ Q.support, a=(1,0) ∨ a.1=0) := by
  classical
  have h1 := corner P Q h hp hq hpj hqj 1 (by norm_num) (by norm_num) (by
    intro a ha
    have e : sh a ≤ -1 := by have := hl a ha; omega
    simpa [wt,sh] using (show (sh a:ℚ) ≤ -1 by exact_mod_cast e))
  let pRatio (a : Ix) : ℚ := a.1 / ((a.2:ℚ)-1)
  let qRatio (a : Ix) : ℚ := ((a.1:ℚ)-1) / a.2
  let S := insert 0 (((P.support.erase (0,1)).image pRatio) ∪ ((Q.support.erase (1,0)).image qRatio))
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image S id ⟨0,by simp [S]⟩
  have hr0 : 0 ≤ r := hmax 0 (by simp [S])
  have hp_bound (a) (ha : a ∈ P.support) (hne : a ≠ (0,1)) :
      pRatio a ≤ r ∧ 0 < (a.2:ℚ)-1 := by
    refine ⟨hmax (pRatio a) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne,ha⟩)))), ?_⟩
    have e := (hpj a ha).resolve_left hne
    have : (2:ℚ) ≤ a.2 := by exact_mod_cast e
    linarith
  have hq_bound (a) (ha : a ∈ Q.support) (hne : a ≠ (1,0)) :
      qRatio a ≤ r ∧ 0 < (a.2:ℚ) := by
    refine ⟨hmax (qRatio a) (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne,ha⟩)))), ?_⟩
    have e := (hqj a ha).resolve_left hne
    exact_mod_cast (show 0 < a.2 by omega)
  have hr1 : r ≤ 1 := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with rfl | ⟨a,⟨hne,ha⟩,rfl⟩ | ⟨a,⟨hne,ha⟩,rfl⟩
    · norm_num
    · have e := h1.1 a ha hne
      exact le_of_lt ((div_lt_iff₀ (hp_bound a ha hne).2).2 (by simp [wt] at e; linarith))
    · have e := h1.2 a ha hne
      exact le_of_lt ((div_lt_iff₀ (hq_bound a ha hne).2).2 (by simp [wt] at e; linarith))
  have hh := corner P Q h hp hq hpj hqj r hr0 hr1 (by
    intro a ha
    by_cases he : a=(0,1)
    · subst a; simp [wt]
    have e := (div_le_iff₀ (hp_bound a ha he).2).mp (hp_bound a ha he).1
    dsimp [wt]
    linarith)
  have hrz : r=0 := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hr
    rcases hr with he | ⟨a,⟨hne,ha⟩,he⟩ | ⟨a,⟨hne,ha⟩,he⟩
    · exact he
    · have e := hh.1 a ha hne
      have hh' : pRatio a < r := (div_lt_iff₀ (hp_bound a ha hne).2).2 (by dsimp [wt] at e; linarith)
      exact ((ne_of_lt hh') he).elim
    · have e := hh.2 a ha hne
      have hh' : qRatio a < r := (div_lt_iff₀ (hq_bound a ha hne).2).2 (by dsimp [wt] at e; linarith)
      exact ((ne_of_lt hh') he).elim
  constructor
  · intro a ha
    by_contra he
    have e := hh.1 a ha he
    rw [hrz] at e
    simp [wt] at e
    exact (not_lt_of_ge (Nat.cast_nonneg a.1)) e
  · intro a ha
    by_cases he : a=(1,0)
    · exact Or.inl he
    · right
      have e := hh.2 a ha he
      rw [hrz] at e
      simp [wt] at e
      omega

def raiseY (j : ℕ) : Ix ↪ Ix :=
  ⟨fun a => (a.1,a.2+j), fun a b h => by
    change (a.1,a.2+j) = (b.1,b.2+j) at h
    injection h with h₁ h₂
    exact Prod.ext h₁ (Nat.add_right_cancel h₂)⟩

lemma form_raise (A : Form k) (j : ℕ) :
    form (A.embDomain (raiseY j)) = form A * Y k ^ j := by
  rw [form_sum, Finsupp.support_embDomain, Finset.sum_map, form_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have he : (A.embDomain (raiseY j)) (raiseY j a) = A a := by simp
  rw [he, smul_mul_assoc]
  change A a • (OMA.S_mo_335300.X k ^ a.1 * Y k ^ (a.2+j)) = _
  simp [term, pow_add, mul_assoc]

lemma raise_mem (A : Form k) (j : ℕ) (a : Ix)
    (h : a ∈ (A.embDomain (raiseY j)).support) : j ≤ a.2 := by
  rw [Finsupp.support_embDomain, Finset.mem_map] at h
  obtain ⟨b,hb,rfl⟩ := h
  change j ≤ b.2+j
  omega

lemma base_coeff (A : Form k) (j : ℕ) (a : Ix) (c : k) (h : a.2 < j) :
    (Finsupp.single a c + A.embDomain (raiseY j)) a = c := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have e : (A.embDomain (raiseY j)) a = 0 := by
    by_contra hn
    have := raise_mem A j a (Finsupp.mem_support_iff.mpr hn)
    omega
  rw [e,add_zero]

lemma base_support (A : Form k) (j : ℕ) (a b : Ix) (c : k)
    (h : b ∈ (Finsupp.single a c + A.embDomain (raiseY j)).support) :
    b=a ∨ j ≤ b.2 := by
  rcases Finset.mem_union.mp (Finsupp.support_add h) with h|h
  · left
    by_contra hn
    exact (Finsupp.mem_support_iff.mp h) (Finsupp.single_eq_of_ne hn)
  · exact Or.inr (raise_mem A j b h)

lemma triangular (f : Weyl k →ₐ[k] Weyl k) (S : Finset Ix) (c : Ix → k)
    (hx : f (OMA.S_mo_335300.X k) = -Y k)
    (hy : f (Y k) = OMA.S_mo_335300.X k + ∑ a ∈ S, c a • Y k ^ a.2) :
    Function.Bijective f := by
  let x := OMA.S_mo_335300.X k
  let y := Y k
  let T (z : Weyl k) := ∑ a ∈ S, c a • z ^ a.2
  have mapT (g : Weyl k →ₐ[k] Weyl k) (z : Weyl k) : g (T z) = T (g z) := by
    simp [T, map_sum]
  have hc : Commute (-x) (T (-x)) :=
    Commute.sum_right _ _ _ (fun a _ => ((show Commute (-x) (-x) from rfl).pow_right _).smul_right _)
  have he : (-x) * (y - T (-x)) = (y - T (-x)) * (-x) + 1 := by
    have h := rel (k:=k)
    change y*x = x*y+1 at h
    have hc' : (-x)*T (-x) = T (-x)*(-x) := hc
    have hh : (-x)*y = y*(-x)+1 := by
      calc
        (-x)*y = -(x*y) := neg_mul x y
        _ = -(y*x)+1 := by rw [h]; abel
        _ = y*(-x)+1 := congrArg (fun z : Weyl k => z+1) (mul_neg y x).symm
    rw [mul_sub, sub_mul, hc', hh]
    abel
  let g : Weyl k →ₐ[k] Weyl k := lift (y-T (-x)) (-x) he
  have gx : g x = y-T (-x) := lift_x _ _ _
  have gy : g y = -x := lift_y _ _ _
  change f x = -y at hx
  change f y = x+T y at hy
  have hgf : g.comp f = AlgHom.id k (Weyl k) := by
    apply hom_ext
    · change g (f x) = x
      simp [hx,gy]
    · change g (f y) = y
      rw [hy,map_add,gx,mapT,gy]
      abel
  have hfg : f.comp g = AlgHom.id k (Weyl k) := by
    apply hom_ext
    · change f (g x) = x
      rw [gx,map_sub,hy,mapT,map_neg,hx,neg_neg]
      abel
    · change f (g y) = y
      simp [gy,hx]
  exact ⟨(show Function.LeftInverse g f from fun z => DFunLike.congr_fun hgf z).injective,
    (show Function.RightInverse g f from fun z => DFunLike.congr_fun hfg z).surjective⟩

end Mo335300

open Mo335300

theorem OMA.solution : type_of% @OMA.S_mo_335300.main := by
  classical
  intro k _ _ f u v hu hv _
  let x := OMA.S_mo_335300.X k
  let y := Y k
  let q := f y
  have h : q*(u*y) - (u*y)*q = 1 := by
    have e := congrArg f (rel (k:=k))
    simp only [map_mul,map_add,map_one] at e
    change f y * f x = f x * f y + 1 at e
    rw [hu] at e
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using e)
  have hr : y*x=x*y+1 := rel
  change f y = x+v*y at hv
  let w := q*u-u*x-u*y*v
  have hw : u = -1+w*y := by
    have eq : q=x+v*y := hv
    have h' : q*(u*y)-(u*y)*(x+v*y)=1 := by rwa [← eq]
    have h'' : w*y-u=1 := by
      calc
        w*y-u = q*(u*y)-(u*y)*(x+v*y) := by
          dsimp [w]
          simp only [sub_mul, mul_add, mul_assoc, hr, mul_one]
          abel
        _ = 1 := h'
    have h''' := congrArg (fun z : Weyl k => w*y-z) h''
    calc
      u = w*y-(w*y-u) := by abel
      _ = -1+w*y := by rw [h'']; abel
  obtain ⟨A,hA⟩ := span_form (k:=k) w
  obtain ⟨B,hB⟩ := span_form (k:=k) v
  let P : Form k := Finsupp.single (0,1) (-1) + A.embDomain (raiseY 2)
  let Q : Form k := Finsupp.single (1,0) 1 + B.embDomain (raiseY 1)
  have pval : form P = f x := by
    rw [show f x = u*y from hu, hw]
    simp [P, form_raise, hA, term, add_mul, pow_succ, mul_assoc, y, neg_one_mul]
    exact (neg_one_mul (Y k)).symm
  have qval : form Q = f y := by
    simp [Q, form_raise, hB, term, hv, x, y]
  have cp : P (0,1) = -1 := base_coeff A 2 (0,1) (-1) (by decide)
  have cq : Q (1,0) = 1 := base_coeff B 1 (1,0) 1 (by decide)
  have hp : (0,1) ∈ P.support := Finsupp.mem_support_iff.mpr (by simp [cp])
  have hq : (1,0) ∈ Q.support := Finsupp.mem_support_iff.mpr (by simp [cq])
  have hc : form Q * form P - form P * form Q = 1 := by
    rw [pval,qval,show f x = u*y from hu]
    exact h
  have hz : rep (form P) 1 = 0 := by
    rw [pval,show f x = u*y from hu,map_mul,Module.End.mul_apply]
    change rep u (rep (Y k) 1) = 0
    simp
  have hc' := congrArg rep hc
  simp only [map_sub,map_mul,map_one] at hc'
  have hl := lowering P _ hc' hz
  obtain ⟨hP,hQ⟩ := finish_support P Q hc hp hq (fun a ha => base_support A 2 _ a _ ha)
    (fun a ha => base_support B 1 _ a _ ha) hl
  have hpx : f x = -y := by
    rw [← pval,form_sum,Finset.sum_eq_single (0,1),cp]
    · change (-1:k) • (OMA.S_mo_335300.X k ^ 0 * Y k ^ 1) = -Y k
      rw [pow_zero,pow_one,one_mul]
      exact neg_one_smul k (Y k)
    · exact fun a ha hn => (hn (hP a ha)).elim
    · tauto
  have hqy : f y = x + ∑ a ∈ Q.support.erase (1,0), Q a • y ^ a.2 := by
    rw [← qval,form_sum,← Finset.sum_erase_add _ _ hq,cq]
    simp only [term,Prod.fst,Prod.snd,pow_one,pow_zero,mul_one,one_smul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ha
    simp [term,(hQ a hm).resolve_left hne,y]
  exact triangular f _ _ hpx hqy
