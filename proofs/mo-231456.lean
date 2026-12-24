import OMAStatements.S_mo_231456
import Mathlib

-- Problem: mo-231456
-- Upstream: https://mathoverflow.net/questions/231456
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.PF231456
open OMA.S_mo_231456

noncomputable instance toCR (R : CRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem madd (R : CRing) (a b : R.carrier) : R.add a b = a + b := rfl
theorem mmul (R : CRing) (a b : R.carrier) : R.mul a b = a * b := rfl
theorem mneg (R : CRing) (a : R.carrier) : R.neg a = -a := rfl
theorem mzero (R : CRing) : R.zero = (0 : R.carrier) := rfl
theorem mone (R : CRing) : R.one = (1 : R.carrier) := rfl
theorem mpow (R : CRing) (a : R.carrier) (n : ℕ) : cPow R a n = a ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

def hm {R S : CRing} (f : CRingHom R S) : R.carrier →+* S.carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem hmf {R S : CRing} (f : CRingHom R S) (x : R.carrier) : f.toFun x = hm f x := rfl

theorem uval {R : CRing} (u : CUnit R) : u.val * u.inv = 1 := u.val_mul_inv

theorem lbPow_c {I : Type} {C : CechCover I} (L : LineBundleData C) (r : ℕ) (i j : I) :
    ((lbPow L r).tau i j).val = cPow _ (L.tau i j).val r := by
  induction r with
  | zero => rfl
  | succ n ih =>
    show (C.overlap i j).mul ((lbPow L n).tau i j).val _ = _
    rw [ih]; rfl

theorem reg_pow {R : CRing} {f : R.carrier} (h : IsNonZeroDiv R f) (n : ℕ) :
    ∀ a b : R.carrier, a * f ^ n = b * f ^ n → a = b := by
  induction n with
  | zero => intro a b hab; simpa using hab
  | succ n ih =>
    intro a b hab
    apply ih
    apply h
    rw [mmul, mmul]
    linear_combination hab

theorem core {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
    (E : CartierDivisor CY) (D : CartierDivisor CX) (r : ℕ) (u : ∀ i : I, CUnit (CX.ring i))
    (hu : ∀ i : I, (q.onOpen i).toFun (E.locEq i) =
        (CX.ring i).mul (u i).val (cPow (CX.ring i) (D.locEq i) r)) (i j : I) :
    hm (q.onOverlap i j) (E.trans.tau i j).val * hm (CX.resR i j) (u j).val =
      hm (CX.resL i j) (u i).val * (D.trans.tau i j).val ^ r := by
  apply reg_pow (D.locEq_regular_overlap i j) r
  have h1 := congrArg (hm (CX.resL i j)) (hu i)
  have h2 := congrArg (hm (CX.resR i j)) (hu j)
  have hE := congrArg (hm (q.onOverlap i j)) (E.glue i j)
  have hD := D.glue i j
  have cL := q.commL i j (E.locEq i)
  have cR := q.commR i j (E.locEq j)
  simp only [mmul, mpow, hmf, map_mul, map_pow] at h1 h2 hE hD cL cR ⊢
  rw [hD, mul_pow] at h1
  rw [cL, cR, h1, h2] at hE
  linear_combination -hE

theorem part1 : Part1NormalBundleCocycleIso := by
  have B : ∀ {I : Type} {CY CX CE CD : CechCover I}
      (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
      (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat),
      CommutesOnDivisor q inclE inclD qD →
      RamifiedPullback q E D r →
      LineBundleIso (lbPullback qD (normalBundle inclE E)) (lbPow (normalBundle inclD D) r) := by
    intro I CY CX CE CD q inclE inclD qD E D r hc ⟨u, hu⟩
    refine ⟨fun i => ⟨hm (inclD.onOpen i) (u i).val, hm (inclD.onOpen i) (u i).inv, ?_⟩, ?_⟩
    · rw [mmul, ← map_mul, uval, map_one]; rfl
    · intro i j
      have h := congrArg (hm (inclD.onOverlap i j)) (core q E D r u hu i j)
      have c1 := inclD.commR i j (u j).val
      have c2 := inclD.commL i j (u i).val
      have c3 := hc i j (E.trans.tau i j).val
      rw [lbPow_c]
      show (CD.overlap i j).mul ((qD.onOverlap i j).toFun ((inclE.onOverlap i j).toFun
        (E.trans.tau i j).val)) _ = (CD.overlap i j).mul _ (cPow _ ((inclD.onOverlap i j).toFun
        (D.trans.tau i j).val) r)
      rw [c3]
      simp only [mmul, mpow, hmf, map_mul, map_pow] at h c1 c2 ⊢
      rw [← c1, ← c2]
      exact h
  refine ⟨?_, B, ?_⟩
  · intro I CY CX q E D r ⟨u, hu⟩
    refine ⟨u, fun i j => ?_⟩
    rw [lbPow_c, mmul, mmul, mpow]
    exact core q E D r u hu i j
  · intro I CY CX CE CD q inclE inclD qD E D hc hr
    obtain ⟨u, hu⟩ := B q inclE inclD qD E D 1 hc hr
    refine ⟨u, fun i j => ?_⟩
    have h := hu i j
    rw [lbPow_c, mpow, pow_one] at h
    exact h

theorem modEquiv (R : CRing) (f : R.carrier) (m : ℕ) : Equivalence (ModPrincipalPow R f m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨(0 : R.carrier), ?_⟩
    simp only [madd, mneg, mmul, mpow]; ring
  · rintro x y ⟨c, h⟩
    refine ⟨-c, ?_⟩
    simp only [madd, mneg, mmul, mpow] at h ⊢
    linear_combination -h
  · rintro x y z ⟨c, h⟩ ⟨d, h'⟩
    refine ⟨c + d, ?_⟩
    simp only [madd, mneg, mmul, mpow] at h h' ⊢
    linear_combination h + h'

theorem graded_exact (R : CRing) (f : R.carrier) (m : ℕ) (x y : PrincipalIdealPow R f m)
    (h : Quot.mk (IdealPowRel R f m) x = Quot.mk (IdealPowRel R f m) y) :
    ModPrincipalPow R f (m + 1) x.1 y.1 := by
  have E : Equivalence (IdealPowRel R f m) :=
    ⟨fun x => (modEquiv R f (m+1)).refl x.1, fun h => (modEquiv R f (m+1)).symm h,
      fun h h' => (modEquiv R f (m+1)).trans h h'⟩
  exact E.eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem part2 : Part2ConormalVanishingAndHigherPower := by
  refine ⟨?_, ?_, ?_⟩
  · rintro B A phi g f u r hr h y ⟨a, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
    refine ⟨hm phi a * u.val * f ^ n, ?_⟩
    simp only [mmul, mpow, hmf, map_mul, pow_one] at h ⊢
    rw [h]; ring
  · rintro B A phi g f u r hr h y ⟨a, rfl⟩
    refine ⟨hm phi a * u.val, ?_⟩
    simp only [mmul, mpow, hmf, map_mul, pow_one] at h ⊢
    rw [h]; ring
  · intro A f r hf
    refine ⟨Quot.lift (scaleGenRaw A f r) ?_, fun a => rfl, ?_, ?_⟩
    · rintro a b ⟨c, h⟩
      apply Quot.sound
      refine ⟨c, ?_⟩
      simp only [madd, mneg, mmul, mpow] at h ⊢
      linear_combination f ^ r * h
    · intro x y
      induction x using Quot.ind with | _ a => ?_
      induction y using Quot.ind with | _ b => ?_
      intro h
      obtain ⟨c, h⟩ := graded_exact A f r _ _ h
      apply Quot.sound
      refine ⟨c, ?_⟩
      apply reg_pow hf r
      simp only [madd, mneg, mmul, mpow] at h ⊢
      linear_combination h
    · intro z
      induction z using Quot.ind with | _ z => ?_
      obtain ⟨z, a, rfl⟩ := z
      exact ⟨Quot.mk _ a, rfl⟩

theorem part3a {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
      (KY : LineBundleData CY) (KX : LineBundleData CX)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat)
      (hr : 1 ≤ r)
      (h : RamifiedPullback q E D r)
      (hK : LineBundleIso KX (lbTensor (lbPullback q KY) (lbPow (divisorBundle D) (r - 1)))) :
      LineBundleIso (lbTensor KX (divisorBundle D))
        (lbPullback q (lbTensor KY (divisorBundle E))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hK
  refine ⟨fun i => ⟨(v i).val * (u i).inv, (v i).inv * (u i).val, ?_⟩, fun i j => ?_⟩
  · rw [mmul, mone]
    linear_combination (u i).val * (u i).inv * uval (v i) + uval (u i)
  · have h1 := hv i j
    have h2 := core q E D _ u hu i j
    have h3 := congrArg (hm (CX.resR i j)) (uval (u j))
    have h4 := congrArg (hm (CX.resL i j)) (uval (u i))
    change (CX.overlap i j).mul _ _ = (CX.overlap i j).mul _ ((CX.overlap i j).mul
      ((q.onOverlap i j).toFun (KY.tau i j).val)
      ((lbPow (divisorBundle D) (n + 1 - 1)).tau i j).val) at h1
    rw [lbPow_c] at h1
    show (CX.overlap i j).mul ((CX.overlap i j).mul (KX.tau i j).val (D.trans.tau i j).val) _ =
      (CX.overlap i j).mul _ ((q.onOverlap i j).toFun
        ((CY.overlap i j).mul (KY.tau i j).val (E.trans.tau i j).val))
    simp only [mmul, mpow, hmf, map_mul, map_one, divisorBundle, Nat.add_sub_cancel] at h1 h2 h3 h4 ⊢
    generalize hm (CX.resR i j) (u j).val = Ru at *
    generalize hm (CX.resR i j) (u j).inv = Ru' at *
    generalize hm (CX.resL i j) (u i).val = Lu at *
    generalize hm (CX.resL i j) (u i).inv = Lu' at *
    generalize hm (CX.resR i j) (v j).val = Rv at *
    generalize hm (CX.resL i j) (v i).val = Lv at *
    generalize hm (q.onOverlap i j) (E.trans.tau i j).val = qe at *
    generalize hm (q.onOverlap i j) (KY.tau i j).val = ky at *
    generalize (D.trans.tau i j).val = d at *
    generalize (KX.tau i j).val = kx at *
    linear_combination d * Ru' * h1 + Lv * ky * (-Lu' * Ru' * h2 + Lu' * qe * h3
      - d ^ n * d * Ru' * h4)

/-! transported rings -/

def trR {α S : Type} [CommRing S] (e : α ≃ S) : CRingOn α where
  zero := e.symm 0
  one := e.symm 1
  add a b := e.symm (e a + e b)
  neg a := e.symm (- e a)
  mul a b := e.symm (e a * e b)
  add_assoc a b c := by simp [add_assoc]
  zero_add a := by simp
  add_comm a b := by simp [add_comm]
  add_neg a := by simp
  mul_assoc a b c := by simp [mul_assoc]
  one_mul a := by simp
  mul_comm a b := by simp [mul_comm]
  left_distrib a b c := by simp [mul_add]

section tr
variable {α S : Type} [CommRing S] (e : α ≃ S)
theorem tadd (a b : α) : e ((trR e).add a b) = e a + e b := e.apply_symm_apply _
theorem tmul (a b : α) : e ((trR e).mul a b) = e a * e b := e.apply_symm_apply _
theorem tneg (a : α) : e ((trR e).neg a) = - e a := e.apply_symm_apply _
theorem tone : e ((trR e).one) = 1 := e.apply_symm_apply _
theorem tzero : e ((trR e).zero) = 0 := e.apply_symm_apply _
theorem tpow (a : α) (n : ℕ) : e (cPow (trR e).toCRing a n) = e a ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact tone e
  | succ n ih => rw [pow_succ, ← ih]; exact tmul e _ _

def trH (h : S →+* S) : CRingHom (trR e).toCRing (trR e).toCRing where
  toFun x := e.symm (h (e x))
  map_zero := by
    apply e.injective
    show e (e.symm (h (e (trR e).zero))) = e (trR e).zero
    rw [e.apply_symm_apply, tzero, map_zero]
  map_one := by
    apply e.injective
    show e (e.symm (h (e (trR e).one))) = e (trR e).one
    rw [e.apply_symm_apply, tone, map_one]
  map_add a b := by
    apply e.injective
    exact (e.apply_symm_apply _).trans ((congrArg h (tadd e a b)).trans ((map_add h _ _).trans
      ((congrArg₂ (fun x y : S => x + y) (e.apply_symm_apply _) (e.apply_symm_apply _)).symm.trans
        (tadd e _ _).symm)))
  map_mul a b := by
    apply e.injective
    exact (e.apply_symm_apply _).trans ((congrArg h (tmul e a b)).trans ((map_mul h _ _).trans
      ((congrArg₂ (fun x y : S => x * y) (e.apply_symm_apply _) (e.apply_symm_apply _)).symm.trans
        (tmul e _ _).symm)))
end tr

theorem sum_eq (n : ℕ) (f : ℕ → ℤ) : intNatSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

abbrev LS := AddMonoidAlgebra ℤ ℤ

def ev (k : ℤ) : LS →+ ℤ where
  toFun x := x.coeff k
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_def (k : ℤ) (x : LS) : x.coeff k = ev k x := rfl

noncomputable def LF (p : LPolyZ) : LS :=
  ∑ i ∈ Finset.range p.coeffs.length, AddMonoidAlgebra.single (p.lo + (i : ℤ)) (p.coeffs.getD i 0)

theorem pcoeff_nat (p : LPolyZ) (n : ℕ) : p.coeff (p.lo + n) = p.coeffs.getD n 0 := by
  unfold LPolyZ.coeff
  rw [if_neg (by omega)]
  have : (p.lo + (n : ℤ) - p.lo).toNat = n := by omega
  simp only [this]

theorem LF_coeff (p : LPolyZ) (k : ℤ) : (LF p).coeff k = p.coeff k := by
  rw [ev_def, LF, map_sum]
  simp only [← ev_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hk : k < p.lo
  · rw [LPolyZ.coeff, if_pos hk]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = p.lo + n := ⟨(k - p.lo).toNat, by omega⟩
    rw [pcoeff_nat]
    simp only [add_right_inj, Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]

theorem LS_ext {x y : LS} (h : ∀ k, x.coeff k = y.coeff k) : x = y := by
  ext k; exact h k

theorem LS_bound (f : LS) : ∃ N : ℕ, ∀ k : ℤ, N < k.natAbs → f.coeff k = 0 := by
  refine ⟨f.coeff.support.sup Int.natAbs, fun k hk => ?_⟩
  by_contra hne
  have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hne)
  omega

noncomputable def eL : ZLaurent ≃ LS :=
  Equiv.ofBijective (Quot.lift LF (fun p q h => LS_ext fun k => by
    rw [LF_coeff, LF_coeff]; exact h k)) (by
    constructor
    · intro x y
      induction x using Quot.ind with | _ p => ?_
      induction y using Quot.ind with | _ q => ?_
      intro h
      apply Quot.sound
      intro k
      have h' : LF p = LF q := h
      rw [← LF_coeff, h', LF_coeff]
    · intro f
      obtain ⟨N, hN⟩ := LS_bound f
      refine ⟨Quot.mk _ ⟨-(N : ℤ), (List.range (2*N+1)).map (fun i : ℕ => f.coeff (-(N : ℤ) + i))⟩, ?_⟩
      show LF _ = f
      apply LS_ext
      intro k
      rw [LF_coeff]
      by_cases hk : k < -(N : ℤ)
      · rw [LPolyZ.coeff, if_pos hk, hN k (by omega)]
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(N : ℤ) + n := ⟨(k + N).toNat, by omega⟩
        refine (pcoeff_nat ⟨-(N : ℤ), _⟩ n).trans ?_
        by_cases hn : n < 2*N+1
        · simp [List.getD_eq_getElem?_getD, hn]
        · rw [List.getD_eq_default _ _ (by simp; omega), hN _ (by omega)])

theorem eL_mk (p : LPolyZ) : eL (Quot.mk LPolyZRel p) = LF p := rfl

theorem eL_coeff (p : ZLaurent) (k : ℤ) : (eL p).coeff k = p.coeff k := by
  induction p using Quot.ind with | _ p => ?_
  exact LF_coeff p k

theorem eL_monom (c n : ℤ) : eL (zLaurentMonom c n) = AddMonoidAlgebra.single n c := by
  show LF _ = _
  simp [LF]

theorem stdL : IsStandardLaurentRing (trR eL) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply eL.injective
    rw [tzero, eL_monom, AddMonoidAlgebra.single_zero]
  · apply eL.injective
    rw [tone, eL_monom]; rfl
  · intro p q k
    rw [← eL_coeff, tadd, ← eL_coeff, ← eL_coeff]; rfl
  · intro p q k
    rw [← eL_coeff]
    refine (congrArg (fun x : LS => x.coeff k) (tmul eL _ _)).trans ?_
    show (LF p * LF q).coeff k = _
    rw [sum_eq]
    conv_lhs => rw [LF]
    rw [Finset.sum_mul, ev_def, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ev_def, AddMonoidAlgebra.coeff_single_mul_apply, LF_coeff, pcoeff_nat]
    congr 2
    ring

theorem mulco (f g : LS) (k : ℤ) :
    (f * g).coeff k = ∑ m ∈ f.coeff.support, f.coeff m * g.coeff (k - m) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul, ev_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ev_def, AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  ring

theorem one_co : (1 : LS).coeff 0 = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]; simp

theorem co0 (f g : LS) (h : ∀ m : ℤ, m ≠ 0 → f.coeff m * g.coeff (0 - m) = 0) (h1 : f * g = 1) :
    f.coeff 0 * g.coeff 0 = 1 := by
  have := mulco f g 0
  rw [h1, one_co, Finset.sum_eq_single 0] at this
  · simpa using this.symm
  · intro m _ hm; exact h m hm
  · intro hn
    rw [Finsupp.notMem_support_iff.1 hn, zero_mul]

theorem rigid (U U' V V' : LS) (a b : ℤ) (hU : U * U' = 1) (hV : V * V' = 1)
    (u0 : ∀ k < 0, U.coeff k = 0) (u0' : ∀ k < 0, U'.coeff k = 0)
    (v0 : ∀ k > 0, V.coeff k = 0) (v0' : ∀ k > 0, V'.coeff k = 0)
    (h : AddMonoidAlgebra.single a 1 * V = U * AddMonoidAlgebra.single b 1) : a = b := by
  have cU := co0 U U' (fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [u0 m h, zero_mul]
    · rw [u0' (0 - m) (by omega), mul_zero]) hU
  have cV := co0 V V' (fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [v0' (0 - m) (by omega), mul_zero]
    · rw [v0 m h, zero_mul]) hV
  have h' : (AddMonoidAlgebra.single a 1 : LS) * U' = AddMonoidAlgebra.single b 1 * V' := by
    linear_combination U' * V' * h - AddMonoidAlgebra.single a 1 * U' * hV
      + AddMonoidAlgebra.single b 1 * V' * hU
  rw [mul_comm U] at h
  have e1 := congrArg (fun x : LS => x.coeff a) h
  have e2 := congrArg (fun x : LS => x.coeff a) h'
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_cancel] at e1 e2
  have g1 : ¬ (-b + a < 0) := fun hl => by
    rw [u0 _ hl] at e1; rw [e1] at cV; simp at cV
  have g2 : ¬ (-b + a > 0) := fun hl => by
    rw [v0' _ hl] at e2; rw [e2] at cU; simp at cU
  omega

theorem rigidL (a b : ℤ) (h : ∃ (u₁ u₂ : CUnit (trR eL).toCRing),
          IsNonNegLaurent u₁.val ∧ IsNonNegLaurent u₁.inv ∧
          IsNonPosLaurent u₂.val ∧ IsNonPosLaurent u₂.inv ∧
          (trR eL).mul (zLaurentMonom 1 a) u₂.val = (trR eL).mul u₁.val (zLaurentMonom 1 b)) :
    a = b := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  have hu := (tmul eL u.val u.inv).symm.trans ((congrArg eL u.val_mul_inv).trans (tone eL))
  have hv := (tmul eL v.val v.inv).symm.trans ((congrArg eL v.val_mul_inv).trans (tone eL))
  have h6 := (tmul eL (zLaurentMonom 1 a) v.val).symm.trans
    ((congrArg eL h5).trans (tmul eL u.val (zLaurentMonom 1 b)))
  rw [eL_monom, eL_monom] at h6
  exact rigid _ _ _ _ a b hu hv (fun k hk => (eL_coeff _ _).trans (h1 k hk))
    (fun k hk => (eL_coeff _ _).trans (h2 k hk)) (fun k hk => (eL_coeff _ _).trans (h3 k hk))
    (fun k hk => (eL_coeff _ _).trans (h4 k hk)) h6

theorem one_coeff_ne (k : ℤ) (hk : k ≠ 0) : ((trR eL).one).coeff k = 0 := by
  rw [← eL_coeff, tone, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg (Ne.symm hk)]

theorem part3 : Part3LogCanonicalAndDegreeFormula := by
  refine ⟨?_, trR eL, stdL, ?_, ?_⟩
  · intro I CY CX q KY KX E D r hr h hK
    exact part3a q KY KX E D r hr h hK
  · intro a b
    refine ⟨rigidL a b, ?_⟩
    rintro rfl
    let o : CUnit (trR eL).toCRing := ⟨(trR eL).one, (trR eL).one, (trR eL).one_mul _⟩
    exact ⟨o, o, fun k hk => one_coeff_ne k (by omega), fun k hk => one_coeff_ne k (by omega),
      fun k hk => one_coeff_ne k (by omega), fun k hk => one_coeff_ne k (by omega),
      (trR eL).mul_comm _ _⟩
  · intro f r d mE mD h
    have h := rigidL _ _ h
    refine ⟨h, ?_, ?_⟩
    · rintro rfl
      linear_combination r * h
    · rintro rfl rfl
      linear_combination h

/-! bivariate -/

noncomputable def PF (p : BiPolyZ) : Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Finset.range p.length, Polynomial.monomial i
    (∑ j ∈ Finset.range (p.getD i []).length, Polynomial.monomial j ((p.getD i []).getD j 0))

theorem PF_coeff (p : BiPolyZ) (i j : ℕ) : ((PF p).coeff i).coeff j = biCoeff p i j := by
  unfold PF biCoeff
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h'
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  · rw [List.getD_eq_default p _ (by omega)]
    simp

theorem P_ext {x y : Polynomial (Polynomial ℤ)}
    (h : ∀ i j, (x.coeff i).coeff j = (y.coeff i).coeff j) : x = y :=
  Polynomial.ext fun i => Polynomial.ext fun j => h i j

noncomputable def eX : ZXY ≃ Polynomial (Polynomial ℤ) :=
  Equiv.ofBijective (Quot.lift PF (fun p q h => P_ext fun i j => by
    rw [PF_coeff, PF_coeff]; exact h i j)) (by
    constructor
    · intro x y
      induction x using Quot.ind with | _ p => ?_
      induction y using Quot.ind with | _ q => ?_
      intro h
      apply Quot.sound
      intro i j
      have h' : PF p = PF q := h
      rw [← PF_coeff, h', PF_coeff]
    · intro f
      refine ⟨Quot.mk _ ((List.range (f.natDegree+1)).map (fun i =>
        (List.range ((f.coeff i).natDegree+1)).map (fun j => (f.coeff i).coeff j))), ?_⟩
      show PF _ = f
      apply P_ext
      intro i j
      rw [PF_coeff, biCoeff]
      by_cases hi : i < f.natDegree + 1
      · have : ((List.range (f.natDegree+1)).map (fun i =>
          (List.range ((f.coeff i).natDegree+1)).map (fun j => (f.coeff i).coeff j))).getD i [] =
          (List.range ((f.coeff i).natDegree+1)).map (fun j => (f.coeff i).coeff j) := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [this]
        by_cases hj : j < (f.coeff i).natDegree + 1
        · simp [List.getD_eq_getElem?_getD, hj]
        · rw [List.getD_eq_default _ _ (by simp; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · rw [List.getD_eq_default (List.map _ _) _ (by simp; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega)]
        simp)

theorem eX_coeff (p : ZXY) (i j : ℕ) : ((eX p).coeff i).coeff j = p.coeff i j := by
  induction p using Quot.ind with | _ p => ?_
  exact PF_coeff p i j

theorem eX_x : eX zxyX = Polynomial.X := by
  show PF _ = _
  simp [PF, Finset.sum_range_succ, Polynomial.X]

theorem eX_y : eX zxyY = Polynomial.C Polynomial.X := by
  show PF _ = _
  simp [PF, Finset.sum_range_succ, Polynomial.X]

theorem stdX : IsStandardBivarRing (trR eX) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [← eX_coeff, tzero]; simp
  · intro i j
    rw [← eX_coeff, tone, Polynomial.coeff_one]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Polynomial.coeff_one]
  · intro p q i j
    rw [← eX_coeff, tadd, ← eX_coeff, ← eX_coeff]; simp
  · intro p q i j
    rw [← eX_coeff, tmul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (eX p).coeff a * (eX q).coeff b),
      Polynomial.finsetSum_coeff, sum_eq]
    apply Finset.sum_congr rfl
    intro a _
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b c => ((eX p).coeff a).coeff b * ((eX q).coeff (i - a)).coeff c), sum_eq]
    apply Finset.sum_congr rfl
    intro b _
    rw [eX_coeff, eX_coeff]

theorem part4a : ∃ (A : CRingOn ZXY),
      IsStandardBivarRing A ∧
      IsNonZeroDiv A.toCRing zxyX ∧
      ∀ r : Nat, 1 ≤ r →
        ∃ (phi : CRingHom A.toCRing A.toCRing),
          phi.toFun zxyX = cPow A.toCRing zxyX r ∧
          phi.toFun zxyY = zxyY ∧
          (2 ≤ r → ∀ y : ZXY, InPrincipalPow A.toCRing zxyX 1 y →
            InPrincipalPow A.toCRing zxyX 2 (phi.toFun y)) ∧
          gradedGen A.toCRing zxyX r ≠ gradedZero A.toCRing zxyX r := by
  refine ⟨trR eX, stdX, ?_, ?_⟩
  · intro a b h
    have h' := (tmul eX a zxyX).symm.trans ((congrArg eX h).trans (tmul eX b zxyX))
    rw [eX_x] at h'
    exact eX.injective (mul_right_cancel₀ Polynomial.X_ne_zero h')
  · intro r hr
    have hx : (trH eX (Polynomial.expand (Polynomial ℤ) r).toRingHom).toFun zxyX =
        cPow (trR eX).toCRing zxyX r := by
      apply eX.injective
      rw [tpow]
      refine (eX.apply_symm_apply _).trans ?_
      rw [eX_x]
      exact Polynomial.expand_X r
    refine ⟨trH eX (Polynomial.expand (Polynomial ℤ) r).toRingHom, hx, ?_, ?_, ?_⟩
    · apply eX.injective
      refine (eX.apply_symm_apply _).trans ?_
      rw [eX_y]
      exact Polynomial.expand_C r _
    · intro h2
      let o : CUnit (trR eX).toCRing := ⟨(trR eX).one, (trR eX).one, (trR eX).one_mul _⟩
      refine part2.1 (trH eX (Polynomial.expand (Polynomial ℤ) r).toRingHom) zxyX zxyX o r h2 ?_
      rw [hx]
      exact ((trR eX).one_mul _).symm
    · intro h
      obtain ⟨c, h⟩ := graded_exact _ _ _ _ _ h
      have h' := congrArg eX h
      have e1 := (tadd eX (cPow (trR eX).toCRing zxyX r) ((trR eX).neg (trR eX).zero)).symm.trans
        (h'.trans (tmul eX c (cPow (trR eX).toCRing zxyX (r+1))))
      rw [tneg, tzero, tpow, tpow, eX_x] at e1
      have e2 := congrArg (fun p => Polynomial.coeff p r) e1
      simp [Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_pow] at e2

theorem part4b : ∃ (R : CRingOn ZLaurent),
      IsStandardLaurentRing R ∧
      ∀ r : Nat, 1 ≤ r →
        let C : CechCover Bool :=
          { ring := fun _ => R.toCRing
            overlap := fun _ _ => R.toCRing
            resL := fun _ _ =>
              { toFun := fun x => x, map_zero := rfl, map_one := rfl,
                map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
            resR := fun _ _ =>
              { toFun := fun x => x, map_zero := rfl, map_one := rfl,
                map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl } }
        ∃ (qD : CechCoverMap C C) (ND NE : LineBundleData C),
          (ND.tau false true).val = zLaurentMonom 1 1 ∧
          (NE.tau false true).val = zLaurentMonom 1 1 ∧
          ((lbPullback qD NE).tau false true).val = zLaurentMonom 1 (r : Int) ∧
          LineBundleIso (lbPullback qD NE) (lbPow ND r) := by
  refine ⟨trR eL, stdL, ?_⟩
  intro r hr C
  let φ : CRingHom (trR eL).toCRing (trR eL).toCRing :=
    trH eL (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (r : ℤ)))
  have hφ : φ.toFun (zLaurentMonom 1 1) = zLaurentMonom 1 (r : ℤ) := by
    apply eL.injective
    refine (eL.apply_symm_apply _).trans ?_
    rw [eL_monom, eL_monom]
    refine (AddMonoidAlgebra.mapDomain_single).trans ?_
    simp
  have hp : cPow (trR eL).toCRing (zLaurentMonom 1 1) r = zLaurentMonom 1 (r : ℤ) := by
    apply eL.injective
    rw [tpow, eL_monom, eL_monom, AddMonoidAlgebra.single_pow]
    simp
  let t : CUnit (trR eL).toCRing := ⟨zLaurentMonom 1 1, zLaurentMonom 1 (-1), by
    apply eL.injective
    refine (tmul eL _ _).trans ?_
    refine Eq.trans ?_ (tone eL).symm
    rw [eL_monom, eL_monom, AddMonoidAlgebra.single_mul_single]
    rfl⟩
  let L : LineBundleData C := ⟨fun _ _ => t⟩
  refine ⟨⟨fun _ => φ, fun _ _ => φ, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, L, L, rfl, rfl, hφ, ?_⟩
  refine ⟨fun _ => ⟨(trR eL).one, (trR eL).one, (trR eL).one_mul _⟩, fun i j => ?_⟩
  rw [lbPow_c]
  show (trR eL).mul (φ.toFun (zLaurentMonom 1 1)) (trR eL).one =
    (trR eL).mul (trR eL).one (cPow (trR eL).toCRing (zLaurentMonom 1 1) r)
  rw [hφ, hp, (trR eL).mul_comm]

end OMA.PF231456

theorem OMA.solution : type_of% @OMA.S_mo_231456.main := by
  exact ⟨OMA.PF231456.part1, OMA.PF231456.part2, OMA.PF231456.part3,
    OMA.PF231456.part4a, OMA.PF231456.part4b⟩
