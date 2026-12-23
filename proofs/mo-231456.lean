import OMAStatements.S_mo_231456
import Mathlib
-- Credit: @pankajarm
namespace OMA.X260B

open OMA.S_mo_231456

lemma cr_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
    _ = R.add (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) (R.mul a R.zero) := by
        rw [R.add_neg]
    _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) := by
        rw [R.add_comm (R.mul a R.zero) (R.neg _), R.add_assoc]
    _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [← h]
    _ = R.zero := by rw [R.add_comm]; exact R.add_neg _

def crOf (R : CRing) : CommRing R.carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero a := show R.add a R.zero = a by rw [R.add_comm]; exact R.zero_add a
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := show R.add (R.neg a) a = R.zero by rw [R.add_comm]; exact R.add_neg a
  sub_eq_add_neg _ _ := rfl
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one a := show R.mul a R.one = a by rw [R.mul_comm]; exact R.one_mul a
  zero_mul a := show R.mul R.zero a = R.zero by rw [R.mul_comm]; exact cr_mul_zero R a
  mul_zero a := cr_mul_zero R a
  left_distrib := R.left_distrib
  right_distrib a b c := show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
  mul_comm := R.mul_comm
  npow n a := cPow R a n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

instance crInst (R : CRing) : CommRing R.carrier := crOf R

lemma cm (R : CRing) (a b : R.carrier) : R.mul a b = a * b := rfl
lemma ca (R : CRing) (a b : R.carrier) : R.add a b = a + b := rfl
lemma cn (R : CRing) (a : R.carrier) : R.neg a = -a := rfl
lemma c0 (R : CRing) : R.zero = 0 := rfl
lemma c1 (R : CRing) : R.one = 1 := rfl
lemma cp (R : CRing) (a : R.carrier) (n : Nat) : cPow R a n = a ^ n := rfl

lemma hom_pow {R S : CRing} (φ : CRingHom R S) (a : R.carrier) (n : Nat) :
    φ.toFun (cPow R a n) = cPow S (φ.toFun a) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => show φ.toFun (R.mul _ a) = S.mul _ _; rw [φ.map_mul, ih]

lemma nzd_pow (R : CRing) (f : R.carrier) (h : IsNonZeroDiv R f) (n : Nat) :
    IsNonZeroDiv R (cPow R f n) := by
  induction n with
  | zero => intro a b hab; simpa [cm, c1, cp] using hab
  | succ n ih =>
    intro a b hab
    apply ih
    apply h
    simp only [cm, cp, pow_succ] at hab ⊢
    rw [mul_assoc, mul_assoc, hab]

lemma lbPow_val {I : Type} {C : CechCover I} (L : LineBundleData C) (r : Nat) (i j : I) :
    ((lbPow L r).tau i j).val = cPow (C.overlap i j) (L.tau i j).val r := by
  induction r with
  | zero => rfl
  | succ r ih => show (C.overlap i j).mul ((lbPow L r).tau i j).val (L.tau i j).val = _; rw [ih]; rfl

lemma p1core {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
    (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat) (u : ∀ i : I, CUnit (CX.ring i))
    (hu : ∀ i : I, (q.onOpen i).toFun (E.locEq i) =
        (CX.ring i).mul (u i).val (cPow (CX.ring i) (D.locEq i) r)) (i j : I) :
    (CX.overlap i j).mul ((q.onOverlap i j).toFun (E.trans.tau i j).val)
        ((CX.resR i j).toFun (u j).val) =
      (CX.overlap i j).mul ((CX.resL i j).toFun (u i).val)
        (cPow (CX.overlap i j) (D.trans.tau i j).val r) := by
  have g := congrArg (q.onOverlap i j).toFun (E.glue i j)
  rw [(q.onOverlap i j).map_mul, q.commL, q.commR, hu i, hu j, (CX.resL i j).map_mul,
    (CX.resR i j).map_mul, hom_pow, hom_pow, D.glue i j] at g
  apply nzd_pow _ _ (D.locEq_regular_overlap i j) r
  simp only [cm, cp] at g ⊢
  rw [mul_pow] at g
  linear_combination (-1 : (CX.overlap i j).carrier) * g

theorem part1 : Part1NormalBundleCocycleIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro I CY CX q E D r ⟨u, hu⟩
    refine ⟨u, fun i j => ?_⟩
    show (CX.overlap i j).mul ((q.onOverlap i j).toFun (E.trans.tau i j).val)
        ((CX.resR i j).toFun (u j).val) = (CX.overlap i j).mul ((CX.resL i j).toFun (u i).val)
        ((lbPow (divisorBundle D) r).tau i j).val
    rw [lbPow_val]
    exact p1core q E D r u hu i j
  · intro I CY CX CE CD q inclE inclD qD E D r hcomm ⟨u, hu⟩
    refine ⟨fun i => ⟨(inclD.onOpen i).toFun (u i).val, (inclD.onOpen i).toFun (u i).inv, by
      rw [← (inclD.onOpen i).map_mul, (u i).val_mul_inv, (inclD.onOpen i).map_one]⟩, fun i j => ?_⟩
    show (CD.overlap i j).mul ((qD.onOverlap i j).toFun ((inclE.onOverlap i j).toFun
        (E.trans.tau i j).val)) ((CD.resR i j).toFun ((inclD.onOpen j).toFun (u j).val)) =
      (CD.overlap i j).mul ((CD.resL i j).toFun ((inclD.onOpen i).toFun (u i).val))
        ((lbPow (normalBundle inclD D) r).tau i j).val
    rw [lbPow_val, hcomm, ← inclD.commL, ← inclD.commR, ← (inclD.onOverlap i j).map_mul,
      p1core q E D r u hu i j, (inclD.onOverlap i j).map_mul, hom_pow]
    rfl
  · intro I CY CX CE CD q inclE inclD qD E D hcomm hr
    obtain ⟨u, hu⟩ := hr
    refine ⟨fun i => ⟨(inclD.onOpen i).toFun (u i).val, (inclD.onOpen i).toFun (u i).inv, by
      rw [← (inclD.onOpen i).map_mul, (u i).val_mul_inv, (inclD.onOpen i).map_one]⟩, fun i j => ?_⟩
    show (CD.overlap i j).mul ((qD.onOverlap i j).toFun ((inclE.onOverlap i j).toFun
        (E.trans.tau i j).val)) ((CD.resR i j).toFun ((inclD.onOpen j).toFun (u j).val)) =
      (CD.overlap i j).mul ((CD.resL i j).toFun ((inclD.onOpen i).toFun (u i).val))
        ((inclD.onOverlap i j).toFun (D.trans.tau i j).val)
    have h1 := p1core q E D 1 u hu i j
    rw [hcomm, ← inclD.commL, ← inclD.commR, ← (inclD.onOverlap i j).map_mul, h1,
      (inclD.onOverlap i j).map_mul]
    congr 1
    exact congrArg (inclD.onOverlap i j).toFun ((CX.overlap i j).one_mul _)

theorem part2 : Part2ConormalVanishingAndHigherPower := by
  refine ⟨?_, ?_, ?_⟩
  · intro B A phi g f u r hr hg y ⟨a, ha⟩
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    refine ⟨A.mul (A.mul (phi.toFun a) u.val) (cPow A f k), ?_⟩
    rw [ha, phi.map_mul, hom_pow, hg]
    simp only [cm, cp]
    ring
  · intro B A phi g f u r hr hg y ⟨a, ha⟩
    refine ⟨A.mul (phi.toFun a) u.val, ?_⟩
    rw [ha, phi.map_mul, hom_pow, hg]
    simp only [cm, cp]
    ring
  · intro A f r hf
    have wd : ∀ a b : A.carrier, ModPrincipalPow A f 1 a b →
        scaleGenRaw A f r a = scaleGenRaw A f r b := by
      intro a b ⟨c, hc⟩
      apply Quot.sound
      refine ⟨c, ?_⟩
      simp only [cm, cp, ca, cn] at hc ⊢
      linear_combination f ^ r * hc
    have equiv : ∀ x y, Relation.EqvGen (IdealPowRel A f r) x y → IdealPowRel A f r x y := by
      intro x y h
      induction h with
      | rel _ _ h => exact h
      | refl x => exact ⟨0, by simp only [cm, cp, ca, cn]; ring⟩
      | symm x y _ ih =>
        obtain ⟨c, hc⟩ := ih
        refine ⟨-c, ?_⟩
        simp only [cm, cp, ca, cn] at hc ⊢
        linear_combination (-1 : A.carrier) * hc
      | trans x y z _ _ ih1 ih2 =>
        obtain ⟨c, hc⟩ := ih1
        obtain ⟨d, hd⟩ := ih2
        refine ⟨c + d, ?_⟩
        simp only [cm, cp, ca, cn] at hc hd ⊢
        linear_combination hc + hd
    refine ⟨Quot.lift (scaleGenRaw A f r) wd, fun a => rfl, ?_, ?_⟩
    · intro x y hxy
      induction x using Quot.ind with | mk a => ?_
      induction y using Quot.ind with | mk b => ?_
      have h2 := equiv _ _ (Quot.eqvGen_exact hxy)
      obtain ⟨c, hc⟩ := h2
      apply Quot.sound
      refine ⟨c, ?_⟩
      have hn := nzd_pow A f hf r
      have := hn (a + -b) (c * f) (by
        simp only [cm, cp, ca, cn] at hc ⊢
        linear_combination hc)
      simp only [cm, cp, ca, cn] at this ⊢
      rw [this]; ring
    · intro z
      induction z using Quot.ind with | mk z => ?_
      obtain ⟨x, a, ha⟩ := z
      refine ⟨Quot.mk _ a, ?_⟩
      show Quot.mk _ _ = Quot.mk _ _
      congr 1
      exact Subtype.ext ha.symm

theorem part3a {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
      (KY : LineBundleData CY) (KX : LineBundleData CX)
      (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat) (hr : 1 ≤ r)
      (hram : RamifiedPullback q E D r)
      (hK : LineBundleIso KX (lbTensor (lbPullback q KY) (lbPow (divisorBundle D) (r - 1)))) :
      LineBundleIso (lbTensor KX (divisorBundle D))
        (lbPullback q (lbTensor KY (divisorBundle E))) := by
  obtain ⟨u, hu⟩ := hram
  obtain ⟨v, hv⟩ := hK
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  refine ⟨fun i => ⟨(CX.ring i).mul (v i).val (u i).inv, (CX.ring i).mul (u i).val (v i).inv, ?_⟩,
    fun i j => ?_⟩
  · have h1 := (u i).val_mul_inv
    have h2 := (v i).val_mul_inv
    simp only [cm, c1] at h1 h2 ⊢
    linear_combination ((u i).val * (u i).inv) * h2 + h1
  · have h1 := p1core q E D (k + 1) u hu i j
    have h2 := hv i j
    have hUi := congrArg (CX.resL i j).toFun (u i).val_mul_inv
    have hUj := congrArg (CX.resR i j).toFun (u j).val_mul_inv
    rw [(CX.resL i j).map_mul, (CX.resL i j).map_one] at hUi
    rw [(CX.resR i j).map_mul, (CX.resR i j).map_one] at hUj
    show (CX.overlap i j).mul ((CX.overlap i j).mul (KX.tau i j).val (D.trans.tau i j).val)
        ((CX.resR i j).toFun ((CX.ring j).mul (v j).val (u j).inv)) =
      (CX.overlap i j).mul ((CX.resL i j).toFun ((CX.ring i).mul (v i).val (u i).inv))
        ((q.onOverlap i j).toFun ((CY.overlap i j).mul (KY.tau i j).val (E.trans.tau i j).val))
    rw [(CX.resR i j).map_mul, (CX.resL i j).map_mul, (q.onOverlap i j).map_mul]
    change (CX.overlap i j).mul (KX.tau i j).val ((CX.resR i j).toFun (v j).val) =
      (CX.overlap i j).mul ((CX.resL i j).toFun (v i).val)
        ((CX.overlap i j).mul ((q.onOverlap i j).toFun (KY.tau i j).val)
          ((lbPow D.trans k).tau i j).val) at h2
    rw [lbPow_val] at h2
    simp only [cm, cp, c1, pow_succ] at h1 h2 hUi hUj ⊢
    linear_combination ((D.trans.tau i j).val * (CX.resR i j).toFun (u j).inv) * h2
      - ((CX.resL i j).toFun (v i).val * (q.onOverlap i j).toFun (KY.tau i j).val *
          (CX.resL i j).toFun (u i).inv * (CX.resR i j).toFun (u j).inv) * h1
      + ((CX.resL i j).toFun (v i).val * (q.onOverlap i j).toFun (KY.tau i j).val *
          (CX.resL i j).toFun (u i).inv * (q.onOverlap i j).toFun (E.trans.tau i j).val) * hUj
      - ((CX.resL i j).toFun (v i).val * (q.onOverlap i j).toFun (KY.tau i j).val *
          (CX.resR i j).toFun (u j).inv * (D.trans.tau i j).val ^ k *
          (D.trans.tau i j).val) * hUi

end OMA.X260B

namespace OMA.X260B

open OMA.S_mo_231456

def transOn {α β : Type} [CommRing β] (e : α ≃ β) : CRingOn α where
  zero := e.symm 0
  one := e.symm 1
  add a b := e.symm (e a + e b)
  neg a := e.symm (-e a)
  mul a b := e.symm (e a * e b)
  add_assoc a b c := by simp [add_assoc]
  zero_add a := by simp
  add_comm a b := by simp [add_comm]
  add_neg a := by simp
  mul_assoc a b c := by simp [mul_assoc]
  one_mul a := by simp
  mul_comm a b := by simp [mul_comm]
  left_distrib a b c := by simp [mul_add]

section
variable {α β : Type} [CommRing β] (e : α ≃ β)

lemma te_mul (a b : α) : e ((transOn e).toCRing.mul a b) = e a * e b := e.apply_symm_apply _
lemma te_add (a b : α) : e ((transOn e).toCRing.add a b) = e a + e b := e.apply_symm_apply _
lemma te_neg (a : α) : e ((transOn e).toCRing.neg a) = - e a := e.apply_symm_apply _
lemma te_zero : e (transOn e).toCRing.zero = 0 := e.apply_symm_apply _
lemma te_one : e (transOn e).toCRing.one = 1 := e.apply_symm_apply _
lemma te_mul' (a b : α) : e ((transOn e).mul a b) = e a * e b := e.apply_symm_apply _
lemma te_add' (a b : α) : e ((transOn e).add a b) = e a + e b := e.apply_symm_apply _
lemma te_zero' : e (transOn e).zero = 0 := e.apply_symm_apply _
lemma te_one' : e (transOn e).one = 1 := e.apply_symm_apply _
lemma te_pow (a : α) (n : Nat) : e (cPow (transOn e).toCRing a n) = e a ^ n := by
  induction n with
  | zero => show e (transOn e).toCRing.one = _; exact (te_one e).trans (pow_zero _).symm
  | succ n ih =>
    show e ((transOn e).toCRing.mul (cPow (transOn e).toCRing a n) a) = _
    exact (te_mul e (cPow (transOn e).toCRing a n) a).trans (by rw [ih, pow_succ])

def homOf (φ : β →+* β) : CRingHom (transOn e).toCRing (transOn e).toCRing where
  toFun x := e.symm (φ (e x))
  map_zero := by show e.symm (φ (e (e.symm 0))) = e.symm 0; simp
  map_one := by show e.symm (φ (e (e.symm 1))) = e.symm 1; simp
  map_add a b := by
    show e.symm (φ (e (e.symm (e a + e b)))) = e.symm (e (e.symm (φ (e a))) + e (e.symm (φ (e b))))
    simp
  map_mul a b := by
    show e.symm (φ (e (e.symm (e a * e b)))) = e.symm (e (e.symm (φ (e a))) * e (e.symm (φ (e b))))
    simp

lemma homOf_apply (φ : β →+* β) (x : α) : e ((homOf e φ).toFun x) = φ (e x) :=
  e.apply_symm_apply _

end

lemma intNatSum_eq (n : Nat) (f : Nat → Int) : intNatSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-! Bivariate polynomials -/

abbrev P2 := Polynomial (Polynomial ℤ)

noncomputable def polyL (l : List ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range l.length, Polynomial.monomial j (l.getD j 0)

lemma polyL_coeff (l : List ℤ) (j : Nat) : (polyL l).coeff j = l.getD j 0 := by
  unfold polyL
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default]; simpa using h

noncomputable def bip (p : BiPolyZ) : P2 :=
  ∑ i ∈ Finset.range p.length, Polynomial.monomial i (polyL (p.getD i []))

lemma bip_coeff0 (p : BiPolyZ) (i : Nat) : (bip p).coeff i = polyL (p.getD i []) := by
  unfold bip
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default]
    · rfl
    · simpa using h

lemma bip_coeff (p : BiPolyZ) (i j : Nat) : ((bip p).coeff i).coeff j = biCoeff p i j := by
  rw [bip_coeff0, polyL_coeff]; rfl

noncomputable def eZ : ZXY → P2 :=
  Quot.lift bip (fun p q h => by ext i j; rw [bip_coeff, bip_coeff]; exact h i j)

lemma eZ_coeff (z : ZXY) (i j : Nat) : ((eZ z).coeff i).coeff j = z.coeff i j := by
  induction z using Quot.ind with | mk p => exact bip_coeff p i j

lemma getD_map_range {γ : Type} (n i : Nat) (f : Nat → γ) (d : γ) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default]; simp; omega

lemma eZ_bij : Function.Bijective eZ := by
  constructor
  · intro a b h
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    apply Quot.sound
    intro i j
    rw [← bip_coeff, ← bip_coeff]
    have h' : bip a = bip b := h
    rw [h']
  · intro P
    refine ⟨Quot.mk _ ((List.range (P.natDegree + 1)).map (fun i =>
      (List.range ((P.coeff i).natDegree + 1)).map (fun j => (P.coeff i).coeff j))), ?_⟩
    ext i j
    erw [bip_coeff]
    unfold biCoeff
    rw [getD_map_range]
    split_ifs with h1
    · rw [getD_map_range]
      split_ifs with h2
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]
      simp

noncomputable def eZe : ZXY ≃ P2 := Equiv.ofBijective eZ eZ_bij

lemma eZe_coeff (z : ZXY) (i j : Nat) : ((eZe z).coeff i).coeff j = z.coeff i j := eZ_coeff z i j

lemma eZ_X : eZe zxyX = Polynomial.X := by
  ext i j
  rw [eZe_coeff]
  show biCoeff _ i j = _
  rcases i with _ | _ | i
  · simp [biCoeff]
  · rcases j with _ | j <;> simp [biCoeff, Polynomial.coeff_one]
  · simp [biCoeff, Polynomial.coeff_X]

lemma eZ_Y : eZe zxyY = Polynomial.C Polynomial.X := by
  ext i j
  rw [eZe_coeff]
  show biCoeff _ i j = _
  rcases i with _ | i
  · rcases j with _ | _ | j <;> simp [biCoeff, Polynomial.coeff_X]
  · simp [biCoeff]

noncomputable def Ab : CRingOn ZXY := transOn eZe

lemma Ab_std : IsStandardBivarRing Ab := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; rw [← eZe_coeff]; unfold Ab; rw [te_zero']; simp
  · intro i j; rw [← eZe_coeff]; unfold Ab; rw [te_one']
    by_cases hi : i = 0
    · subst hi; simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_one, hi]
  · intro p q i j; rw [← eZe_coeff]; unfold Ab; rw [te_add']; simp [eZe_coeff]
  · intro p q i j
    rw [← eZe_coeff]; unfold Ab; rw [te_mul']
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Polynomial.finsetSum_coeff, intNatSum_eq]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, intNatSum_eq]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [eZe_coeff, eZe_coeff]

end OMA.X260B

namespace OMA.X260B

open OMA.S_mo_231456

lemma ab_mul (a b : ZXY) : eZe (Ab.toCRing.mul a b) = eZe a * eZe b := te_mul eZe a b
lemma ab_add (a b : ZXY) : eZe (Ab.toCRing.add a b) = eZe a + eZe b := te_add eZe a b
lemma ab_neg (a : ZXY) : eZe (Ab.toCRing.neg a) = - eZe a := te_neg eZe a
lemma ab_zero : eZe Ab.toCRing.zero = 0 := te_zero eZe
lemma ab_pow (a : ZXY) (n : Nat) : eZe (cPow Ab.toCRing a n) = eZe a ^ n := te_pow eZe a n

noncomputable def phiR (r : Nat) : CRingHom Ab.toCRing Ab.toCRing :=
  homOf eZe (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ r))

lemma phiR_apply (r : Nat) (x : ZXY) :
    eZe ((phiR r).toFun x) = Polynomial.eval₂ Polynomial.C (Polynomial.X ^ r) (eZe x) :=
  homOf_apply eZe _ x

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
  refine ⟨Ab, Ab_std, ?_, ?_⟩
  · intro a b h
    have h' := congrArg eZe h
    erw [ab_mul, ab_mul] at h'
    rw [eZ_X] at h'
    exact eZe.injective (mul_right_cancel₀ Polynomial.X_ne_zero h')
  · intro r hr
    have hx : (phiR r).toFun zxyX = cPow Ab.toCRing zxyX r := by
      apply eZe.injective
      rw [phiR_apply, ab_pow, eZ_X, Polynomial.eval₂_X]
    refine ⟨phiR r, hx, ?_, ?_, ?_⟩
    · apply eZe.injective
      rw [phiR_apply, eZ_Y, Polynomial.eval₂_C]
    · intro hr2 y hy
      exact part2.1 (phiR r) zxyX zxyX ⟨Ab.toCRing.one, Ab.toCRing.one, Ab.toCRing.one_mul _⟩ r
        hr2 (by rw [Ab.toCRing.one_mul]; exact hx) y hy
    · intro heq
      let v : IdealGradedPiece Ab.toCRing zxyX r → ℤ :=
        Quot.lift (fun z => ((eZe z.1).coeff r).coeff 0) (by
          intro z w ⟨c, hc⟩
          have h' := congrArg eZe hc
          erw [ab_add, ab_neg, ab_mul, ab_pow] at h'
          rw [eZ_X] at h'
          have h2 := congrArg (fun P : P2 => P.coeff r) h'
          simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_mul_X_pow'] at h2
          simp only [show ¬ (r + 1 ≤ r) by omega, if_false] at h2
          show ((eZe z.1).coeff r).coeff 0 = ((eZe w.1).coeff r).coeff 0
          rw [eq_neg_of_add_eq_zero_left h2]
          simp)
      have h1 := congrArg v heq
      have e1 : v (gradedGen Ab.toCRing zxyX r) = 1 := by
        show ((eZe (cPow Ab.toCRing zxyX r)).coeff r).coeff 0 = 1
        rw [ab_pow, eZ_X]; simp
      have e2 : v (gradedZero Ab.toCRing zxyX r) = 0 := by
        show ((eZe Ab.toCRing.zero).coeff r).coeff 0 = 0
        rw [ab_zero]; simp
      rw [e1, e2] at h1
      exact one_ne_zero h1

/-! Laurent polynomials -/

abbrev LZ := AddMonoidAlgebra ℤ ℤ

lemma lcoeff_supp (p : LPolyZ) (k : ℤ) (h : p.coeff k ≠ 0) :
    p.lo ≤ k ∧ (k - p.lo).toNat < p.coeffs.length := by
  unfold LPolyZ.coeff at h
  split_ifs at h with h1
  · exact absurd rfl h
  · refine ⟨by omega, ?_⟩
    by_contra h2
    push Not at h2
    exact h (List.getD_eq_default _ _ h2)

lemma lfin (p : LPolyZ) : (Function.support p.coeff).Finite :=
  (Set.finite_Ico p.lo (p.lo + p.coeffs.length)).subset (fun k hk => by
    have := lcoeff_supp p k hk
    exact ⟨this.1, by omega⟩)

noncomputable def lz (p : LPolyZ) : LZ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite p.coeff (lfin p))

lemma lz_coeff (p : LPolyZ) (k : ℤ) : (lz p).coeff k = p.coeff k := rfl

lemma lz_ext {x y : LZ} (h : ∀ k, x.coeff k = y.coeff k) : x = y := by
  ext k; exact h k

noncomputable def eL : ZLaurent → LZ :=
  Quot.lift lz (fun p q h => lz_ext (fun k => h k))

lemma eL_coeff (z : ZLaurent) (k : ℤ) : (eL z).coeff k = z.coeff k := by
  induction z using Quot.ind with | mk p => rfl

lemma eL_bij : Function.Bijective eL := by
  constructor
  · intro a b h
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    apply Quot.sound
    intro k
    rw [← lz_coeff, ← lz_coeff]
    have h' : lz a = lz b := h
    rw [h']
  · intro x
    let N : Nat := x.coeff.support.sup Int.natAbs
    have hN : ∀ k : ℤ, x.coeff k ≠ 0 → k.natAbs ≤ N := fun k hk =>
      Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hk)
    refine ⟨Quot.mk _ ⟨-(N : ℤ), (List.range (2 * N + 1)).map (fun i : Nat => x.coeff ((i : ℤ) - N))⟩, ?_⟩
    apply lz_ext
    intro k
    show LPolyZ.coeff _ k = _
    unfold LPolyZ.coeff
    simp only
    split_ifs with h1
    · by_contra hne
      have := hN k (Ne.symm hne)
      omega
    · rw [getD_map_range]
      split_ifs with h2
      · congr 1; omega
      · by_contra hne
        have := hN k (Ne.symm hne)
        omega

noncomputable def eLe : ZLaurent ≃ LZ := Equiv.ofBijective eL eL_bij

lemma eLe_coeff (z : ZLaurent) (k : ℤ) : (eLe z).coeff k = z.coeff k := eL_coeff z k

lemma eL_monom (c n : ℤ) : eLe (zLaurentMonom c n) = AddMonoidAlgebra.single n c := by
  apply lz_ext
  intro k
  rw [eLe_coeff]
  show LPolyZ.coeff _ k = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  unfold LPolyZ.coeff
  simp only
  rcases lt_trichotomy k n with h | h | h
  · rw [if_pos h, if_neg (by omega)]
  · subst h; simp
  · rw [if_neg (by omega), if_neg (by omega), List.getD_eq_default]
    simp; omega

noncomputable def Rl : CRingOn ZLaurent := transOn eLe

lemma rl_mul (a b : ZLaurent) : eLe (Rl.toCRing.mul a b) = eLe a * eLe b := te_mul eLe a b
lemma rl_mul' (a b : ZLaurent) : eLe (Rl.mul a b) = eLe a * eLe b := te_mul eLe a b
lemma rl_one : eLe Rl.toCRing.one = 1 := te_one eLe
lemma rl_pow (a : ZLaurent) (n : Nat) : eLe (cPow Rl.toCRing a n) = eLe a ^ n := te_pow eLe a n

lemma Rl_std : IsStandardLaurentRing Rl := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply eLe.injective
    rw [eL_monom]
    exact (te_zero' eLe).trans (by simp)
  · apply eLe.injective
    rw [eL_monom]
    exact (te_one' eLe).trans rfl
  · intro p q k
    rw [← eLe_coeff, ← eLe_coeff, ← eLe_coeff]
    unfold Rl; rw [te_add']; rfl
  · intro p q k
    rw [← eLe_coeff]
    unfold Rl; erw [te_mul']
    show (lz p * lz q).coeff k = _
    rw [AddMonoidAlgebra.coeff_mul_apply_left, intNatSum_eq]
    have hsub : (lz p).coeff.support ⊆
        Finset.image (fun i : Nat => p.lo + (i : ℤ)) (Finset.range p.coeffs.length) := by
      intro k hk
      have := lcoeff_supp p k (Finsupp.mem_support_iff.mp hk)
      rw [Finset.mem_image]
      exact ⟨(k - p.lo).toNat, Finset.mem_range.mpr this.2, by omega⟩
    rw [Finsupp.sum_of_support_subset _ hsub _ (by simp), Finset.sum_image (by
      intro a _ b _ hab; simpa using hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [lz_coeff, lz_coeff, neg_add_eq_sub]

end OMA.X260B

namespace OMA.X260B

open OMA.S_mo_231456

lemma one_coeff (k : ℤ) : (1 : LZ).coeff k = if k = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

lemma ct_nonneg (X Y : LZ) (hX : ∀ k : ℤ, k < 0 → X.coeff k = 0)
    (hY : ∀ k : ℤ, k < 0 → Y.coeff k = 0) : (X * Y).coeff 0 = X.coeff 0 * Y.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single 0]
  · simp
  · intro h _ h0
    rcases lt_or_gt_of_ne h0 with hl | hl
    · rw [hX h hl, zero_mul]
    · rw [hY _ (by omega), mul_zero]
  · intro h0; rw [Finsupp.notMem_support_iff.mp h0, zero_mul]

lemma ct_nonpos (X Y : LZ) (hX : ∀ k : ℤ, 0 < k → X.coeff k = 0)
    (hY : ∀ k : ℤ, 0 < k → Y.coeff k = 0) : (X * Y).coeff 0 = X.coeff 0 * Y.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single 0]
  · simp
  · intro h _ h0
    rcases lt_or_gt_of_ne h0 with hl | hl
    · rw [hY _ (by omega), mul_zero]
    · rw [hX h hl, zero_mul]
  · intro h0; rw [Finsupp.notMem_support_iff.mp h0, zero_mul]

lemma units_key (a b : ℤ) (U1 U1i U2 U2i : LZ) (h1 : U1 * U1i = 1) (h2 : U2 * U2i = 1)
    (n1 : ∀ k : ℤ, k < 0 → U1.coeff k = 0) (n1i : ∀ k : ℤ, k < 0 → U1i.coeff k = 0)
    (n2 : ∀ k : ℤ, 0 < k → U2.coeff k = 0) (n2i : ∀ k : ℤ, 0 < k → U2i.coeff k = 0)
    (H : AddMonoidAlgebra.single a 1 * U2 = U1 * AddMonoidAlgebra.single b 1) : a = b := by
  have c2 : U2.coeff 0 * U2i.coeff 0 = 1 := by
    rw [← ct_nonpos U2 U2i n2 n2i, h2, one_coeff]; simp
  have e1 := congrArg (fun X : LZ => X.coeff a) H
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    neg_add_cancel, one_mul, mul_one] at e1
  have hab1 : 0 ≤ a + -b := by
    by_contra hc
    rw [n1 _ (by omega)] at e1
    rw [e1, zero_mul] at c2
    exact zero_ne_one c2
  have H2 : AddMonoidAlgebra.single a 1 * U1i = U2i * AddMonoidAlgebra.single b 1 := by
    linear_combination (U1i * U2i) * H - (AddMonoidAlgebra.single a 1 * U1i) * h2
      + (U2i * AddMonoidAlgebra.single b 1) * h1
  have e2 := congrArg (fun X : LZ => X.coeff b) H2
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_mul_single_apply,
    add_neg_cancel, one_mul, mul_one] at e2
  have hab2 : 0 ≤ -a + b := by
    by_contra hc
    rw [n1i _ (by omega)] at e2
    rw [← e2, mul_zero] at c2
    exact zero_ne_one c2
  omega

lemma rl_unit (u : CUnit Rl.toCRing) : eLe u.val * eLe u.inv = 1 := by
  have := congrArg eLe u.val_mul_inv
  erw [rl_mul, rl_one] at this
  exact this

lemma laurent_iff (a b : Int) :
    (∃ (u₁ u₂ : CUnit Rl.toCRing),
          IsNonNegLaurent u₁.val ∧ IsNonNegLaurent u₁.inv ∧
          IsNonPosLaurent u₂.val ∧ IsNonPosLaurent u₂.inv ∧
          Rl.mul (zLaurentMonom 1 a) u₂.val = Rl.mul u₁.val (zLaurentMonom 1 b)) ↔ a = b := by
  constructor
  · rintro ⟨u1, u2, h1, h2, h3, h4, H⟩
    have H' := congrArg eLe H
    erw [rl_mul', rl_mul'] at H'
    rw [eL_monom, eL_monom] at H'
    refine units_key a b _ _ _ _ (rl_unit u1) (rl_unit u2) ?_ ?_ ?_ ?_ H'
    · intro k hk; exact (eLe_coeff _ k).trans (h1 k hk)
    · intro k hk; exact (eLe_coeff _ k).trans (h2 k hk)
    · intro k hk; exact (eLe_coeff _ k).trans (h3 k hk)
    · intro k hk; exact (eLe_coeff _ k).trans (h4 k hk)
  · rintro rfl
    have hone : ∀ k : ℤ, k ≠ 0 → ZLaurent.coeff Rl.toCRing.one k = 0 := by
      intro k hk
      refine (eLe_coeff Rl.toCRing.one k).symm.trans ?_
      erw [rl_one]; rw [one_coeff, if_neg hk]
    refine ⟨⟨Rl.toCRing.one, Rl.toCRing.one, Rl.toCRing.one_mul _⟩,
      ⟨Rl.toCRing.one, Rl.toCRing.one, Rl.toCRing.one_mul _⟩,
      fun k hk => hone k (by omega), fun k hk => hone k (by omega),
      fun k hk => hone k (by omega), fun k hk => hone k (by omega), ?_⟩
    exact Rl.mul_comm _ _

theorem part3 : Part3LogCanonicalAndDegreeFormula := by
  refine ⟨fun q KY KX E D r hr hram hK => part3a q KY KX E D r hr hram hK, Rl, Rl_std,
    laurent_iff, ?_⟩
  intro f r d mE mD h
  have e := (laurent_iff _ _).mp h
  refine ⟨e, fun hd => ?_, fun hf hr => ?_⟩
  · subst hd; linear_combination r * e
  · subst hf; subst hr; linear_combination e

noncomputable def phiL (r : Nat) : LZ →+* LZ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (r : ℤ))

lemma phiL_single (r : Nat) (n c : ℤ) :
    phiL r (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single ((r : ℤ) * n) c := by
  show AddMonoidAlgebra.mapDomain _ _ = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem part4 : Part4ExplicitGeometricWitnesses := by
  refine ⟨part4a, Rl, Rl_std, ?_⟩
  intro r hr C
  let H : CRingHom Rl.toCRing Rl.toCRing := homOf eLe (phiL r)
  let tU : CUnit Rl.toCRing := ⟨zLaurentMonom 1 1, zLaurentMonom 1 (-1), by
    apply eLe.injective
    erw [rl_mul, rl_one]
    rw [eL_monom, eL_monom, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    congr 1⟩
  let N : LineBundleData C := ⟨fun _ _ => tU⟩
  have hH : H.toFun (zLaurentMonom 1 1) = zLaurentMonom 1 (r : Int) := by
    apply eLe.injective
    erw [homOf_apply]
    rw [eL_monom, eL_monom, phiL_single, mul_one]
  let qD : CechCoverMap C C :=
    { onOpen := fun _ => H
      onOverlap := fun _ _ => H
      commL := fun _ _ _ => rfl
      commR := fun _ _ _ => rfl }
  refine ⟨qD, N, N, rfl, rfl, hH, ⟨fun _ => ⟨Rl.toCRing.one, Rl.toCRing.one,
    Rl.toCRing.one_mul _⟩, fun i j => ?_⟩⟩
  show Rl.toCRing.mul (H.toFun (zLaurentMonom 1 1)) Rl.toCRing.one =
    Rl.toCRing.mul Rl.toCRing.one ((lbPow N r).tau i j).val
  rw [lbPow_val, hH]
  apply eLe.injective
  erw [rl_mul, rl_mul, rl_one, rl_pow]
  show eLe (zLaurentMonom 1 (r : Int)) * 1 = 1 * eLe (zLaurentMonom 1 1) ^ r
  rw [eL_monom, eL_monom, AddMonoidAlgebra.single_pow]
  simp

theorem solve : Part1NormalBundleCocycleIso ∧
    Part2ConormalVanishingAndHigherPower ∧
    Part3LogCanonicalAndDegreeFormula ∧
    Part4ExplicitGeometricWitnesses := ⟨part1, part2, part3, part4⟩

end OMA.X260B

theorem OMA.solution : type_of% @OMA.S_mo_231456.main := OMA.X260B.solve
