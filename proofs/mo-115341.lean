import OMAStatements.S_mo_115341
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245w3B
open OMA.S_mo_115341

def EG (E : QuadExt) : AddCommGroup E.carrier where
  add := E.add
  add_assoc := E.add_assoc
  zero := E.zero
  zero_add := E.zero_add
  add_zero := fun x => by
    show E.add x E.zero = x
    rw [E.add_comm]; exact E.zero_add x
  neg := E.neg
  neg_add_cancel := fun x => by
    show E.add (E.neg x) x = E.zero
    rw [E.add_comm]; exact E.add_neg x
  add_comm := E.add_comm
  nsmul := @nsmulRec _ ⟨E.zero⟩ ⟨E.add⟩
  zsmul := @zsmulRec _ ⟨E.zero⟩ ⟨E.add⟩ ⟨E.neg⟩ (@nsmulRec _ ⟨E.zero⟩ ⟨E.add⟩)

theorem E_zero_mul (E : QuadExt) (x : E.carrier) : E.mul E.zero x = E.zero := by
  letI := EG E
  have h : E.mul E.zero x = E.add (E.mul E.zero x) (E.mul E.zero x) := by
    rw [E.mul_comm, ← E.left_distrib, E.zero_add]
  have h2 : (E.mul E.zero x : E.carrier) = E.mul E.zero x + E.mul E.zero x := h
  have h3 : (E.mul E.zero x : E.carrier) = 0 := by
    have := congrArg (fun y => y - E.mul E.zero x) h2
    simpa using this.symm
  exact h3

def ER (E : QuadExt) : CommRing E.carrier :=
  { EG E with
    mul := E.mul
    one := E.one
    mul_assoc := E.mul_assoc
    one_mul := E.one_mul
    mul_one := fun x => by
      show E.mul x E.one = x
      rw [E.mul_comm]; exact E.one_mul x
    mul_comm := E.mul_comm
    left_distrib := E.left_distrib
    right_distrib := fun x y z => by
      show E.mul (E.add x y) z = E.add (E.mul x z) (E.mul y z)
      rw [E.mul_comm, E.left_distrib, E.mul_comm z x, E.mul_comm z y]
    zero_mul := E_zero_mul E
    mul_zero := fun x => by
      show E.mul x E.zero = E.zero
      rw [E.mul_comm]; exact E_zero_mul E x
    npow := @npowRec _ ⟨E.one⟩ ⟨E.mul⟩ }

def CG (C : MultAbGrp) : CommGroup C.carrier where
  mul := C.mul
  one := C.one
  inv := C.inv
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one := fun x => by
    show C.mul x C.one = x
    rw [C.mul_comm]; exact C.one_mul x
  inv_mul_cancel := fun x => by
    show C.mul (C.inv x) x = C.one
    rw [C.mul_comm]; exact C.mul_inv x
  mul_comm := C.mul_comm
  npow := @npowRec _ ⟨C.one⟩ ⟨C.mul⟩
  zpow := @zpowRec _ ⟨C.one⟩ ⟨C.mul⟩ ⟨C.inv⟩ (@npowRec _ ⟨C.one⟩ ⟨C.mul⟩)


section Coc
variable {W : WeilQuadGroup} {C : MultAbGrp}

theorem sgn_inv_wSigma : W.sgn (W.inv W.wSigma) = true := by
  have h := W.sgn_mul W.wSigma (W.inv W.wSigma)
  rw [W.mul_inv, W.sgn_one, W.sgn_wSigma] at h
  cases hh : W.sgn (W.inv W.wSigma) <;> simp_all

theorem coc_eq (a : Cocycle1 W C) (w1 w2 : W.carrier) :
    letI := CG C
    a.toFun (W.mul w1 w2) = a.toFun w1 * (if W.sgn w1 then (a.toFun w2)⁻¹ else a.toFun w2) :=
  a.cocycle w1 w2

theorem a_one (a : Cocycle1 W C) : a.toFun W.one = C.one := by
  letI := CG C
  have h := coc_eq a W.one W.one
  rw [W.sgn_one, W.one_mul] at h
  simp only [Bool.false_eq_true, if_false] at h
  show a.toFun W.one = 1
  exact left_eq_mul.mp h

theorem a_even (a : Cocycle1 W C) (w g : W.carrier) (hw : W.sgn w = false) :
    a.toFun (W.mul w g) = C.mul (a.toFun w) (a.toFun g) := by
  have h := coc_eq a w g
  rw [hw] at h
  simp only [Bool.false_eq_true, if_false] at h
  exact h

theorem a_winv (a : Cocycle1 W C) :
    a.toFun (W.inv W.wSigma) = a.toFun W.wSigma := by
  letI := CG C
  have h := coc_eq a W.wSigma (W.inv W.wSigma)
  rw [W.mul_inv, W.sgn_wSigma, a_one] at h
  simp only [if_true] at h
  have h' : (1 : C.carrier) = a.toFun W.wSigma * (a.toFun (W.inv W.wSigma))⁻¹ := h
  have := mul_inv_eq_one.mp h'.symm
  exact this.symm

theorem a_conj (a : Cocycle1 W C) (g : W.carrier) (hg : W.sgn g = false) :
    letI := CG C
    a.toFun (W.mul (W.mul W.wSigma g) (W.inv W.wSigma)) = (a.toFun g)⁻¹ := by
  letI := CG C
  have h1 := coc_eq a (W.mul W.wSigma g) (W.inv W.wSigma)
  have hs : W.sgn (W.mul W.wSigma g) = true := by rw [W.sgn_mul, W.sgn_wSigma, hg]; rfl
  rw [hs, a_winv] at h1
  have h2 := coc_eq a W.wSigma g
  rw [W.sgn_wSigma] at h2
  simp only [if_true] at h1 h2
  rw [h1, h2, mul_right_comm, mul_inv_cancel, one_mul]

theorem a_sq (a : Cocycle1 W C) : a.toFun (W.mul W.wSigma W.wSigma) = C.one := by
  letI := CG C
  have h := coc_eq a W.wSigma W.wSigma
  rw [W.sgn_wSigma] at h
  simp only [if_true] at h
  rw [h]
  exact mul_inv_cancel _

end Coc

section Fld
variable (E : QuadExt)

theorem sigma_zero : E.sigma E.zero = E.zero := by
  letI := ER E
  have h := E.sigma_add E.zero E.zero
  rw [E.zero_add] at h
  have h' : E.sigma 0 = E.sigma 0 + E.sigma 0 := h
  exact (left_eq_add.mp h')

theorem mul_ne_zero' {x y : E.carrier} (hx : x ≠ E.zero) (hy : y ≠ E.zero) :
    E.mul x y ≠ E.zero := by
  letI := ER E
  intro h
  apply hy
  have h1 : x * E.inv x = 1 := E.mul_inv x hx
  have h2 : x * y = 0 := h
  show y = 0
  calc y = (x * E.inv x) * y := by rw [h1, one_mul]
    _ = E.inv x * (x * y) := by ring
    _ = 0 := by rw [h2, mul_zero]

theorem sigma_ne_zero {x : E.carrier} (hx : x ≠ E.zero) : E.sigma x ≠ E.zero := by
  intro h
  apply hx
  rw [← E.sigma_invol x, h, sigma_zero]

theorem lift_ne_zero (t : E.carrier) : liftUnit E t ≠ E.zero := by
  letI := ER E
  unfold liftUnit
  split_ifs with h
  · exact E.delta_ne_zero
  · intro h2
    apply h
    have h3 : 1 + t = 0 := h2
    show t = -1
    linear_combination h3

theorem lift_fix (t : E.carrier) (ht : InAnisoTorus E t) :
    E.mul t (E.sigma (liftUnit E t)) = liftUnit E t := by
  letI := ER E
  have hn : t * E.sigma t = 1 := ht
  have hsa : ∀ x y, E.sigma (x + y) = E.sigma x + E.sigma y := E.sigma_add
  have hsn : ∀ x, E.sigma (-x) = - E.sigma x := E.sigma_neg
  have hs1 : E.sigma 1 = 1 := E.sigma_one
  have hd : E.sigma E.delta = - E.delta := E.sigma_delta
  unfold liftUnit
  split_ifs with h
  · have h' : t = -1 := h
    show t * E.sigma E.delta = E.delta
    rw [hd, h']; ring
  · show t * E.sigma (1 + t) = 1 + t
    rw [hsa, hs1]
    linear_combination hn

theorem base_fix (t u l : E.carrier) (ht : InAnisoTorus E t)
    (hu : E.mul t (E.sigma u) = u) (hl : E.mul t (E.sigma l) = l) :
    E.sigma (E.mul u (E.sigma l)) = E.mul u (E.sigma l) := by
  letI := ER E
  have hn : t * E.sigma t = 1 := ht
  have hu' : t * E.sigma u = u := hu
  have hl' : t * E.sigma l = l := hl
  have hsm : ∀ x y, E.sigma (x * y) = E.sigma x * E.sigma y := E.sigma_mul
  have hu2 : E.sigma t * u = E.sigma u := by
    have := congrArg E.sigma hu'
    rw [hsm, E.sigma_invol] at this
    exact this
  show E.sigma (u * E.sigma l) = u * E.sigma l
  rw [hsm, E.sigma_invol]
  calc E.sigma u * l = (E.sigma t * u) * (t * E.sigma l) := by rw [hu2, hl']
    _ = u * E.sigma l := by linear_combination (u * E.sigma l) * hn

end Fld


section Main
variable {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp}

theorem aN (A : Reciprocity E W) (a : Cocycle1 W C) (y : E.carrier) (hy : y ≠ E.zero) :
    a.toFun (A.art (normEF E y)) = C.one := by
  unfold normEF
  rw [A.prod y (E.sigma y) hy (sigma_ne_zero E hy), a_even a _ _ (A.even y hy), A.conj y hy,
    a_conj a _ (A.even y hy)]
  exact C.mul_inv _

theorem a_base (A : Reciprocity E W) (a : Cocycle1 W C) (x : E.carrier) (hx : x ≠ E.zero)
    (hf : InBaseField E x) : a.toFun (A.art x) = C.one := by
  obtain ⟨y, hy, hxy | hxy⟩ := A.cosets x hx hf
  · rw [hxy]; exact aN A a y hy
  · have hN : normEF E y ≠ E.zero := mul_ne_zero' E hy (sigma_ne_zero E hy)
    rw [hxy, A.prod _ _ A.hc hN, a_even a _ _ (A.even _ A.hc), A.square, a_sq, aN A a y hy]
    exact C.one_mul _

theorem value_eq (A : Reciprocity E W) (a : Cocycle1 W C) (t : E.carrier)
    (ht : InAnisoTorus E t) (u : E.carrier) (hu : u ≠ E.zero)
    (htu : E.mul t (E.sigma u) = u) : value A a t = a.toFun (A.art u) := by
  letI := CG C
  have hl := lift_ne_zero E t
  have hsl := sigma_ne_zero E hl
  have hx := mul_ne_zero' E hu hsl
  have hf : InBaseField E (E.mul u (E.sigma (liftUnit E t))) :=
    base_fix E t u _ ht htu (lift_fix E t ht)
  have h1 := a_base A a _ hx hf
  rw [A.prod _ _ hu hsl, a_even a _ _ (A.even u hu), A.conj _ hl, a_conj a _ (A.even _ hl)] at h1
  have h2 : a.toFun (A.art u) * (a.toFun (A.art (liftUnit E t)))⁻¹ = 1 := h1
  exact (mul_inv_eq_one.mp h2).symm

theorem torus_mul (s t : E.carrier) (hs : InAnisoTorus E s) (ht : InAnisoTorus E t) :
    InAnisoTorus E (E.mul s t) := by
  letI := ER E
  have hs' : s * E.sigma s = 1 := hs
  have ht' : t * E.sigma t = 1 := ht
  have hsm : ∀ x y, E.sigma (x * y) = E.sigma x * E.sigma y := E.sigma_mul
  show (s * t) * E.sigma (s * t) = 1
  rw [hsm]
  linear_combination (t * E.sigma t) * hs' + ht'

theorem solve : type_of% @OMA.S_mo_115341.main := by
  intro E W C A a
  refine ⟨fun t ht u hu htu => value_eq A a t ht u hu htu, ?_, ?_⟩
  · intro s t hs ht
    have hls := lift_ne_zero E s
    have hlt := lift_ne_zero E t
    rw [value_eq A a _ (torus_mul s t hs ht) _ (mul_ne_zero' E hls hlt)]
    · rw [A.prod _ _ hls hlt, a_even a _ _ (A.even _ hls)]
      rfl
    · letI := ER E
      have h1 : s * E.sigma (liftUnit E s) = liftUnit E s := lift_fix E s hs
      have h2 : t * E.sigma (liftUnit E t) = liftUnit E t := lift_fix E t ht
      have hsm : ∀ x y, E.sigma (x * y) = E.sigma x * E.sigma y := E.sigma_mul
      show (s * t) * E.sigma (liftUnit E s * liftUnit E t) = liftUnit E s * liftUnit E t
      rw [hsm]
      linear_combination (t * E.sigma (liftUnit E t)) * h1 + liftUnit E s * h2
  · intro b hab t _
    letI := CG C
    obtain ⟨z, hz⟩ := hab
    have hl := lift_ne_zero E t
    unfold value
    rw [hz, galActTorus, A.even _ hl]
    simp only [Bool.false_eq_true, if_false]
    show b.toFun (A.art (liftUnit E t)) * (z * z⁻¹) = b.toFun (A.art (liftUnit E t))
    rw [mul_inv_cancel, mul_one]

end Main

end OMA.X245w3B

theorem OMA.solution : type_of% @OMA.S_mo_115341.main := OMA.X245w3B.solve
