import OMAStatements.S_mo_281762
import Mathlib

-- Problem: mo-281762
-- Upstream: https://mathoverflow.net/questions/281762
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_281762
namespace OMA.Aux_mo_281762

def ints (R : Type) [CommRing R] : EvenCohomRing where
  H _ := R
  zero _ := 0
  add _ := (· + ·)
  neg _ := Neg.neg
  one := 1
  cup := (· * ·)
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  add_left_neg _ := neg_add_cancel
  cup_one := mul_one
  cup_add_right := mul_add

def hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    GradedRingHom (ints R) (ints S) where
  map _ := f
  map_zero _ := map_zero f
  map_add _ := map_add f
  map_one := map_one f
  map_cup := map_mul f

def unitG : GysinMap (ints ℤ) (ints ℤ) where
  pull := hom (RingHom.id ℤ)
  push x := x
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula _ _ := rfl

def first : GysinMap (ints ℤ) (ints (ℤ × ℤ)) where
  pull := hom (RingHom.fst ℤ ℤ)
  push x := (x, 0)
  push_zero := rfl
  push_add _ _ := Prod.ext rfl (zero_add (0 : ℤ)).symm
  proj_formula b _ := Prod.ext rfl (mul_zero (b : ℤ × ℤ).2).symm

def second : GysinMap (ints ℤ) (ints (ℤ × ℤ)) where
  pull := hom (RingHom.snd ℤ ℤ)
  push x := (0, x)
  push_zero := rfl
  push_add _ _ := Prod.ext (zero_add (0 : ℤ)).symm rfl
  proj_formula b _ := Prod.ext (mul_zero (b : ℤ × ℤ).1).symm rfl

def model : BlowUpCohomologyData where
  HX := ints ℤ
  HY := ints ℤ
  HZ := ints ℤ
  HW := ints (ℤ × ℤ)
  HE := ints ℤ
  HY1 := ints ℤ
  pi_pull := hom ((RingHom.id ℤ).prod (RingHom.id ℤ))
  iY_pull := unitG.pull
  pE_pull := unitG.pull
  pi1_pull := unitG.pull
  pi1_pull_inv := unitG.pull
  pi1_left_inv _ _ := rfl
  pi1_right_inv _ _ := rfl
  j1 := first
  j2 := unitG
  jE := second
  sq_strict _ _ := rfl
  sq_exc _ _ := rfl
  mult := 1
  strict_transform_class := by
    change ((1,1) : ℤ × ℤ) = (1,0) + (0 + (0,1))
    simp
  blowup_h4_inj := by
    intro a c b d h
    change ℤ at a c b d
    change ((a : ℤ) + 0, (a : ℤ) + b) = ((c : ℤ) + 0, (c : ℤ) + d) at h
    simp only [Prod.mk.injEq, add_zero] at h
    exact ⟨h.1, (show b = d by omega)⟩

lemma pushPull {A B} (g : GysinMap A B) (x : B.H 1) :
    g.push (g.pull.map 1 x) = B.cup x (g.push A.one) := by
  simpa only [A.cup_one] using g.proj_formula x A.one

lemma excess (D : BlowUpCohomologyData) (x : D.HX.H 1) (n : ℕ) :
    D.HW.cup (D.pi_pull.map 1 x) (nsmulCohom D.HW 1 n (D.jE.push D.HE.one)) =
    D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 n (D.iY_pull.map 1 x))) := by
  induction n with
  | zero =>
    rw [nsmulCohom, nsmulCohom, D.pE_pull.map_zero, D.jE.push_zero]
    let z := D.HW.cup (D.pi_pull.map 1 x) (D.HW.zero 1)
    have h : D.HW.add (1 + 1) z z = z := by
      unfold z
      rw [← D.HW.cup_add_right, D.HW.zero_add]
    have e := congrArg (D.HW.add (1 + 1) (D.HW.neg (1 + 1) z)) h
    rw [← D.HW.add_assoc, D.HW.add_left_neg, D.HW.zero_add] at e
    exact e
  | succ n ih =>
    rw [nsmulCohom, nsmulCohom, D.HW.cup_add_right, ih, D.pE_pull.map_add,
      D.jE.push_add, ← D.sq_exc, pushPull]

variable {k : BaseField}

lemma mz (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have e := congrArg (k.add (k.neg (k.mul a k.zero))) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at e
  exact e

lemma zm (a : k.carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, mz]

def pt {n} (v : NonzeroVec k n) : ProjSpace k n := Quotient.mk (projSetoid k n) v

lemma propEq (v u : NonzeroVec k 1)
    (h : k.mul (v.val 0) (u.val 1) = k.mul (v.val 1) (u.val 0)) :
    pt v = pt u := by
  obtain ⟨i, hi⟩ := v.property
  have cross (j : Fin 2) : k.mul (v.val i) (u.val j) = k.mul (v.val j) (u.val i) := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact h
    · exact h.symm
    · rfl
  let c := k.mul (k.inv (v.val i)) (u.val i)
  have he (j : Fin 2) : u.val j = k.mul c (v.val j) := by
    unfold c
    rw [k.mul_assoc, k.mul_comm (u.val i), ← cross, ← k.mul_assoc,
      k.mul_comm (k.inv _), k.mul_inv_cancel _ hi, k.one_mul]
  apply Quotient.sound
  refine ⟨c, ?_, he⟩
  intro hc
  obtain ⟨j,hj⟩ := u.property
  exact hj (by rw [he j, hc, zm])

def dir (x : NonzeroVec k 3) (h : ¬ lineP3 k (pt x)) : NonzeroVec k 1 :=
  ⟨![x.val 2, x.val 3], by
    by_cases e : x.val 2 = k.zero
    · exact ⟨1, fun f => h ⟨e,f⟩⟩
    · exact ⟨0,e⟩⟩

def axis (k : BaseField) : NonzeroVec k 1 :=
  ⟨![k.one,k.zero], 0, Ne.symm k.zero_ne_one⟩

lemma off (x : NonzeroVec k 3) (h : ¬ lineP3 k (pt x)) (u : ProjSpace k 1)
    (e : blowUpEq k (pt x) u) : pt (dir x h) = u := by
  obtain ⟨v,rfl⟩ := Quotient.exists_rep u
  exact propEq (dir x h) v e

lemma onAxis (p : BlowUpP3Line k) (h : strictTransformH k p) :
    pt (axis k) = p.val.2 := by
  obtain ⟨⟨x,u⟩,e⟩ := p
  obtain ⟨v,rfl⟩ := Quotient.exists_rep u
  have hv : v.val 1 = k.zero := h.2
  apply propEq (axis k) v
  change k.mul k.one (v.val 1) = k.mul k.zero (v.val 0)
  rw [hv, mz, zm]

end OMA.Aux_mo_281762
open OMA.Aux_mo_281762

theorem OMA.solution : type_of% @OMA.S_mo_281762.main := by
  refine ⟨?_, ?_, model, (1 : ℤ), rfl, ?_⟩
  · intro D x
    have e := D.pi_pull.map_cup x (D.j2.push D.HZ.one)
    rw [← pushPull, D.strict_transform_class, D.HW.cup_add_right, ← pushPull,
      D.sq_strict, excess] at e
    refine ⟨e, ?_⟩
    rw [D.pi1_left_inv]
    intro hn he
    rw [he] at e
    apply hn
    apply (D.blowup_h4_inj (D.j2.push (D.j2.pull.map 1 x))
      (D.j2.push (D.j2.pull.map 1 x)) _ (D.HY.zero 1) ?_).2
    rw [D.pE_pull.map_zero, D.jE.push_zero, D.HW.add_comm 2 _ (D.HW.zero _),
      D.HW.zero_add]
    exact e.symm
  · intro k
    let o : NonzeroVec k 3 := ⟨![k.one,k.zero,k.zero,k.zero], 0, Ne.symm k.zero_ne_one⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x,u⟩,hu⟩ ⟨⟨y,v⟩,hv⟩ h _ e
      change x = y at e
      subst y
      obtain ⟨w,rfl⟩ := Quotient.exists_rep x
      exact Subtype.ext (Prod.ext rfl ((off w h u hu).symm.trans (off w h v hv)))
    · intro x
      obtain ⟨w,rfl⟩ := Quotient.exists_rep x
      intro h
      exact ⟨⟨(pt w, pt (dir w h)), k.mul_comm (w.val 2) (w.val 3)⟩, h, rfl⟩
    · intro p q hp hq e
      exact Subtype.ext (Prod.ext e ((onAxis p hp).symm.trans (onAxis q hq)))
    · intro x
      obtain ⟨w,rfl⟩ := Quotient.exists_rep x
      intro h
      change w.val 3 = k.zero at h
      refine ⟨⟨(pt w, pt (axis k)), ?_⟩, ⟨h,rfl⟩, rfl⟩
      change k.mul (w.val 2) k.zero = k.mul (w.val 3) k.one
      rw [h, mz, zm]
    · exact ⟨⟨(pt o, pt (axis k)), (zm k.zero).trans (zm k.one).symm⟩,
        ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩
    · let u : NonzeroVec k 1 := ⟨![k.zero,k.one], 1, Ne.symm k.zero_ne_one⟩
      exact ⟨⟨(pt o, pt u), (zm k.one).trans (zm k.zero).symm⟩,
        ⟨rfl,rfl⟩, fun h => k.zero_ne_one (Eq.symm h.2)⟩
    · rintro ⟨⟨x,u⟩,e⟩
      obtain ⟨w,rfl⟩ := Quotient.exists_rep x
      obtain ⟨v,rfl⟩ := Quotient.exists_rep u
      change k.mul (w.val 2) (v.val 1) = k.mul (w.val 3) (v.val 0) at e
      constructor
      · intro h
        change w.val 3 = k.zero at h
        by_cases f : w.val 2 = k.zero
        · exact Or.inr ⟨f,h⟩
        rw [h, zm] at e
        have g := congrArg (k.mul (k.inv (w.val 2))) e
        rw [← k.mul_assoc, k.mul_comm (k.inv _), k.mul_inv_cancel _ f, k.one_mul, mz] at g
        exact Or.inl ⟨h,g⟩
      · exact fun h => h.elim (fun a => a.1) (fun a => a.2)
  · change ((1,0) : ℤ × ℤ) ≠ (1,1)
    decide
