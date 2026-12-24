import OMAStatements.S_mo_341439
import Mathlib

open OMA.S_mo_341439

namespace OMA.P_mo_341439

variable {R : CRing} {M N : AbGrp} {A B : RAlg R}

abbrev algRing (A : RAlg R) : CommRing A.carrier :=
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  letI : Add A.carrier := ⟨A.add⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.mul_comm A.one_mul A.left_distrib

@[simp] theorem addZero (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

@[simp] theorem mulZero (a : A.carrier) : A.mul a A.zero = A.zero := by
  letI := algRing A
  exact mul_zero a

@[simp] theorem zeroMul (a : A.carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, mulZero]

@[simp] theorem mulOne (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

@[simp] theorem homZero (π : RAlgHom A B) : π.fn A.zero = B.zero := by
  letI := algRing B
  have h := π.map_add A.zero A.zero
  rw [A.zero_add] at h
  exact (left_eq_add.mp h)

theorem scalarInj (h : ∀ r, A.smul r A.one = A.zero → r = R.zero)
    {r s : R.carrier} (e : A.smul r A.one = A.smul s A.one) : r = s := by
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : Add R.carrier := ⟨R.add⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI := AddGroup.ofLeftAxioms R.add_assoc R.zero_add R.add_left_neg
  apply add_left_cancel (a := -r)
  change R.add (R.neg r) r = R.add (R.neg r) s
  rw [R.add_left_neg]
  apply Eq.symm
  apply h
  rw [A.add_smul, ← e, ← A.add_smul, R.add_left_neg]
  have hz := A.add_smul R.zero R.zero A.one
  rw [R.zero_add] at hz
  letI := algRing A
  exact left_eq_add.mp hz

theorem matchEq {α : Type} (D : DecidableEq α) (x y : α) {β : Type} (a b : β) :
    (match D x y with | isTrue _ => a | isFalse _ => b) = @ite β (x = y) (D x y) a b := by
  cases D x y <;> simp_all

theorem eig {C : DiagCoaction M A} {k a} (h : IsEigen C k a) (x : M.carrier) :
    C.coeff a x = @ite _ (x = k) (M.decEq x k) a A.zero :=
  by
    have hx := h x
    cases hd : M.decEq x k <;> simp_all

theorem groupCalc (x y z : M.carrier) :
    (M.add x (M.neg y) = z) ↔ x = M.add y z := by
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  letI := AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg
  change x + -y = z ↔ x = y + z
  have h : x + -y = -y + x := M.add_comm x (M.neg y)
  rw [h, neg_add_eq_iff_eq_add]

theorem pickSum [DecidableEq M.carrier] (L : List M.carrier) (h : NoDup L) (k : M.carrier)
    (f : M.carrier → A.carrier) (v : A.carrier)
    (hf : ∀ x ∈ L, f x = if x = k then v else A.zero) :
    algListSum A (L.map f) = if k ∈ L then v else A.zero := by
  induction h with
  | nil => simp [algListSum]
  | @cons x xs hnx hxs ih =>
    rw [List.map_cons, algListSum, hf x (by simp),
      ih (fun y hy => hf y (by simp [hy]))]
    by_cases e : x = k
    · subst x
      simp [hnx]
    · simp [e, Ne.symm e, A.zero_add]

theorem sumSupport (C : DiagCoaction M A) {k a} (h : IsEigen C k a)
    (g : M.carrier → A.carrier → B.carrier) (hz : ∀ x, g x A.zero = B.zero) :
    algListSum B ((C.supp a).map fun x => g x (C.coeff a x)) = g k a := by
  letI := M.decEq
  rw [pickSum (C.supp a) (C.supp_nodup a) k _ (g k a)]
  · split
    · rfl
    · rename_i hn
      have ha : a = A.zero := by simpa [eig h k] using C.supp_spec a k hn
      rw [ha, hz]
  · intro x _
    by_cases e : x = k
    · subst x
      simp [eig h]
    · simp [eig h, e, hz]

theorem mapSum {D : DiagCoaction M A} (x : M.carrier) (L : List A.carrier)
    (hz : D.coeff A.zero x = A.zero) :
    D.coeff (algListSum A L) x = algListSum A (L.map fun a => D.coeff a x) := by
  induction L with
  | nil => exact hz
  | cons a L ih => simp [algListSum, D.coeff_add, ih]

theorem mulSum (L : List A.carrier) (b : A.carrier) :
    algListSum A (L.map fun a => A.mul b a) = A.mul b (algListSum A L) := by
  induction L with
  | nil => simp [algListSum]
  | cons a L ih => simp [algListSum, A.left_distrib, ih]

theorem eigenEquiv {C : DiagCoaction M A} {D : DiagCoaction N B} {χ : AbHom M N}
    {π : RAlgHom A B} (hπ : IsEquivariantHom C D χ π) {k a} (ha : IsEigen C k a) :
    IsEigen D (χ.fn k) (π.fn a) := by
  intro x
  rw [hπ]
  let g (j : M.carrier) (v : A.carrier) := @ite B.carrier (χ.fn j = x) (N.decEq (χ.fn j) x) (π.fn v) B.zero
  calc
    _ = algListSum B ((C.supp a).map fun j => g j (C.coeff a j)) := by
      congr 1
      apply List.map_congr_left
      intro j _
      cases hd : N.decEq (χ.fn j) x <;> simp_all [g]
    _ = g k a := sumSupport C ha g (fun j => by simp [g, apply_ite])
    _ = _ := by
      cases hd : N.decEq x (χ.fn k) <;> simp_all [g, eq_comm]

theorem coeffZero (C : DiagCoaction M A) (x : M.carrier) : C.coeff A.zero x = A.zero := by
  have h := C.coeff_add A.zero A.zero x
  rw [A.zero_add] at h
  letI := algRing A
  exact left_eq_add.mp h

theorem eigenMul {C : DiagCoaction M A} {k j a b} (ha : IsEigen C k a)
    (hb : IsEigen C j b) : IsEigen C (M.add k j) (A.mul a b) := by
  intro x
  rw [C.coeff_mul, sumSupport C ha (fun y v => A.mul v (C.coeff b (M.add x (M.neg y))))
    (fun y => zeroMul _), eig hb]
  cases hd : M.decEq x (M.add k j) with
  | isTrue e => simp [hd, (groupCalc x k j).2 e]
  | isFalse e =>
    have hn : M.add x (M.neg k) ≠ j := fun h => e ((groupCalc x k j).1 h)
    simp [hd, hn]

instance : DecidableEq f3Ring.carrier := inferInstanceAs (DecidableEq (Fin 3))
instance : Fintype f3Ring.carrier := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq z2AbGrp.carrier := inferInstanceAs (DecidableEq (Fin 2))
instance : Fintype z2AbGrp.carrier := inferInstanceAs (Fintype (Fin 2))

abbrev finiteAlg : RAlg f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (0, 0)
  one := (1, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  mul a b := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
  smul (r : Fin 3) a := (r * a.1, r * a.2)
  add_assoc := by decide +kernel
  add_comm := by decide +kernel
  zero_add := by decide +kernel
  add_left_neg := by decide +kernel
  mul_assoc := by decide +kernel
  mul_comm := by decide +kernel
  one_mul := by decide +kernel
  left_distrib := by decide +kernel
  one_smul := by decide +kernel
  mul_smul := by decide +kernel
  smul_add := by decide +kernel
  add_smul := by decide +kernel
  smul_mul_left := by decide +kernel

abbrev finiteCoaction : DiagCoaction z2AbGrp finiteAlg where
  coeff a (k : Fin 2) := if k = (0 : Fin 2) then (a.1, 0) else (0, a.2)
  supp _ := [(0 : Fin 2), (1 : Fin 2)]
  supp_nodup _ := .cons (by change (0 : Fin 2) ∉ [1]; decide) (.cons (by intro h; cases h) .nil)
  supp_spec := by decide +kernel
  counit := by decide +kernel
  coassoc := by decide +kernel
  coeff_add := by decide +kernel
  coeff_smul := by decide +kernel
  coeff_one := by decide +kernel
  coeff_mul := by decide +kernel

theorem finiteEigen (k : Fin 2) (a : Fin 3 × Fin 3) :
    IsEigen finiteCoaction k a ↔ (if k = 0 then a.2 = 0 else a.1 = 0) := by
  have h : IsEigen finiteCoaction k a ↔
      ∀ j : Fin 2, finiteCoaction.coeff a j =
        @ite _ (j = k) (z2AbGrp.decEq j k) a (0, 0) := by
    constructor
    · intro ha j
      exact eig ha j
    · intro ha j
      have hj := ha j
      cases hd : z2AbGrp.decEq j k <;> simpa only [hd, ite] using hj
  rw [h]
  exact (by decide +kernel : ∀ (k : Fin 2) (a : Fin 3 × Fin 3),
    (∀ j : Fin 2, finiteCoaction.coeff a j =
      @ite _ (j = k) (z2AbGrp.decEq j k) a (0, 0)) ↔
      (if k = 0 then a.2 = 0 else a.1 = 0)) k a

theorem gaConstant (f : PolyF3) (hf : IsGaGroupLike f) (k : Nat) (hk : 0 < k) :
    f.coeff k = f3Ring.zero := by
  classical
  by_contra hn
  have hkb : k ≤ f.bound := le_of_not_gt (fun h => hn (f.vanish k h))
  let P := fun n => f.coeff n ≠ f3Ring.zero
  let m := Nat.findGreatest P f.bound
  have hkm : k ≤ m := Nat.le_findGreatest (P := P) hkb hn
  have hm : P m := Nat.findGreatest_spec (P := P) hkb hn
  have hv : f.coeff (m + m) = f3Ring.zero := by
    by_cases hb : m + m ≤ f.bound
    · by_contra h
      have := Nat.le_findGreatest (P := P) hb h
      change m + m ≤ m at this
      omega
    · exact f.vanish _ (by omega)
  have he := hf m m
  rw [hv] at he
  change (_ * 0) % 3 = _ at he
  simp only [Nat.mul_zero, Nat.zero_mod] at he
  exact hm ((by decide : ∀ i : Fin 3, 0 = (i.val * i.val) % 3 → i = 0) _ he)

end OMA.P_mo_341439

open OMA.P_mo_341439

theorem OMA.solution : type_of% @OMA.S_mo_341439.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M A C
    refine ⟨?_, ?_, ?_, fun _ _ _ _ => eigenMul⟩
    · intro a x y
      have h := C.coassoc a y x
      cases hd : M.decEq y x <;> simpa only [hd] using h
    · intro L f hn hf
      letI := M.decEq
      have he (x : M.carrier) :
          C.coeff (algListSum A (L.map f)) x = (if x ∈ L then f x else A.zero) := by
        rw [mapSum x _ (coeffZero C x), List.map_map]
        refine pickSum L hn x _ _ ?_
        intro y hy
        by_cases e : y = x
        · subst y
          simp [Function.comp_def, eig (hf x hy)]
        · simp [Function.comp_def, eig (hf y hy), e, Ne.symm e]
      exact ⟨fun x hx => by simp [he, hx], fun x hx => by simp [he, hx]⟩
    · intro x
      have h := C.coeff_one x
      cases hd : M.decEq x M.zero <;> simpa only [hd] using h
  · intro R M A B C D χ π hπ hA hB k
    change intAbGrp.carrier at k
    have hm := fun {j a} => eigenEquiv hπ (k := j) (a := a)
    obtain ⟨L, hL, hsum⟩ := hA.2.2 k
    have reconstruct {E : RAlg R} (F : RAlgHom A E) (b : E.carrier) :
        algListSum E (L.map fun p => E.mul (F.fn p.1) (E.mul (F.fn p.2) b)) = b := by
      have maplist (xs : List (A.carrier × A.carrier)) :
          algListSum E (xs.map fun p => F.fn (A.mul p.1 p.2)) =
            F.fn (algListSum A (xs.map fun p => A.mul p.1 p.2)) := by
        induction xs with
        | nil => simp [algListSum]
        | cons p xs ih => simp [algListSum, F.map_add, ih]
      calc
        _ = algListSum E ((L.map fun p => F.fn (A.mul p.1 p.2)).map fun z => E.mul b z) := by
          rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro p _
          simp [F.map_mul, ← E.mul_assoc, E.mul_comm b]
        _ = b := by rw [mulSum, maplist, hsum, F.map_one, mulOne]
    let I : RAlgHom A A := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have eigSum : ∀ (xs : List A.carrier), (∀ a ∈ xs, IsEigen C k a) →
        IsEigen C k (algListSum A xs) := by
      intro xs hx x
      induction xs with
      | nil => rw [algListSum, coeffZero]; cases intAbGrp.decEq x k <;> rfl
      | cons a xs ih =>
        rw [algListSum, C.coeff_add, hx a (by simp) x, ih (fun z hz => hx z (by simp [hz]))]
        cases intAbGrp.decEq x k <;> simp [*, A.zero_add]
    refine ⟨fun a ha => hm ha, ?_, ?_⟩
    · intro a a' ha ha' e
      rw [← reconstruct I a, ← reconstruct I a']
      congr 1
      apply List.map_congr_left
      intro p hp
      have hdeg : intAbGrp.add (intAbGrp.neg k) k = intAbGrp.zero := intAbGrp.add_left_neg k
      obtain ⟨r, hr⟩ := hA.2.1 _ (hdeg ▸ eigenMul (hL p hp).2 ha)
      obtain ⟨s, hs⟩ := hA.2.1 _ (hdeg ▸ eigenMul (hL p hp).2 ha')
      have h := congrArg (B.mul (π.fn p.2)) e
      rw [← π.map_mul, ← π.map_mul, hr, hs, π.map_smul, π.map_smul, π.map_one] at h
      change A.mul p.1 (A.mul p.2 a) = A.mul p.1 (A.mul p.2 a')
      rw [hr, hs, scalarInj hB.1 h]
    · intro b hb
      have hdeg : M.add (χ.fn (intAbGrp.neg k)) (χ.fn k) = M.zero := by
        rw [← χ.map_add, intAbGrp.add_left_neg, χ.map_zero]
      have ex p (hp : p ∈ L) := hB.2.1 _ (hdeg ▸ eigenMul (hm (hL p hp).2) hb)
      classical
      let r p := if hp : p ∈ L then Classical.choose (ex p hp) else R.zero
      have hr p (hp : p ∈ L) : B.mul (π.fn p.2) b = B.smul (r p) B.one := by
        simpa [r, dif_pos hp] using Classical.choose_spec (ex p hp)
      have maplist (xs : List A.carrier) : π.fn (algListSum A xs) = algListSum B (xs.map π.fn) := by
        induction xs with
        | nil => simp [algListSum]
        | cons a xs ih => simp [algListSum, π.map_add, ih]
      refine ⟨algListSum A (L.map fun p => A.smul (r p) p.1), eigSum _ ?_, ?_⟩
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        intro x
        rw [C.coeff_smul, (hL p hp).1 x]
        have hz : A.smul (r p) A.zero = A.zero := by
          have h := A.smul_add (r p) A.zero A.zero
          rw [A.zero_add] at h
          letI := algRing A
          exact left_eq_add.mp h
        cases intAbGrp.decEq x k <;> simp [hz]
      · rw [maplist, List.map_map, ← reconstruct π b]
        congr 1
        apply List.map_congr_left
        intro p hp
        simp [Function.comp_def, π.map_smul, hr p hp, B.mul_comm (π.fn p.1), B.smul_mul_left, B.one_mul]
  · intro R M A B C lam α k s hs
    exact sumSupport C hs (fun x v => B.mul (lam.val x) (α.fn v)) (fun x => by simp)
  · refine ⟨finiteAlg, finiteCoaction, ⟨?_, ?_, ?_⟩, (0, 1), ?_, by decide, by decide⟩
    · change ∀ r : Fin 3, finiteAlg.smul r finiteAlg.one = finiteAlg.zero → r = (0 : Fin 3)
      decide +kernel
    · intro a ha
      refine ⟨a.1, ?_⟩
      have h : a.2 = 0 := by simpa [z2AbGrp] using (finiteEigen 0 a).1 ha
      apply Prod.ext
      · change a.1 = a.1 * (1 : Fin 3)
        exact (by decide : ∀ x : Fin 3, x = x * 1) a.1
      · change a.2 = a.1 * (0 : Fin 3)
        rw [h]
        exact (by decide : ∀ x : Fin 3, (0 : Fin 3) = x * 0) a.1
    · intro k
      change Fin 2 at k
      let a : Fin 3 × Fin 3 := if k = (0 : Fin 2) then (1, 0) else (0, 1)
      refine ⟨[(a, a)], ?_, ?_⟩
      · intro p hp
        have e : p = (a, a) := by simpa using hp
        subst p
        change IsEigen finiteCoaction k a ∧ IsEigen finiteCoaction k a
        rw [finiteEigen]
        by_cases e : k = (0 : Fin 2) <;> simp [a, e]
      · change finiteAlg.add (finiteAlg.mul a a) finiteAlg.zero = finiteAlg.one
        dsimp [a]
        split <;> decide
    · rw [finiteEigen]
      decide
  · exact gaConstant
  · intro terms h he
    have hz (xs : List (Fin 3 × PolyF3)) (hx : ∀ p ∈ xs, IsGaGroupLike p.2) :
        polyLinCombCoeff xs 1 = f3Ring.zero := by
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        obtain ⟨c, g⟩ := p
        change f3Ring.add (f3Ring.mul c (g.coeff 1)) (polyLinCombCoeff ps 1) = f3Ring.zero
        rw [gaConstant g (hx (c, g) (by simp)) 1 (by decide), ih (fun p hp => hx p (by simp [hp]))]
        exact (by decide : ∀ c : f3Ring.carrier, f3Ring.add (f3Ring.mul c f3Ring.zero) f3Ring.zero =
          f3Ring.zero) c
    have hc := he 1
    rw [hz terms h] at hc
    exact (by decide : (0 : Fin 3) ≠ polyX.coeff 1) hc
