import OMAStatements.S_mo_464585
import Mathlib

open OMA.S_mo_464585

namespace OMA.P_mo_464585

section Inst
variable {R : CommRingData}

def algACG (A : CommAlgData R) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := fun n a => @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ n a
  zsmul := fun n a => @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩) n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem alg_zero_mul (A : CommAlgData R) (a : A.Carrier) : A.mul A.zero a = A.zero := by
  let _ := algACG A
  have h : A.mul A.zero a + A.mul A.zero a = A.mul A.zero a + 0 := by
    show A.add (A.mul A.zero a) (A.mul A.zero a) = A.add (A.mul A.zero a) A.zero
    rw [A.mul_comm A.zero a, ← A.left_distrib, A.zero_add, A.add_comm _ A.zero, A.zero_add]
  exact add_left_cancel h

instance algRing (A : CommAlgData R) : CommRing A.Carrier :=
  { algACG A with
    mul := A.mul
    one := A.one
    left_distrib := A.left_distrib
    right_distrib := fun a b c => by
      show A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c)
      rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]
    zero_mul := alg_zero_mul A
    mul_zero := fun a => (A.mul_comm a A.zero).trans (alg_zero_mul A a)
    mul_assoc := A.mul_assoc
    one_mul := A.one_mul
    mul_one := fun a => (A.mul_comm a A.one).trans (A.one_mul a)
    mul_comm := A.mul_comm }

instance lieACG (g : LieAlgData R) : AddCommGroup g.Carrier where
  add := g.add
  zero := g.zero
  neg := g.neg
  add_assoc := g.add_assoc
  zero_add := g.zero_add
  add_zero := fun a => (g.add_comm a g.zero).trans (g.zero_add a)
  neg_add_cancel := g.add_left_neg
  add_comm := g.add_comm
  nsmul := fun n a => @nsmulRec _ ⟨g.zero⟩ ⟨g.add⟩ n a
  zsmul := fun n a => @zsmulRec _ ⟨g.zero⟩ ⟨g.add⟩ ⟨g.neg⟩ (@nsmulRec _ ⟨g.zero⟩ ⟨g.add⟩) n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

variable {A : CommAlgData R} {g : LieAlgData R}

@[simp] theorem A_add (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] theorem A_neg (a : A.Carrier) : A.neg a = -a := rfl
@[simp] theorem A_zero : A.zero = (0 : A.Carrier) := rfl
@[simp] theorem A_mul (a b : A.Carrier) : A.mul a b = a * b := rfl
@[simp] theorem A_one : A.one = (1 : A.Carrier) := rfl
@[simp] theorem g_add (a b : g.Carrier) : g.add a b = a + b := rfl
@[simp] theorem g_neg (a : g.Carrier) : g.neg a = -a := rfl
@[simp] theorem g_zero : g.zero = (0 : g.Carrier) := rfl

theorem smul_zero' (r : R.Carrier) : A.smul r 0 = 0 := by
  have h := A.smul_add r 0 0
  simp only [A_add, add_zero] at h
  have h2 : A.smul r 0 + 0 = A.smul r 0 + A.smul r 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem smul_neg' (r : R.Carrier) (a : A.Carrier) : A.smul r (-a) = -(A.smul r a) := by
  rw [eq_neg_iff_add_eq_zero, ← A_add, ← A.smul_add, A_add, neg_add_cancel, smul_zero']

theorem smul_sub' (r : R.Carrier) (a b : A.Carrier) :
    A.smul r (a - b) = A.smul r a - A.smul r b := by
  rw [sub_eq_add_neg, ← A_add, A.smul_add, A_add, smul_neg', ← sub_eq_add_neg]

theorem smul_comm' (r s : R.Carrier) (a : A.Carrier) :
    A.smul r (A.smul s a) = A.smul s (A.smul r a) := by
  rw [← A.mul_smul, R.mul_comm, A.mul_smul]

def smulHom (A : CommAlgData R) (r : R.Carrier) : A.Carrier →+ A.Carrier where
  toFun := A.smul r
  map_zero' := smul_zero' r
  map_add' := A.smul_add r

theorem smul_sum' {n : Nat} (r : R.Carrier) (f : Fin n → A.Carrier) :
    A.smul r (∑ k, f k) = ∑ k, A.smul r (f k) :=
  map_sum (smulHom A r) f Finset.univ

theorem gsmul_zero (r : R.Carrier) : g.smul r 0 = 0 := by
  have h := g.smul_add r 0 0
  simp only [g_add, add_zero] at h
  have h2 : g.smul r 0 + 0 = g.smul r 0 + g.smul r 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem br_zero_left (y : g.Carrier) : g.bracket 0 y = 0 := by
  have h := g.bracket_add_left 0 0 y
  simp only [g_add, add_zero] at h
  have h2 : g.bracket 0 y + 0 = g.bracket 0 y + g.bracket 0 y := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem br_zero_right (y : g.Carrier) : g.bracket y 0 = 0 := by
  have h := g.bracket_add_right y 0 0
  simp only [g_add, add_zero] at h
  have h2 : g.bracket y 0 + 0 = g.bracket y 0 + g.bracket y 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem br_neg_right (x y : g.Carrier) : g.bracket x (-y) = -(g.bracket x y) := by
  rw [eq_neg_iff_add_eq_zero, ← g_add, ← g.bracket_add_right, g_add, neg_add_cancel, br_zero_right]

theorem br_neg_left (x y : g.Carrier) : g.bracket (-x) y = -(g.bracket x y) := by
  rw [eq_neg_iff_add_eq_zero, ← g_add, ← g.bracket_add_left, g_add, neg_add_cancel, br_zero_left]

theorem br_anti (x y : g.Carrier) : g.bracket x y = -(g.bracket y x) := by
  have h := g.bracket_self (x + y)
  rw [← g_add, g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self,
    g.bracket_self] at h
  simp only [g_add, g_zero, zero_add, add_zero] at h
  rw [eq_neg_iff_add_eq_zero]; exact h

theorem br_sub_right (x y z : g.Carrier) :
    g.bracket x (y - z) = g.bracket x y - g.bracket x z := by
  rw [sub_eq_add_neg, ← g_add, g.bracket_add_right, g_add, br_neg_right, ← sub_eq_add_neg]

end Inst

section Act
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

theorem act_add (x : g.Carrier) (a b : A.Carrier) : act.act x (a + b) = act.act x a + act.act x b :=
  act.act_add_alg x a b

theorem act_zero (x : g.Carrier) : act.act x 0 = 0 := by
  have h := act.act_add_alg x 0 0
  simp only [A_add, add_zero] at h
  have h2 : act.act x 0 + 0 = act.act x 0 + act.act x 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem act_neg (x : g.Carrier) (a : A.Carrier) : act.act x (-a) = -(act.act x a) := by
  rw [eq_neg_iff_add_eq_zero, ← act_add, neg_add_cancel, act_zero]

theorem act_sub (x : g.Carrier) (a b : A.Carrier) : act.act x (a - b) = act.act x a - act.act x b := by
  rw [sub_eq_add_neg, act_add, act_neg, ← sub_eq_add_neg]

theorem act_zero_vec (a : A.Carrier) : act.act 0 a = 0 := by
  have h := act.act_add_vec 0 0 a
  simp only [g_add, A_add, add_zero] at h
  have h2 : act.act 0 a + 0 = act.act 0 a + act.act 0 a := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem act_one (x : g.Carrier) : act.act x 1 = 0 := by
  have h := act.leibniz x 1 1
  simp only [A_mul, A_add, mul_one, one_mul] at h
  have h2 : act.act x 1 + 0 = act.act x 1 + act.act x 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

def actHom (x : g.Carrier) : A.Carrier →+ A.Carrier where
  toFun := act.act x
  map_zero' := act_zero act x
  map_add' := act_add act x

theorem act_sum {n : Nat} (x : g.Carrier) (f : Fin n → A.Carrier) :
    act.act x (∑ k, f k) = ∑ k, act.act x (f k) :=
  map_sum (actHom act x) f Finset.univ

end Act

section Tuples
variable {α : Type}

theorem updateFin_eq {p : Nat} (v : Fin p → α) (i : Fin p) (x : α) :
    updateFin v i x = Function.update v i x := by
  funext k
  by_cases h : k = i
  · subst h; simp [updateFin]
  · simp [updateFin, h]

theorem consFin_eq {p : Nat} (x : α) (v : Fin p → α) :
    consFin x v = (Fin.cons x v : Fin (p + 1) → α) := by
  funext k
  rcases k with ⟨_ | k, hk⟩
  · rfl
  · rfl

theorem tailFin_eq {p : Nat} (v : Fin (p + 1) → α) : tailFin v = Fin.tail v := rfl

end Tuples

section Forms
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R}

theorem AltForm.ext' {p : Nat} {ω η : AltForm R g A p} (h : ω.toFun = η.toFun) : ω = η := by
  cases ω; cases η; cases h; rfl

theorem form_add {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier) :
    ω.toFun (Function.update v i (x + y)) =
      ω.toFun (Function.update v i x) + ω.toFun (Function.update v i y) := by
  have := ω.map_add v i x y
  simpa only [updateFin_eq, g_add, A_add] using this

theorem form_smul {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (r : R.Carrier)
    (x : g.Carrier) :
    ω.toFun (Function.update v i (g.smul r x)) = A.smul r (ω.toFun (Function.update v i x)) := by
  have := ω.map_smul v i r x
  simpa only [updateFin_eq] using this

theorem form_upd_zero {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) :
    ω.toFun (Function.update v i 0) = 0 := by
  have h := form_add ω v i 0 0
  rw [add_zero] at h
  have h2 : ω.toFun (Function.update v i 0) + 0 =
      ω.toFun (Function.update v i 0) + ω.toFun (Function.update v i 0) := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem form_upd_neg {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (x : g.Carrier) :
    ω.toFun (Function.update v i (-x)) = -ω.toFun (Function.update v i x) := by
  rw [eq_neg_iff_add_eq_zero, ← form_add, neg_add_cancel, form_upd_zero]

theorem form_upd_sub {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) (i : Fin p) (x y : g.Carrier) :
    ω.toFun (Function.update v i (x - y)) =
      ω.toFun (Function.update v i x) - ω.toFun (Function.update v i y) := by
  rw [sub_eq_add_neg, form_add, form_upd_neg, ← sub_eq_add_neg]

theorem form_cons_add {p : Nat} (ω : AltForm R g A (p + 1)) (x y : g.Carrier) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons (x + y) w) = ω.toFun (Fin.cons x w) + ω.toFun (Fin.cons y w) := by
  have := form_add ω (Fin.cons 0 w) 0 x y
  simpa only [Fin.update_cons_zero] using this

theorem form_cons_smul {p : Nat} (ω : AltForm R g A (p + 1)) (r : R.Carrier) (x : g.Carrier)
    (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons (g.smul r x) w) = A.smul r (ω.toFun (Fin.cons x w)) := by
  have := form_smul ω (Fin.cons 0 w) 0 r x
  simpa only [Fin.update_cons_zero] using this

theorem form_cons_zero {p : Nat} (ω : AltForm R g A (p + 1)) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons 0 w) = 0 := by
  have := form_upd_zero ω (Fin.cons 0 w) 0
  simpa only [Fin.update_cons_zero] using this

theorem form_cons_neg {p : Nat} (ω : AltForm R g A (p + 1)) (x : g.Carrier) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons (-x) w) = -ω.toFun (Fin.cons x w) := by
  have := form_upd_neg ω (Fin.cons 0 w) 0 x
  simpa only [Fin.update_cons_zero] using this

theorem form_cons_sub {p : Nat} (ω : AltForm R g A (p + 1)) (x y : g.Carrier) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons (x - y) w) = ω.toFun (Fin.cons x w) - ω.toFun (Fin.cons y w) := by
  have := form_upd_sub ω (Fin.cons 0 w) 0 x y
  simpa only [Fin.update_cons_zero] using this

theorem form_alt {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) {i j : Fin p} (hij : i ≠ j)
    (h : v i = v j) : ω.toFun v = 0 := ω.map_alt v i j hij h

/-- generic antisymmetry from additivity and alternation at a pair of slots -/
theorem swap_of_alt {p : Nat} (F : (Fin p → g.Carrier) → A.Carrier)
    (hadd : ∀ v i x y, F (Function.update v i (x + y)) = F (Function.update v i x) + F (Function.update v i y))
    {i j : Fin p} (hij : i ≠ j) (halt : ∀ v : Fin p → g.Carrier, v i = v j → F v = 0)
    (v : Fin p → g.Carrier) (a b : g.Carrier) :
    F (Function.update (Function.update v i a) j b) = -F (Function.update (Function.update v i b) j a) := by
  have hji : j ≠ i := fun h => hij h.symm
  have key : ∀ c d, F (Function.update (Function.update v i c) j d) =
      F (Function.update (Function.update v j d) i c) := by
    intro c d; rw [Function.update_comm hij]
  have h0 := halt (Function.update (Function.update v i (a + b)) j (a + b)) (by
    rw [Function.update_self, Function.update_of_ne hij, Function.update_self])
  rw [hadd, key, key, hadd, hadd] at h0
  have e1 := halt (Function.update (Function.update v j a) i a) (by
    rw [Function.update_self, Function.update_of_ne hji, Function.update_self])
  have e2 := halt (Function.update (Function.update v j b) i b) (by
    rw [Function.update_self, Function.update_of_ne hji, Function.update_self])
  rw [e1, e2, ← key, ← key] at h0
  rw [eq_neg_iff_add_eq_zero]
  rw [zero_add, add_zero] at h0
  rw [add_comm]; exact h0

theorem form_swap {p : Nat} (ω : AltForm R g A p) {i j : Fin p} (hij : i ≠ j) (v : Fin p → g.Carrier)
    (a b : g.Carrier) :
    ω.toFun (Function.update (Function.update v i a) j b) =
      -ω.toFun (Function.update (Function.update v i b) j a) :=
  swap_of_alt ω.toFun (form_add ω) hij (fun v h => ω.map_alt v i j hij h) v a b

theorem fin01 {p : Nat} : (0 : Fin (p + 2)) ≠ 1 := by simp [Fin.ext_iff]

theorem form_swap01 {p : Nat} (ω : AltForm R g A (p + 2)) (x y : g.Carrier) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons x (Fin.cons y w)) = -ω.toFun (Fin.cons y (Fin.cons x w)) := by
  have h := form_swap ω (i := 0) (j := 1) fin01 (Fin.cons x (Fin.cons y w)) x y
  have e1 : Function.update (Function.update (Fin.cons x (Fin.cons y w) : Fin (p + 2) → g.Carrier) 0 x) 1 y =
      Fin.cons x (Fin.cons y w) := by
    have h0 : Function.update (Fin.cons x (Fin.cons y w) : Fin (p + 2) → g.Carrier) 0 x =
        Fin.cons x (Fin.cons y w) := Function.update_eq_self 0 _
    rw [h0]; exact Function.update_eq_self 1 _
  have e2 : Function.update (Function.update (Fin.cons x (Fin.cons y w) : Fin (p + 2) → g.Carrier) 0 y) 1 x =
      Fin.cons y (Fin.cons x w) := by
    rw [Fin.update_cons_zero]
    rw [show (1 : Fin (p + 2)) = Fin.succ 0 from rfl, ← Fin.cons_update, Fin.update_cons_zero]
  rw [e1, e2] at h; exact h

theorem form_cons_self {p : Nat} (ω : AltForm R g A (p + 2)) (x : g.Carrier) (w : Fin p → g.Carrier) :
    ω.toFun (Fin.cons x (Fin.cons x w)) = 0 :=
  ω.map_alt _ 0 1 fin01 rfl

/-! zero / add / neg / smul forms -/

def zeroF (p : Nat) : AltForm R g A p where
  toFun := fun _ => 0
  map_add := fun _ _ _ _ => by simp
  map_smul := fun _ _ r _ => (smul_zero' r).symm
  map_alt := fun _ _ _ _ _ => rfl

def addF {p : Nat} (ω η : AltForm R g A p) : AltForm R g A p where
  toFun := fun v => ω.toFun v + η.toFun v
  map_add := fun v i x y => by
    rw [ω.map_add, η.map_add]; simp only [A_add]; abel
  map_smul := fun v i r x => by
    rw [ω.map_smul, η.map_smul]; exact (A.smul_add _ _ _).symm
  map_alt := fun v i j hij h => by
    rw [ω.map_alt v i j hij h, η.map_alt v i j hij h]; simp

def negF {p : Nat} (ω : AltForm R g A p) : AltForm R g A p where
  toFun := fun v => -ω.toFun v
  map_add := fun v i x y => by
    rw [ω.map_add]; simp only [A_add]; abel
  map_smul := fun v i r x => by
    rw [ω.map_smul, smul_neg']
  map_alt := fun v i j hij h => by
    rw [ω.map_alt v i j hij h]; simp

def smulF {p : Nat} (r : R.Carrier) (ω : AltForm R g A p) : AltForm R g A p where
  toFun := fun v => A.smul r (ω.toFun v)
  map_add := fun v i x y => by
    rw [ω.map_add, A.smul_add]
  map_smul := fun v i s x => by
    rw [ω.map_smul, smul_comm']
  map_alt := fun v i j hij h => by
    rw [ω.map_alt v i j hij h]; exact smul_zero' r

@[simp] theorem zeroF_apply {p : Nat} (v : Fin p → g.Carrier) : (zeroF (A := A) p).toFun v = 0 := rfl
@[simp] theorem addF_apply {p : Nat} (ω η : AltForm R g A p) (v : Fin p → g.Carrier) :
    (addF ω η).toFun v = ω.toFun v + η.toFun v := rfl
@[simp] theorem negF_apply {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    (negF ω).toFun v = -ω.toFun v := rfl
@[simp] theorem smulF_apply {p : Nat} (r : R.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    (smulF r ω).toFun v = A.smul r (ω.toFun v) := rfl

@[simp] theorem ceIota_apply {p : Nat} (x : g.Carrier) (ω : AltForm R g A (p + 1)) (v : Fin p → g.Carrier) :
    (ceIota x ω).toFun v = ω.toFun (Fin.cons x v) := by
  show ω.toFun (consFin x v) = _
  rw [consFin_eq]

theorem iota_addv {p : Nat} (x y : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota (x + y) ω = addF (ceIota x ω) (ceIota y ω) := by
  apply AltForm.ext'; funext w; simp only [ceIota_apply, addF_apply]; exact form_cons_add ω x y w

theorem iota_smulv {p : Nat} (r : R.Carrier) (x : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota (g.smul r x) ω = smulF r (ceIota x ω) := by
  apply AltForm.ext'; funext w; simp only [ceIota_apply, smulF_apply]; exact form_cons_smul ω r x w

theorem iota_self {p : Nat} (x : g.Carrier) (ω : AltForm R g A (p + 2)) :
    ceIota x (ceIota x ω) = zeroF p := by
  apply AltForm.ext'; funext w; simp only [ceIota_apply, zeroF_apply]; exact form_cons_self ω x w

end Forms

section Lie
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

theorem finSumAlg_eq : ∀ {p : Nat} (f : Fin p → A.Carrier), finSumAlg A f = ∑ k, f k
  | 0, f => by simp [finSumAlg]
  | p + 1, f => by
    rw [finSumAlg, finSumAlg_eq, Fin.sum_univ_succ]; rfl

theorem lieDFun_eq {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act x ω v =
      act.act x (ω.toFun v) - ∑ k, ω.toFun (Function.update v k (g.bracket x (v k))) := by
  simp only [ceLieDerivFun, finSumAlg_eq, updateFin_eq, A_add, A_neg, sub_eq_add_neg]

theorem lieDFun0 (x : g.Carrier) (ω : AltForm R g A 0) (v : Fin 0 → g.Carrier) :
    ceLieDerivFun act x ω v = act.act x (ω.toFun v) := by
  rw [lieDFun_eq]; simp

def lieD {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) : AltForm R g A p where
  toFun := ceLieDerivFun act x ω
  map_add := fun v i y z => by
    simp only [updateFin_eq, A_add, lieDFun_eq, g_add]
    have hs : ∀ k, ω.toFun (Function.update (Function.update v i (y + z)) k
        (g.bracket x (Function.update v i (y + z) k))) =
        ω.toFun (Function.update (Function.update v i y) k (g.bracket x (Function.update v i y k))) +
        ω.toFun (Function.update (Function.update v i z) k (g.bracket x (Function.update v i z k))) := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, Function.update_idem]
        rw [← g_add, g.bracket_add_right, g_add, form_add]
      · simp only [Function.update_of_ne hk]
        rw [Function.update_comm (Ne.symm hk), Function.update_comm (Ne.symm hk),
          Function.update_comm (Ne.symm hk), form_add]
    rw [Finset.sum_congr rfl (fun k _ => hs k), Finset.sum_add_distrib, form_add, act_add]
    abel
  map_smul := fun v i r y => by
    simp only [updateFin_eq, lieDFun_eq]
    have hs : ∀ k, ω.toFun (Function.update (Function.update v i (g.smul r y)) k
        (g.bracket x (Function.update v i (g.smul r y) k))) =
        A.smul r (ω.toFun (Function.update (Function.update v i y) k
          (g.bracket x (Function.update v i y k)))) := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, Function.update_idem]
        rw [g.bracket_smul_right, form_smul]
      · simp only [Function.update_of_ne hk]
        rw [Function.update_comm (Ne.symm hk), Function.update_comm (Ne.symm hk), form_smul]
    rw [Finset.sum_congr rfl (fun k _ => hs k), form_smul, act.act_smul_alg, ← smul_sum',
      smul_sub']
  map_alt := fun v i j hij hv => by
    rw [lieDFun_eq, ω.map_alt v i j hij hv]; simp only [A_zero]; rw [act_zero, zero_sub, neg_eq_zero]
    rw [Finset.sum_eq_add i j hij]
    · have e1 : Function.update v i (g.bracket x (v i)) =
          Function.update (Function.update v i (g.bracket x (v i))) j (v i) := by
        set c := g.bracket x (v i)
        have h1 : Function.update v i c j = v i := by rw [Function.update_of_ne (Ne.symm hij), hv]
        rw [← h1, Function.update_eq_self]
      have e2 : Function.update v j (g.bracket x (v j)) =
          Function.update (Function.update v i (v i)) j (g.bracket x (v i)) := by
        rw [Function.update_eq_self, hv]
      rw [e1, e2, form_swap ω hij, neg_add_cancel]
    · intro c _ hc
      apply ω.map_alt _ i j hij
      rw [Function.update_of_ne hc.1.symm, Function.update_of_ne hc.2.symm, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem lieD_apply {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    (lieD act x ω).toFun v = ceLieDerivFun act x ω v := rfl

theorem lieDFun_addF {p : Nat} (x : g.Carrier) (ω η : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act x (addF ω η) v = ceLieDerivFun act x ω v + ceLieDerivFun act x η v := by
  simp only [lieDFun_eq, addF_apply, act_add, Finset.sum_add_distrib]; abel

theorem lieDFun_negF {p : Nat} (x : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act x (negF ω) v = -ceLieDerivFun act x ω v := by
  simp only [lieDFun_eq, negF_apply, act_neg, Finset.sum_neg_distrib]; abel

theorem lieDFun_smulF {p : Nat} (x : g.Carrier) (r : R.Carrier) (ω : AltForm R g A p)
    (v : Fin p → g.Carrier) :
    ceLieDerivFun act x (smulF r ω) v = A.smul r (ceLieDerivFun act x ω v) := by
  simp only [lieDFun_eq, smulF_apply, act.act_smul_alg, ← smul_sum', smul_sub']

theorem lieDFun_addv {p : Nat} (x y : g.Carrier) (ω : AltForm R g A p) (v : Fin p → g.Carrier) :
    ceLieDerivFun act (x + y) ω v = ceLieDerivFun act x ω v + ceLieDerivFun act y ω v := by
  simp only [lieDFun_eq, ← g_add, act.act_add_vec, g.bracket_add_left]
  simp only [g_add, A_add, form_add, Finset.sum_add_distrib]; abel

theorem lieDFun_smulv {p : Nat} (r : R.Carrier) (x : g.Carrier) (ω : AltForm R g A p)
    (v : Fin p → g.Carrier) :
    ceLieDerivFun act (g.smul r x) ω v = A.smul r (ceLieDerivFun act x ω v) := by
  simp only [lieDFun_eq, act.act_smul_vec, g.bracket_smul_left, form_smul, ← smul_sum', smul_sub']

/-- `ι_y L_x = L_x ι_y - ι_[x,y]` pointwise -/
theorem lieDFun_cons {p : Nat} (x y : g.Carrier) (ω : AltForm R g A (p + 1)) (w : Fin p → g.Carrier) :
    ceLieDerivFun act x ω (Fin.cons y w) =
      ceLieDerivFun act x (ceIota y ω) w - ω.toFun (Fin.cons (g.bracket x y) w) := by
  rw [lieDFun_eq, lieDFun_eq, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ceIota_apply, ← Fin.cons_update]
  abel

theorem iota_lieD {p : Nat} (x y : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota y (lieD act x ω) = addF (lieD act x (ceIota y ω)) (negF (ceIota (g.bracket x y) ω)) := by
  apply AltForm.ext'; funext w
  simp only [ceIota_apply, lieD_apply, addF_apply, negF_apply, lieDFun_cons, sub_eq_add_neg]

end Lie

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section Diff
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

theorem dfun0_cons (ω : AltForm R g A 0) (x : g.Carrier) (w : Fin 0 → g.Carrier) :
    ceDiffFun act ω (Fin.cons x w) = act.act x (ω.toFun w) := by
  show act.act ((Fin.cons x w : Fin 1 → g.Carrier) 0) (ω.toFun (tailFin (Fin.cons x w))) = _
  rw [Fin.cons_zero]
  congr 2

theorem dfun_succ_cons {p : Nat} (ω : AltForm R g A (p + 1)) (x : g.Carrier) (w : Fin (p + 1) → g.Carrier) :
    ceDiffFun act ω (Fin.cons x w) = ceLieDerivFun act x ω w - ceDiffFun act (ceIota x ω) w := by
  show A.add (ceLieDerivFun act ((Fin.cons x w : Fin (p + 2) → g.Carrier) 0) ω (tailFin (Fin.cons x w)))
    (A.neg (ceDiffFun act (ceIota ((Fin.cons x w : Fin (p + 2) → g.Carrier) 0) ω)
      (tailFin (Fin.cons x w)))) = _
  rw [Fin.cons_zero, tailFin_eq, Fin.tail_cons, A_add, A_neg, ← sub_eq_add_neg]

theorem dfun_addF : ∀ {p : Nat} (ω η : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
    ceDiffFun act (addF ω η) v = ceDiffFun act ω v + ceDiffFun act η v
  | 0, ω, η, v => by
    rw [← Fin.cons_self_tail v, dfun0_cons, dfun0_cons, dfun0_cons, addF_apply, act_add]
  | p + 1, ω, η, v => by
    rw [← Fin.cons_self_tail v, dfun_succ_cons, dfun_succ_cons, dfun_succ_cons, lieDFun_addF]
    have : ceIota (v 0) (addF ω η) = addF (ceIota (v 0) ω) (ceIota (v 0) η) := rfl
    rw [this, dfun_addF]; abel

theorem dfun_negF : ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
    ceDiffFun act (negF ω) v = -ceDiffFun act ω v
  | 0, ω, v => by
    rw [← Fin.cons_self_tail v, dfun0_cons, dfun0_cons, negF_apply, act_neg]
  | p + 1, ω, v => by
    rw [← Fin.cons_self_tail v, dfun_succ_cons, dfun_succ_cons, lieDFun_negF]
    have : ceIota (v 0) (negF ω) = negF (ceIota (v 0) ω) := rfl
    rw [this, dfun_negF]; abel

theorem dfun_smulF : ∀ {p : Nat} (r : R.Carrier) (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
    ceDiffFun act (smulF r ω) v = A.smul r (ceDiffFun act ω v)
  | 0, r, ω, v => by
    rw [← Fin.cons_self_tail v, dfun0_cons, dfun0_cons, smulF_apply, act.act_smul_alg]
  | p + 1, r, ω, v => by
    rw [← Fin.cons_self_tail v, dfun_succ_cons, dfun_succ_cons, lieDFun_smulF]
    have : ceIota (v 0) (smulF r ω) = smulF r (ceIota (v 0) ω) := rfl
    rw [this, dfun_smulF, smul_sub']

theorem dfun_zeroF {p : Nat} (v : Fin (p + 1) → g.Carrier) :
    ceDiffFun act (zeroF (A := A) p) v = 0 := by
  have h : (zeroF (A := A) (g := g) p) = addF (zeroF p) (zeroF p) := by
    apply AltForm.ext'; funext w; simp
  have h2 := dfun_addF act (zeroF (A := A) (g := g) p) (zeroF p) v
  rw [← h] at h2
  have h3 : ceDiffFun act (zeroF (A := A) p) v + 0 =
      ceDiffFun act (zeroF (A := A) p) v + ceDiffFun act (zeroF (A := A) p) v := by
    rw [add_zero]; exact h2
  exact (add_left_cancel h3).symm

theorem dfun_cons_self : ∀ {p : Nat} (ω : AltForm R g A (p + 1)) (x : g.Carrier) (u : Fin p → g.Carrier),
    ceDiffFun act (ceIota x ω) (Fin.cons x u) = ceLieDerivFun act x (ceIota x ω) u
  | 0, ω, x, u => by
    rw [dfun0_cons, lieDFun0]
  | p + 1, ω, x, u => by
    rw [dfun_succ_cons, iota_self, dfun_zeroF, sub_zero]

/-- multilinear alternating property -/
structure IsAlt {n : Nat} (F : (Fin n → g.Carrier) → A.Carrier) : Prop where
  add : ∀ v i x y, F (Function.update v i (x + y)) = F (Function.update v i x) + F (Function.update v i y)
  smul : ∀ v i r x, F (Function.update v i (g.smul r x)) = A.smul r (F (Function.update v i x))
  alt : ∀ (v : Fin n → g.Carrier) i j, i ≠ j → v i = v j → F v = 0

def mkAlt {n : Nat} (F : (Fin n → g.Carrier) → A.Carrier) (h : IsAlt F) : AltForm R g A n where
  toFun := F
  map_add := fun v i x y => by simpa only [updateFin_eq, g_add, A_add] using h.add v i x y
  map_smul := fun v i r x => by simpa only [updateFin_eq] using h.smul v i r x
  map_alt := h.alt

theorem dfun_isAlt : ∀ {p : Nat} (ω : AltForm R g A p), IsAlt (ceDiffFun act ω)
  | 0, ω => by
    refine ⟨?_, ?_, ?_⟩
    · intro v i x y
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rw [← Fin.cons_self_tail v, Fin.update_cons_zero, Fin.update_cons_zero, Fin.update_cons_zero,
        dfun0_cons, dfun0_cons, dfun0_cons, ← g_add, act.act_add_vec, A_add]
    · intro v i r x
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rw [← Fin.cons_self_tail v, Fin.update_cons_zero, Fin.update_cons_zero,
        dfun0_cons, dfun0_cons, act.act_smul_vec]
    · intro v i j hij _
      exact absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij
  | p + 1, ω => by
    have IH : ∀ x, IsAlt (ceDiffFun act (ceIota x ω)) := fun x => dfun_isAlt (ceIota x ω)
    have hF : ∀ x w, ceDiffFun act ω (Fin.cons x w) =
        ceLieDerivFun act x ω w - ceDiffFun act (ceIota x ω) w := fun x w => dfun_succ_cons act ω x w
    have hadd : ∀ (v : Fin (p + 2) → g.Carrier) i x y, ceDiffFun act ω (Function.update v i (x + y)) =
        ceDiffFun act ω (Function.update v i x) + ceDiffFun act ω (Function.update v i y) := by
      intro v i x y
      rw [← Fin.cons_self_tail v]
      refine Fin.cases ?_ (fun s => ?_) i
      · rw [Fin.update_cons_zero, Fin.update_cons_zero, Fin.update_cons_zero, hF, hF, hF,
          lieDFun_addv, iota_addv, dfun_addF]
        abel
      · rw [← Fin.cons_update, ← Fin.cons_update, ← Fin.cons_update, hF, hF, hF,
          (IH (v 0)).add]
        have := form_add (lieD act (v 0) ω) (Fin.tail v) s x y
        simp only [lieD_apply] at this
        rw [this]; abel
    refine ⟨hadd, ?_, ?_⟩
    · intro v i r x
      rw [← Fin.cons_self_tail v]
      refine Fin.cases ?_ (fun s => ?_) i
      · rw [Fin.update_cons_zero, Fin.update_cons_zero, hF, hF,
          lieDFun_smulv, iota_smulv, dfun_smulF, smul_sub']
      · rw [← Fin.cons_update, ← Fin.cons_update, hF, hF, (IH (v 0)).smul]
        have := form_smul (lieD act (v 0) ω) (Fin.tail v) s r x
        simp only [lieD_apply] at this
        rw [this, smul_sub']
    · -- alternation
      have altss : ∀ (v : Fin (p + 2) → g.Carrier) (s t : Fin (p + 1)), s ≠ t →
          v s.succ = v t.succ → ceDiffFun act ω v = 0 := by
        intro v s t hst hv
        rw [← Fin.cons_self_tail v, hF]
        have h1 := (lieD act (v 0) ω).map_alt (Fin.tail v) s t hst hv
        have h2 := (IH (v 0)).alt (Fin.tail v) s t hst hv
        simp only [lieD_apply] at h1
        rw [h1, h2, sub_zero]; rfl
      have alt01 : ∀ (v : Fin (p + 2) → g.Carrier), v 0 = v 1 → ceDiffFun act ω v = 0 := by
        intro v hv
        rw [← Fin.cons_self_tail v, hF, ← Fin.cons_self_tail (Fin.tail v), lieDFun_cons]
        have e : Fin.tail v 0 = v 0 := hv.symm
        rw [e, dfun_cons_self, g.bracket_self, g_zero, form_cons_zero]
        simp
      have alt0 : ∀ (v : Fin (p + 2) → g.Carrier) (t : Fin (p + 1)), v 0 = v t.succ →
          ceDiffFun act ω v = 0 := by
        intro v t hv
        by_cases ht : t = 0
        · subst ht; exact alt01 v hv
        · have hne : (Fin.succ (0 : Fin (p + 1))) ≠ t.succ := by
            intro h; exact ht (Fin.succ_injective _ h).symm
          have hsw := swap_of_alt (ceDiffFun act ω) hadd hne
            (fun w hw => altss w 0 t (Ne.symm ht) hw) v (v (Fin.succ 0)) (v t.succ)
          have e1 : Function.update (Function.update v (Fin.succ 0) (v (Fin.succ 0))) t.succ (v t.succ) = v := by
            rw [Function.update_eq_self, Function.update_eq_self]
          rw [e1] at hsw
          rw [hsw, neg_eq_zero]
          apply alt01
          show Function.update (Function.update v (Fin.succ 0) (v t.succ)) t.succ (v (Fin.succ 0)) 0 =
            Function.update (Function.update v (Fin.succ 0) (v t.succ)) t.succ (v (Fin.succ 0)) (Fin.succ 0)
          rw [Function.update_of_ne (Fin.succ_ne_zero t).symm, Function.update_of_ne (Fin.succ_ne_zero 0).symm,
            Function.update_of_ne hne, Function.update_self, hv]
      intro v i j hij hv
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ t => exact alt0 v t hv
      | succ s =>
        induction j using Fin.cases with
        | zero => exact alt0 v s hv.symm
        | succ t => exact altss v s t (fun h => hij (by rw [h])) hv

end Diff

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section DD
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

def dCE {p : Nat} (ω : AltForm R g A p) : AltForm R g A (p + 1) :=
  mkAlt (ceDiffFun act ω) (dfun_isAlt act ω)

@[simp] theorem dCE_apply {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier) :
    (dCE act ω).toFun v = ceDiffFun act ω v := rfl

theorem iota_dCE0 (x : g.Carrier) (ω : AltForm R g A 0) : ceIota x (dCE act ω) = lieD act x ω := by
  apply AltForm.ext'; funext w
  rw [ceIota_apply, dCE_apply, dfun0_cons, lieD_apply, lieDFun0]

theorem iota_dCE {p : Nat} (x : g.Carrier) (ω : AltForm R g A (p + 1)) :
    ceIota x (dCE act ω) = addF (lieD act x ω) (negF (dCE act (ceIota x ω))) := by
  apply AltForm.ext'; funext w
  rw [ceIota_apply, dCE_apply, dfun_succ_cons, addF_apply, negF_apply, lieD_apply, dCE_apply,
    sub_eq_add_neg]

/-- `[L_x, L_y] = L_[x,y]` -/
theorem lie_lie : ∀ {p : Nat} (ω : AltForm R g A p) (x y : g.Carrier) (w : Fin p → g.Carrier),
    ceLieDerivFun act x (lieD act y ω) w - ceLieDerivFun act y (lieD act x ω) w =
      ceLieDerivFun act (g.bracket x y) ω w
  | 0, ω, x, y, w => by
    rw [lieDFun0, lieDFun0, lieDFun0, lieD_apply, lieD_apply, lieDFun0, lieDFun0, act.act_bracket]
    simp only [A_add, A_neg, sub_eq_add_neg]
  | p + 1, ω, x, y, w => by
    rw [← Fin.cons_self_tail w]
    simp only [lieDFun_cons, iota_lieD, lieDFun_addF, lieDFun_negF, lieD_apply]
    have IH := lie_lie (ceIota (w 0) ω) x y (Fin.tail w)
    have hj : ω.toFun (Fin.cons (g.bracket y (g.bracket x (w 0))) (Fin.tail w)) -
        ω.toFun (Fin.cons (g.bracket x (g.bracket y (w 0))) (Fin.tail w)) =
        -ω.toFun (Fin.cons (g.bracket (g.bracket x y) (w 0)) (Fin.tail w)) := by
      rw [← form_cons_sub, ← form_cons_neg]
      congr 2
      rw [br_anti x (w 0), br_neg_right, br_anti (g.bracket x y) (w 0), neg_neg, ← sub_eq_zero]
      have J2 : g.bracket x (g.bracket y (w 0)) + g.bracket y (g.bracket (w 0) x) +
          g.bracket (w 0) (g.bracket x y) = 0 := by
        simpa only [g_add, g_zero] using g.jacobi x y (w 0)
      rw [← neg_eq_zero, ← J2]; abel
    linear_combination IH + hj

end DD

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section DD2
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

/-- `L_x d = d L_x` -/
theorem lie_d : ∀ {p : Nat} (ω : AltForm R g A p) (x : g.Carrier) (w : Fin (p + 1) → g.Carrier),
    ceLieDerivFun act x (dCE act ω) w = ceDiffFun act (lieD act x ω) w
  | 0, ω, x, w => by
    rw [← Fin.cons_self_tail w, lieDFun_cons, iota_dCE0, dCE_apply, dfun0_cons, dfun0_cons,
      lieD_apply]
    have h := lie_lie act ω x (w 0) (Fin.tail w)
    rw [lieDFun0 act (g.bracket x (w 0))] at h
    rw [lieDFun0 act (w 0)] at h
    rw [lieD_apply] at h
    linear_combination h
  | p + 1, ω, x, w => by
    rw [← Fin.cons_self_tail w, lieDFun_cons, iota_dCE, lieDFun_addF, lieDFun_negF, dCE_apply,
      dfun_succ_cons, dfun_succ_cons, iota_lieD, dfun_addF, dfun_negF, lie_d (ceIota (w 0) ω) x]
    have h := lie_lie act ω x (w 0) (Fin.tail w)
    linear_combination h

theorem dd : ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
    ceDiffFun act (dCE act ω) v = 0
  | 0, ω, v => by
    rw [← Fin.cons_self_tail v, dfun_succ_cons, iota_dCE0, lie_d, sub_self]
  | p + 1, ω, v => by
    rw [← Fin.cons_self_tail v, dfun_succ_cons, iota_dCE, dfun_addF, dfun_negF, dd, lie_d]
    simp

theorem fin1_eq {α : Type} (w : Fin 1 → α) : w = fun _ => w 0 := by
  funext k; rw [Fin.fin_one_eq_zero k]

theorem part1 : ∃ (dC : ∀ {p : Nat}, AltForm R g A p → AltForm R g A (p + 1)),
        (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 1) → g.Carrier),
          (dC ω).toFun v = ceDiffFun act ω v) ∧
        (∀ {p : Nat} (ω : AltForm R g A p) (v : Fin (p + 2) → g.Carrier),
          (dC (dC ω)).toFun v = A.zero) ∧
        (∀ (f : AltForm R g A 0) (x : g.Carrier),
          (dC f).toFun (fun _ => x) = act.act x (f.toFun (fun k => Fin.elim0 k))) ∧
        (∀ (α : AltForm R g A 1) (x y : g.Carrier),
          (dC α).toFun (consFin x (fun _ => y)) =
            A.add (A.add (act.act x (α.toFun (fun _ => y)))
                         (A.neg (act.act y (α.toFun (fun _ => x)))))
                  (A.neg (α.toFun (fun _ => g.bracket x y)))) ∧
        (∀ (β : AltForm R g A 2) (x y z : g.Carrier),
          let f2 := fun a b => β.toFun (consFin a (fun _ => b))
          (dC β).toFun (consFin x (consFin y (fun _ => z))) =
            A.add
              (A.add (act.act x (f2 y z))
                (A.add (A.neg (act.act y (f2 x z))) (act.act z (f2 x y))))
              (A.add (A.neg (f2 (g.bracket x y) z))
                (A.add (f2 (g.bracket x z) y) (A.neg (f2 (g.bracket y z) x))))) := by
  refine ⟨fun ω => dCE act ω, fun ω v => rfl, fun ω v => dd act ω v, ?_, ?_, ?_⟩
  · intro f x
    rw [dCE_apply]
    have : (fun _ : Fin 1 => x) = Fin.cons x (fun k => Fin.elim0 k) := by
      funext k; rw [Fin.fin_one_eq_zero k]; rfl
    rw [this, dfun0_cons]
  · intro α x y
    rw [dCE_apply, consFin_eq]
    have e1 : (fun _ : Fin 1 => y) = Fin.cons y (fun k => Fin.elim0 k) := by
      funext k; rw [Fin.fin_one_eq_zero k]; rfl
    rw [dfun_succ_cons, lieDFun_eq, e1, dfun0_cons, ceIota_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.update_cons_zero, A_add, A_neg,
      add_zero]
    have e2 : (Fin.cons (g.bracket x y) (fun k => Fin.elim0 k) : Fin 1 → g.Carrier) =
        fun _ => g.bracket x y := by
      funext k; rw [Fin.fin_one_eq_zero k]; rfl
    have e3 : (Fin.cons x (fun k => Fin.elim0 k) : Fin 1 → g.Carrier) = fun _ => x := by
      funext k; rw [Fin.fin_one_eq_zero k]; rfl
    rw [e2, e3]; abel
  · intro β x y z
    simp only []
    rw [dCE_apply, consFin_eq, consFin_eq, dfun_succ_cons, dfun_succ_cons, lieDFun_eq, lieDFun_eq]
    have e1 : (fun _ : Fin 1 => z) = Fin.cons z (fun k => Fin.elim0 k) := by
      funext k; rw [Fin.fin_one_eq_zero k]; rfl
    have hc : ∀ a b : g.Carrier, β.toFun (consFin a (fun _ => b)) =
        β.toFun (Fin.cons a (Fin.cons b (fun k => Fin.elim0 k))) := by
      intro a b; rw [consFin_eq]
      congr 2; funext k; rw [Fin.fin_one_eq_zero k]; rfl
    simp only [hc]
    rw [e1, dfun0_cons]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ceIota_apply, ← Fin.cons_update, A_add, A_neg]
    have s1 : β.toFun (Fin.cons y (Fin.cons (g.bracket x z) (fun k => Fin.elim0 k))) =
        -β.toFun (Fin.cons (g.bracket x z) (Fin.cons y (fun k => Fin.elim0 k))) := form_swap01 β _ _ _
    have s2 : β.toFun (Fin.cons x (Fin.cons (g.bracket y z) (fun k => Fin.elim0 k))) =
        -β.toFun (Fin.cons (g.bracket y z) (Fin.cons x (fun k => Fin.elim0 k))) := form_swap01 β _ _ _
    have e4 : ∀ c : g.Carrier, (Fin.cons c (fun k => Fin.elim0 k) : Fin 1 → g.Carrier) =
        fun _ => c := by
      intro c; funext k; rw [Fin.fin_one_eq_zero k]; rfl
    rw [s1, s2]; abel

end DD2

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section Spencer
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

theorem dex_add : ∀ (e : DiffOpExpr R g A) (a b : A.Carrier),
    diffOpExprAct act e (a + b) = diffOpExprAct act e a + diffOpExprAct act e b
  | .ofAlg c, a, b => by simp only [diffOpExprAct, A_mul, mul_add]
  | .ofLie x, a, b => by simp only [diffOpExprAct, act_add]
  | .add e1 e2, a, b => by simp only [diffOpExprAct, A_add, dex_add e1, dex_add e2]; abel
  | .neg e, a, b => by simp only [diffOpExprAct, A_neg, dex_add e]; abel
  | .smul r e, a, b => by
    simp only [diffOpExprAct]; rw [dex_add e]; exact A.smul_add r _ _
  | .mul e1 e2, a, b => by simp only [diffOpExprAct, dex_add e1, dex_add e2]

theorem dex_smul : ∀ (e : DiffOpExpr R g A) (r : R.Carrier) (a : A.Carrier),
    diffOpExprAct act e (A.smul r a) = A.smul r (diffOpExprAct act e a)
  | .ofAlg c, r, a => by
    simp only [diffOpExprAct]
    rw [A.mul_comm, ← A.smul_mul_assoc, A.mul_comm]
  | .ofLie x, r, a => by simp only [diffOpExprAct, act.act_smul_alg]
  | .add e1 e2, r, a => by simp only [diffOpExprAct, dex_smul e1, dex_smul e2, A.smul_add]
  | .neg e, r, a => by simp only [diffOpExprAct, dex_smul e, A_neg, smul_neg']
  | .smul s e, r, a => by simp only [diffOpExprAct, dex_smul e, smul_comm']
  | .mul e1 e2, r, a => by simp only [diffOpExprAct, dex_smul e1, dex_smul e2]

theorem dex_resp {e1 e2 : DiffOpExpr R g A} (h : DiffOpRel act e1 e2) :
    diffOpExprAct act e1 = diffOpExprAct act e2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => funext b; simp only [diffOpExprAct, ih1, ih2]
  | neg_congr _ ih => funext b; simp only [diffOpExprAct, ih]
  | smul_congr r _ ih => funext b; simp only [diffOpExprAct, ih]
  | mul_congr _ _ ih1 ih2 => funext b; simp only [diffOpExprAct, ih1, ih2]
  | add_assoc x y z => funext b; simp only [diffOpExprAct, A_add, add_assoc]
  | add_comm x y => funext b; simp only [diffOpExprAct, A_add, add_comm]
  | zero_add x => funext b; simp only [diffOpExprAct, A_add, A_mul, A_zero, zero_mul, zero_add]
  | add_left_neg x => funext b; simp only [diffOpExprAct, A_add, A_neg, A_mul, A_zero, zero_mul,
      neg_add_cancel]
  | mul_assoc x y z => rfl
  | one_mul x => funext b; simp only [diffOpExprAct, A_mul, A_one, one_mul]
  | mul_one x => funext b; simp only [diffOpExprAct, A_mul, A_one, one_mul]
  | left_distrib x y z => funext b; simp only [diffOpExprAct, A_add, dex_add]
  | right_distrib x y z => rfl
  | smul_add r x y => funext b; simp only [diffOpExprAct, A.smul_add]
  | add_smul r s x => funext b; simp only [diffOpExprAct, A.add_smul]
  | mul_smul r s x => funext b; simp only [diffOpExprAct, A.mul_smul]
  | one_smul x => funext b; simp only [diffOpExprAct, A.one_smul]
  | smul_mul_left r x y => rfl
  | smul_mul_right r x y => funext b; simp only [diffOpExprAct, dex_smul]
  | alg_add a c => funext b; simp only [diffOpExprAct, A_add, A_mul, add_mul]
  | alg_neg a => funext b; simp only [diffOpExprAct, A_neg, A_mul, neg_mul]
  | alg_smul r a => funext b; simp only [diffOpExprAct, A.smul_mul_assoc]
  | alg_mul a c => funext b; simp only [diffOpExprAct, A_mul, mul_assoc]
  | lie_add x y => funext b; simp only [diffOpExprAct, act.act_add_vec]
  | lie_smul r x => funext b; simp only [diffOpExprAct, act.act_smul_vec]
  | leibniz_comm x a =>
    funext b; simp only [diffOpExprAct]; rw [act.leibniz]; simp only [A_add, A_neg, A_mul]; ring
  | lie_comm x y => funext b; simp only [diffOpExprAct, act.act_bracket]

def dActDef (d : DiffOpAlg act) (a : A.Carrier) : A.Carrier :=
  Quot.lift (fun e => diffOpExprAct act e a) (fun _ _ h => congrFun (dex_resp act h) a) d

theorem dAct_add (d : DiffOpAlg act) (a b : A.Carrier) :
    dActDef act d (a + b) = dActDef act d a + dActDef act d b := by
  induction d using Quot.ind with
  | _ e => exact dex_add act e a b

theorem dAct_smul (d : DiffOpAlg act) (r : R.Carrier) (a : A.Carrier) :
    dActDef act d (A.smul r a) = A.smul r (dActDef act d a) := by
  induction d using Quot.ind with
  | _ e => exact dex_smul act e r a

theorem dAct_zero (d : DiffOpAlg act) : dActDef act d 0 = 0 := by
  have h := dAct_add act d 0 0
  rw [add_zero] at h
  have h2 : dActDef act d 0 + 0 = dActDef act d 0 + dActDef act d 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem dAct_mul (d1 d2 : DiffOpAlg act) (a : A.Carrier) :
    dActDef act (diffOpMul act d1 d2) a = dActDef act d1 (dActDef act d2 a) := by
  induction d1 using Quot.ind with
  | _ e1 =>
    induction d2 using Quot.ind with
    | _ e2 => rfl

theorem diffOpMul_one (d : DiffOpAlg act) : diffOpMul act d (mkDiffOp act (.ofAlg A.one)) = d := by
  induction d using Quot.ind with
  | _ e => exact Quot.sound (DiffOpRel.mul_one e)

theorem Spencer_ext {p : Nat} {dA : DiffOpAlg act → A.Carrier → A.Carrier}
    {ψ1 ψ2 : SpencerCochain act dA p} (h : ψ1.toFun = ψ2.toFun) : ψ1 = ψ2 := by
  cases ψ1; cases ψ2; cases h; rfl

def evS {p : Nat} (ψ : SpencerCochain act (dActDef act) p) : AltForm R g A p where
  toFun := fun v => ψ.toFun (mkDiffOp act (.ofAlg A.one)) v
  map_add := fun v i x y => ψ.map_add _ v i x y
  map_smul := fun v i r x => ψ.map_smul _ v i r x
  map_alt := fun v i j hij h => ψ.map_alt _ v i j hij h

def extS {p : Nat} (ω : AltForm R g A p) : SpencerCochain act (dActDef act) p where
  toFun := fun d v => dActDef act d (ω.toFun v)
  left_D_linear := fun d1 d2 v => dAct_mul act d1 d2 _
  map_add := fun d v i x y => by rw [ω.map_add, A_add, dAct_add]; rfl
  map_smul := fun d v i r x => by rw [ω.map_smul, dAct_smul]
  map_alt := fun d v i j hij h => by rw [ω.map_alt v i j hij h, A_zero, dAct_zero]

theorem part2 : ∃ (dAct : DiffOpAlg act → A.Carrier → A.Carrier),
        (∀ (e : DiffOpExpr R g A) (a : A.Carrier),
          dAct (mkDiffOp act e) a = diffOpExprAct act e a) ∧
        (∀ (p : Nat),
          ∃ (ev : SpencerCochain act dAct p → AltForm R g A p)
            (ext : AltForm R g A p → SpencerCochain act dAct p),
            (∀ (ψ : SpencerCochain act dAct p) (v : Fin p → g.Carrier),
              (ev ψ).toFun v = ψ.toFun (mkDiffOp act (.ofAlg A.one)) v) ∧
            (∀ (ω : AltForm R g A p), ev (ext ω) = ω) ∧
            (∀ (ψ : SpencerCochain act dAct p), ext (ev ψ) = ψ)) := by
  refine ⟨dActDef act, fun e a => rfl, fun p => ⟨evS act, extS act, fun ψ v => rfl, ?_, ?_⟩⟩
  · intro ω
    apply AltForm.ext'; funext v
    show A.mul A.one (ω.toFun v) = ω.toFun v
    exact A.one_mul _
  · intro ψ
    apply Spencer_ext; funext d v
    show dActDef act d (ψ.toFun (mkDiffOp act (.ofAlg A.one)) v) = ψ.toFun d v
    rw [← ψ.left_D_linear, diffOpMul_one]

end Spencer

section DR
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {act : LieActionOnAlg R g A}
  (Ω : RelDeRhamComplex act)

theorem phi_succ {p : Nat} (ω : Ω.Form (p + 1)) (x : g.Carrier) (w : Fin p → g.Carrier) :
    dRToCEFun Ω ω (Fin.cons x w) = dRToCEFun Ω (Ω.iota x ω) w := rfl

theorem phi_add : ∀ {p : Nat} (ω1 ω2 : Ω.Form p) (v : Fin p → g.Carrier),
    dRToCEFun Ω (Ω.add ω1 ω2) v = dRToCEFun Ω ω1 v + dRToCEFun Ω ω2 v
  | 0, ω1, ω2, v => Ω.eval0_add ω1 ω2
  | p + 1, ω1, ω2, v => by
    rw [← Fin.cons_self_tail v, phi_succ, phi_succ, phi_succ, Ω.iota_add_form, phi_add]

theorem phi_neg : ∀ {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier),
    dRToCEFun Ω (Ω.neg ω) v = -dRToCEFun Ω ω v
  | 0, ω, v => Ω.eval0_neg ω
  | p + 1, ω, v => by
    rw [← Fin.cons_self_tail v, phi_succ, phi_succ, Ω.iota_neg_form, phi_neg]

theorem phi_zero : ∀ {p : Nat} (v : Fin p → g.Carrier), dRToCEFun Ω (Ω.zero p) v = 0
  | 0, v => Ω.eval0_zero
  | p + 1, v => by
    rw [← Fin.cons_self_tail v, phi_succ, Ω.iota_zero_form, phi_zero]

theorem phi_smul_iota : ∀ {q : Nat} (r : R.Carrier) (x : g.Carrier) (η : Ω.Form (q + 1))
    (w : Fin q → g.Carrier),
    dRToCEFun Ω (Ω.smulR r (Ω.iota x η)) w = A.smul r (dRToCEFun Ω (Ω.iota x η) w)
  | 0, r, x, η, w => Ω.eval0_smul r _
  | q + 1, r, x, η, w => by
    rw [← Fin.cons_self_tail w, phi_succ, phi_succ, ← Ω.iota_smul_vec, Ω.iota_skew, phi_neg,
      Ω.iota_smul_vec, phi_smul_iota, Ω.iota_skew x, phi_neg, smul_neg', neg_neg]

theorem phi_iota_zero : ∀ {q : Nat} (θ : Ω.Form (q + 1)) (x : g.Carrier) (w : Fin q → g.Carrier)
    (k : Fin q), w k = x → dRToCEFun Ω (Ω.iota x θ) w = 0
  | 0, θ, x, w, k, _ => k.elim0
  | q + 1, θ, x, w, k, hk => by
    rw [← Fin.cons_self_tail w, phi_succ]
    induction k using Fin.cases with
    | zero =>
      have : w 0 = x := hk
      rw [this, Ω.iota_self, phi_zero]
    | succ s =>
      rw [Ω.iota_skew, phi_neg, phi_iota_zero (Ω.iota (w 0) θ) x (Fin.tail w) s hk, neg_zero]

theorem phi_isAlt : ∀ {p : Nat} (ω : Ω.Form p), IsAlt (dRToCEFun Ω ω)
  | 0, ω => ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩
  | p + 1, ω => by
    refine ⟨?_, ?_, ?_⟩
    · intro v i x y
      rw [← Fin.cons_self_tail v]
      induction i using Fin.cases with
      | zero =>
        rw [Fin.update_cons_zero, Fin.update_cons_zero, Fin.update_cons_zero, phi_succ, phi_succ,
          phi_succ, ← g_add, Ω.iota_add_vec, phi_add]
      | succ s =>
        rw [← Fin.cons_update, ← Fin.cons_update, ← Fin.cons_update, phi_succ, phi_succ, phi_succ,
          (phi_isAlt (Ω.iota (v 0) ω)).add]
    · intro v i r x
      rw [← Fin.cons_self_tail v]
      induction i using Fin.cases with
      | zero =>
        rw [Fin.update_cons_zero, Fin.update_cons_zero, phi_succ, phi_succ, Ω.iota_smul_vec,
          phi_smul_iota]
      | succ s =>
        rw [← Fin.cons_update, ← Fin.cons_update, phi_succ, phi_succ,
          (phi_isAlt (Ω.iota (v 0) ω)).smul]
    · intro v i j hij hv
      rw [← Fin.cons_self_tail v, phi_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ t => exact phi_iota_zero Ω ω (v 0) (Fin.tail v) t hv.symm
      | succ s =>
        induction j using Fin.cases with
        | zero => exact phi_iota_zero Ω ω (v 0) (Fin.tail v) s hv
        | succ t =>
          exact (phi_isAlt (Ω.iota (v 0) ω)).alt (Fin.tail v) s t (fun h => hij (by rw [h])) hv

def PhiF {p : Nat} (ω : Ω.Form p) : AltForm R g A p := mkAlt (dRToCEFun Ω ω) (phi_isAlt Ω ω)

@[simp] theorem PhiF_apply {p : Nat} (ω : Ω.Form p) (v : Fin p → g.Carrier) :
    (PhiF Ω ω).toFun v = dRToCEFun Ω ω v := rfl

theorem PhiF_iota {p : Nat} (x : g.Carrier) (ω : Ω.Form (p + 1)) :
    ceIota x (PhiF Ω ω) = PhiF Ω (Ω.iota x ω) := by
  apply AltForm.ext'; funext w; rw [ceIota_apply, PhiF_apply, PhiF_apply, phi_succ]

theorem phi_lie : ∀ {p : Nat} (x : g.Carrier) (ω : Ω.Form p) (w : Fin p → g.Carrier),
    dRToCEFun Ω (Ω.lieDeriv x ω) w = ceLieDerivFun act x (PhiF Ω ω) w
  | 0, x, ω, w => by rw [lieDFun0]; exact Ω.lieDeriv_0 x ω
  | p + 1, x, ω, w => by
    rw [← Fin.cons_self_tail w, phi_succ, Ω.lieDeriv_iota, phi_add, phi_neg, phi_lie, lieDFun_cons,
      PhiF_iota, PhiF_apply, phi_succ, ← sub_eq_add_neg]

theorem phi_d : ∀ {p : Nat} (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
    dRToCEFun Ω (Ω.dR ω) v = ceDiffFun act (PhiF Ω ω) v
  | 0, ω, v => by
    rw [← Fin.cons_self_tail v, phi_succ, Ω.cartan_0, dfun0_cons, PhiF_apply]
    exact Ω.lieDeriv_0 _ ω
  | p + 1, ω, v => by
    rw [← Fin.cons_self_tail v, phi_succ, Ω.cartan_succ, phi_add, phi_neg, phi_lie, phi_d,
      dfun_succ_cons, PhiF_iota, ← sub_eq_add_neg]

end DR

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section Iso
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} {act : LieActionOnAlg R g A}
  (Ω : RelDeRhamComplex act)

theorem hcoc {p : Nat} (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) : IsCECocycle act (PhiF Ω z.val) := by
  intro v
  rw [← phi_d, z.2, phi_zero]; rfl

theorem rel_fwd : ∀ {p : Nat} (a b : { ω : Ω.Form p // IsDRCocycle Ω ω }),
    DRCohomRel Ω a b → CECohomRel act ⟨PhiF Ω a.val, hcoc Ω a⟩ ⟨PhiF Ω b.val, hcoc Ω b⟩
  | 0, a, b, h => by
    show (PhiF Ω a.val).toFun = (PhiF Ω b.val).toFun
    have : a.val = b.val := h
    rw [this]
  | q + 1, a, b, h => by
    obtain ⟨η, hη⟩ := h
    refine ⟨PhiF Ω η, fun v => ?_⟩
    show dRToCEFun Ω a.val v + -dRToCEFun Ω b.val v = ceDiffFun act (PhiF Ω η) v
    rw [← phi_neg, ← phi_add, hη, phi_d]

theorem rel_bwd (Ψ : ∀ q, AltForm R g A q → Ω.Form q) (hΨ : ∀ q α, PhiF Ω (Ψ q α) = α)
    (hinj : ∀ q (ω1 ω2 : Ω.Form q), PhiF Ω ω1 = PhiF Ω ω2 → ω1 = ω2)
    (hc : ∀ {q} (z : { α : AltForm R g A q // IsCECocycle act α }), IsDRCocycle Ω (Ψ q z.val)) :
    ∀ {p : Nat} (a b : { α : AltForm R g A p // IsCECocycle act α }),
    CECohomRel act a b → DRCohomRel Ω ⟨Ψ p a.val, hc a⟩ ⟨Ψ p b.val, hc b⟩
  | 0, a, b, h => by
    show Ψ 0 a.val = Ψ 0 b.val
    have : a.val = b.val := AltForm.ext' h
    rw [this]
  | q + 1, a, b, h => by
    obtain ⟨η, hη⟩ := h
    refine ⟨Ψ q η, hinj (q + 1) _ _ (AltForm.ext' (funext fun v => ?_))⟩
    have hv : ∀ q α v, dRToCEFun Ω (Ψ q α) v = α.toFun v :=
      fun q α v => congrFun (congrArg AltForm.toFun (hΨ q α)) v
    rw [PhiF_apply, PhiF_apply, phi_add, phi_neg, hv, hv, phi_d, hΨ]
    exact hη v

theorem part3 : ∃ (Φ : ∀ p : Nat, Ω.Form p → AltForm R g A p),
        (∀ (p : Nat) (ω : Ω.Form p) (v : Fin p → g.Carrier),
          (Φ p ω).toFun v = dRToCEFun Ω ω v) ∧
        (∀ (p : Nat) (ω : Ω.Form p) (v : Fin (p + 1) → g.Carrier),
          (Φ (p + 1) (Ω.dR ω)).toFun v = ceDiffFun act (Φ p ω) v) ∧
        ((∀ p : Nat,
            (∀ ω1 ω2 : Ω.Form p, Φ p ω1 = Φ p ω2 → ω1 = ω2) ∧
            (∀ α : AltForm R g A p, ∃ ω : Ω.Form p, Φ p ω = α)) →
          ∀ p : Nat,
            ∃ (Hiso : DRCohom Ω p → CECohom act p),
              (∀ (z : { ω : Ω.Form p // IsDRCocycle Ω ω }) (hz : IsCECocycle act (Φ p z.val)),
                Hiso (mkDRCohom Ω z) = mkCECohom act ⟨Φ p z.val, hz⟩) ∧
              (∀ a b : DRCohom Ω p, Hiso a = Hiso b → a = b) ∧
              (∀ b : CECohom act p, ∃ a : DRCohom Ω p, Hiso a = b)) := by
  refine ⟨fun p ω => PhiF Ω ω, fun p ω v => rfl, fun p ω v => phi_d Ω ω v, ?_⟩
  intro hbij p
  classical
  let Ψ : ∀ q, AltForm R g A q → Ω.Form q := fun q α => Classical.choose ((hbij q).2 α)
  have hΨ : ∀ q α, PhiF Ω (Ψ q α) = α := fun q α => Classical.choose_spec ((hbij q).2 α)
  have hinj : ∀ q (ω1 ω2 : Ω.Form q), PhiF Ω ω1 = PhiF Ω ω2 → ω1 = ω2 := fun q => (hbij q).1
  have hc : ∀ {q} (z : { α : AltForm R g A q // IsCECocycle act α }), IsDRCocycle Ω (Ψ q z.val) := by
    intro q z
    apply hinj (q + 1)
    apply AltForm.ext'; funext v
    rw [PhiF_apply, PhiF_apply, phi_d, hΨ, phi_zero]
    exact z.2 v
  let H : DRCohom Ω p → CECohom act p :=
    Quot.lift (fun z => mkCECohom act ⟨PhiF Ω z.val, hcoc Ω z⟩)
      (fun a b h => Quot.sound (rel_fwd Ω a b h))
  let K : CECohom act p → DRCohom Ω p :=
    Quot.lift (fun z => mkDRCohom Ω ⟨Ψ p z.val, hc z⟩)
      (fun a b h => Quot.sound (rel_bwd Ω Ψ hΨ hinj hc a b h))
  have KH : ∀ a, K (H a) = a := by
    intro a
    induction a using Quot.ind with
    | _ z =>
      show mkDRCohom Ω ⟨Ψ p (PhiF Ω z.val), _⟩ = mkDRCohom Ω z
      congr 1; apply Subtype.ext; exact hinj p _ _ (hΨ p _)
  have HK : ∀ b, H (K b) = b := by
    intro b
    induction b using Quot.ind with
    | _ z =>
      show mkCECohom act ⟨PhiF Ω (Ψ p z.val), _⟩ = mkCECohom act z
      congr 1; apply Subtype.ext; exact hΨ p _
  refine ⟨H, fun z hz => rfl, fun a b h => ?_, fun b => ⟨K b, HK b⟩⟩
  rw [← KH a, ← KH b, h]

end Iso

section CEC
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

def constF (a : A.Carrier) : AltForm R g A 0 where
  toFun := fun _ => a
  map_add := fun _ i => i.elim0
  map_smul := fun _ i => i.elim0
  map_alt := fun _ i => i.elim0

def ceComplex : RelDeRhamComplex act where
  Form := fun p => AltForm R g A p
  zero := fun p => zeroF p
  add := fun ω η => addF ω η
  neg := fun ω => negF ω
  smulR := fun r ω => smulF r ω
  eval0 := fun ω => ω.toFun (fun k => k.elim0)
  of0 := fun a => constF a
  eval0_of0 := fun a => rfl
  of0_eval0 := fun ω => AltForm.ext' (funext fun v => congrArg ω.toFun (funext fun k => k.elim0))
  eval0_zero := rfl
  eval0_add := fun _ _ => rfl
  eval0_neg := fun _ => rfl
  eval0_smul := fun _ _ => rfl
  dR := fun ω => dCE act ω
  dR_zero := AltForm.ext' (funext fun v => dfun_zeroF act v)
  dR_add := fun ω1 ω2 => AltForm.ext' (funext fun v => dfun_addF act ω1 ω2 v)
  dR_neg := fun ω => AltForm.ext' (funext fun v => dfun_negF act ω v)
  dR_dR := fun ω => AltForm.ext' (funext fun v => dd act ω v)
  iota := fun x ω => ceIota x ω
  iota_add_vec := fun x y ω => iota_addv x y ω
  iota_smul_vec := fun r x ω => iota_smulv r x ω
  iota_add_form := fun _ _ _ => rfl
  iota_neg_form := fun _ _ => rfl
  iota_zero_form := fun _ => rfl
  iota_self := fun x ω => iota_self x ω
  iota_skew := fun x y ω => AltForm.ext' (funext fun v => by
    simp only [ceIota_apply, negF_apply]; exact form_swap01 ω y x v)
  lieDeriv := fun x ω => lieD act x ω
  lieDeriv_0 := fun x ω => lieDFun0 act x ω _
  cartan_0 := fun x ω => iota_dCE0 act x ω
  cartan_succ := fun x ω => iota_dCE act x ω
  lieDeriv_iota := fun x y ω => iota_lieD act x y ω

theorem phi_ce : ∀ {p : Nat} (ω : AltForm R g A p) (v : Fin p → g.Carrier),
    dRToCEFun (ceComplex act) ω v = ω.toFun v
  | 0, ω, v => congrArg ω.toFun (funext fun k => k.elim0)
  | p + 1, ω, v => by
    rw [← Fin.cons_self_tail v]
    exact (phi_ce (ceIota (v 0) ω) (Fin.tail v)).trans (ceIota_apply _ _ _)

end CEC

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section Aff

abbrev FA := AddMonoidAlgebra ℤ (ℤ × ℕ)

noncomputable def boxS (p : Aff1Poly) : Finset (ℤ × ℕ) :=
  (Finset.Ioo (-(p.xBound : ℤ)) p.xBound) ×ˢ Finset.range p.yBound

noncomputable def toFin (p : Aff1Poly) : (ℤ × ℕ) →₀ ℤ :=
  Finsupp.onFinset (boxS p) (fun n => p.coeff n.1 n.2) (by
    intro n hn
    by_contra hm
    apply hn
    apply p.zero_outside
    simp only [boxS, Finset.mem_product, Finset.mem_Ioo, Finset.mem_range] at hm
    omega)

noncomputable def toF : Aff1Ring → FA :=
  Quot.lift (fun p => AddMonoidAlgebra.ofCoeff (toFin p)) (fun p q h => by
    congr 1; ext n; simp only [toFin, Finsupp.onFinset_apply]; exact h n.1 n.2)

theorem toF_coeff (p : Aff1Poly) (i : ℤ) (j : ℕ) :
    (toF (Quot.mk _ p)).coeff (i, j) = p.coeff i j := by
  show (toFin p) (i, j) = _
  simp only [toFin, Finsupp.onFinset_apply]

noncomputable def polyOf (f : FA) : Aff1Poly where
  coeff := fun i j => f.coeff (i, j)
  xBound := f.coeff.support.sup (fun n => n.1.natAbs + 1)
  yBound := f.coeff.support.sup (fun n => n.2 + 1)
  zero_outside := by
    intro i j h
    by_contra hne
    have hmem : (i, j) ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have h1 := Finset.le_sup (f := fun n : ℤ × ℕ => n.1.natAbs + 1) hmem
    have h2 := Finset.le_sup (f := fun n : ℤ × ℕ => n.2 + 1) hmem
    simp only at h1 h2
    omega

noncomputable def ofF (f : FA) : Aff1Ring := Quot.mk _ (polyOf f)

theorem toF_ofF (f : FA) : toF (ofF f) = f := by
  apply AddMonoidAlgebra.ext
  ext ⟨i, j⟩
  exact toF_coeff (polyOf f) i j

theorem ofF_toF (a : Aff1Ring) : ofF (toF a) = a := by
  induction a using Quot.ind with
  | _ p => exact Quot.sound (fun i j => toF_coeff p i j)

theorem toF_inj {a b : Aff1Ring} (h : toF a = toF b) : a = b := by
  rw [← ofF_toF a, h, ofF_toF]

noncomputable def zs (r : ℤ) (f : FA) : FA := r • f

noncomputable def aff1Alg : CommAlgData intCommRing where
  Carrier := Aff1Ring
  zero := ofF 0
  one := ofF 1
  add := fun a b => ofF (toF a + toF b)
  neg := fun a => ofF (-toF a)
  mul := fun a b => ofF (toF a * toF b)
  smul := fun r a => ofF (zs r (toF a))
  add_assoc := fun a b c => by simp only [toF_ofF, add_assoc]
  add_comm := fun a b => by simp only [add_comm]
  zero_add := fun a => by simp only [toF_ofF, zero_add, ofF_toF]
  add_left_neg := fun a => by simp only [toF_ofF, neg_add_cancel]
  mul_assoc := fun a b c => by simp only [toF_ofF, mul_assoc]
  mul_comm := fun a b => by simp only [mul_comm]
  one_mul := fun a => by simp only [toF_ofF, one_mul, ofF_toF]
  left_distrib := fun a b c => by simp only [toF_ofF, mul_add]
  smul_add := fun r a b => by
    simp only [toF_ofF, zs]; exact congrArg ofF (smul_add (@id ℤ r) _ _)
  add_smul := fun r s a => congrArg ofF (by
    rw [toF_ofF, toF_ofF]; exact add_smul (@id ℤ r) (@id ℤ s) (toF a))
  mul_smul := fun r s a => congrArg ofF (by
    rw [toF_ofF]; exact mul_smul (@id ℤ r) (@id ℤ s) (toF a))
  one_smul := fun a => by
    show ofF ((1 : ℤ) • toF a) = a
    rw [one_smul, ofF_toF]
  smul_mul_assoc := fun r a b => by
    simp only [toF_ofF, zs]; exact congrArg ofF (smul_mul_assoc (@id ℤ r) _ _).symm

theorem toF_add (a b : aff1Alg.Carrier) : toF (aff1Alg.add a b) = toF a + toF b := by
  show toF (ofF _) = _; rw [toF_ofF]
theorem toF_neg (a : aff1Alg.Carrier) : toF (aff1Alg.neg a) = -toF a := by
  show toF (ofF _) = _; rw [toF_ofF]
theorem toF_mul (a b : aff1Alg.Carrier) : toF (aff1Alg.mul a b) = toF a * toF b := by
  show toF (ofF _) = _; rw [toF_ofF]
theorem toF_smul (r : ℤ) (a : aff1Alg.Carrier) : toF (aff1Alg.smul r a) = r • toF a := by
  show toF (ofF _) = _; rw [toF_ofF]; rfl
theorem toF_zero : toF aff1Alg.zero = 0 := by
  show toF (ofF _) = _; rw [toF_ofF]
theorem toF_one : toF aff1Alg.one = 1 := by
  show toF (ofF _) = _; rw [toF_ofF]

noncomputable def DHc (f : (ℤ × ℕ) →₀ ℤ) : (ℤ × ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun n => n.1 * f n) (by
    intro n hn; rw [Finsupp.mem_support_iff]; intro h; apply hn; rw [h, mul_zero])

noncomputable def DH (f : FA) : FA := AddMonoidAlgebra.ofCoeff (DHc f.coeff)

theorem DH_coeff (f : FA) (n : ℤ × ℕ) : (DH f).coeff n = n.1 * f.coeff n := by
  show DHc f.coeff n = _
  simp only [DHc, Finsupp.onFinset_apply]

noncomputable def DEc (f : (ℤ × ℕ) →₀ ℤ) : (ℤ × ℕ) →₀ ℤ :=
  Finsupp.onFinset (f.support.image (fun n => (n.1 + 1, n.2 - 1)))
    (fun n => ((n.2 + 1 : ℕ) : ℤ) * f (n.1 - 1, n.2 + 1)) (by
    intro n hn
    rw [Finset.mem_image]
    refine ⟨(n.1 - 1, n.2 + 1), ?_, ?_⟩
    · rw [Finsupp.mem_support_iff]; intro h; apply hn; rw [h, mul_zero]
    · ext <;> simp)

noncomputable def DE (f : FA) : FA := AddMonoidAlgebra.ofCoeff (DEc f.coeff)

theorem DE_coeff (f : FA) (n : ℤ × ℕ) :
    (DE f).coeff n = ((n.2 + 1 : ℕ) : ℤ) * f.coeff (n.1 - 1, n.2 + 1) := by
  show DEc f.coeff n = _
  simp only [DEc, Finsupp.onFinset_apply]

theorem DH_add (f g : FA) : DH (f + g) = DH f + DH g := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DH_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

theorem DE_add (f g : FA) : DE (f + g) = DE f + DE g := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DE_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

theorem DH_smul (r : ℤ) (f : FA) : DH (r • f) = r • DH f := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DH_coeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring

theorem DE_smul (r : ℤ) (f : FA) : DE (r • f) = r • DE f := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DE_coeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring

theorem DH_neg (f : FA) : DH (-f) = -DH f := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DH_coeff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, mul_neg]

theorem DE_neg (f : FA) : DE (-f) = -DE f := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DE_coeff, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, mul_neg]

theorem DH_zero : DH 0 = 0 := by
  apply AddMonoidAlgebra.ext; ext n; simp [DH_coeff]

theorem DE_zero : DE 0 = 0 := by
  apply AddMonoidAlgebra.ext; ext n; simp [DE_coeff]

theorem DHDE (f : FA) : DH (DE f) = DE (DH f) + DE f := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DH_coeff, DE_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

theorem DH_single (m : ℤ × ℕ) (r : ℤ) :
    DH (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single m (m.1 * r) := by
  apply AddMonoidAlgebra.ext; ext n
  simp only [DH_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

theorem DE_single (a : ℤ) (b : ℕ) (c : ℤ) :
    DE (AddMonoidAlgebra.single (a, b) c) = AddMonoidAlgebra.single (a + 1, b - 1) ((b : ℤ) * c) := by
  apply AddMonoidAlgebra.ext; ext ⟨m1, m2⟩
  simp only [DE_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  split_ifs with h1 h2 h2
  · obtain ⟨-, rfl⟩ := h1; push_cast; ring
  · exfalso; apply h2; omega
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp
    · exfalso; apply h1; omega
  · simp

theorem DH_mul (f g : FA) : DH (f * g) = DH f * g + f * DH g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [DH_zero]
  | add f1 f2 h1 h2 => rw [add_mul, DH_add, h1, h2, DH_add]; ring
  | single m r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [DH_zero]
    | add g1 g2 h1 h2 => rw [mul_add, DH_add, h1, h2, DH_add]; ring
    | single m' r' =>
      rw [AddMonoidAlgebra.single_mul_single, DH_single, DH_single, DH_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add]
      congr 1; simp only [Prod.fst_add]; ring

theorem DE_mul (f g : FA) : DE (f * g) = DE f * g + f * DE g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [DE_zero]
  | add f1 f2 h1 h2 => rw [add_mul, DE_add, h1, h2, DE_add]; ring
  | single m r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [DE_zero]
    | add g1 g2 h1 h2 => rw [mul_add, DE_add, h1, h2, DE_add]; ring
    | single m' r' =>
      obtain ⟨a, b⟩ := m
      obtain ⟨a', b'⟩ := m'
      rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, DE_single, DE_single, DE_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk,
        Prod.mk_add_mk]
      rcases b with _ | b <;> rcases b' with _ | b'
      · simp
      · simp only [Nat.cast_zero, zero_mul, AddMonoidAlgebra.single_zero, zero_add]
        congr 1
        · ext <;> simp <;> ring
        · push_cast; ring
      · simp only [Nat.cast_zero, zero_mul, mul_zero, AddMonoidAlgebra.single_zero, add_zero]
        congr 1
        · ext <;> simp <;> ring
        · push_cast; ring
      · rw [show (a + 1 + a', b + 1 - 1 + (b' + 1)) = (a + a' + 1, b + 1 + (b' + 1) - 1) by
            ext <;> simp <;> omega,
          show (a + (a' + 1), b + 1 + (b' + 1 - 1)) = (a + a' + 1, b + 1 + (b' + 1) - 1) by
            ext <;> simp <;> omega,
          ← AddMonoidAlgebra.single_add]
        congr 1; push_cast; ring

end Aff

end OMA.P_mo_464585

namespace OMA.P_mo_464585

section Closed
variable {R : CommRingData} {g : LieAlgData R} {A : CommAlgData R} (act : LieActionOnAlg R g A)

theorem closed_const (α : AltForm R g A 1) (c : g.Carrier → R.Carrier)
    (hα : ∀ v, α.toFun v = A.smul (c (v 0)) 1) (hc : ∀ x y, A.smul (c (g.bracket x y)) 1 = 0)
    (v : Fin 2 → g.Carrier) : ceDiffFun act α v = 0 := by
  rw [← Fin.cons_self_tail v, dfun_succ_cons, ← Fin.cons_self_tail (Fin.tail v), lieDFun_cons,
    dfun0_cons, lieDFun0, ceIota_apply, ceIota_apply, hα, hα, hα]
  simp only [Fin.cons_zero, hc, act.act_smul_alg, act_one, smul_zero', sub_zero]

end Closed

section Aff2

theorem key_smulv (r u1 u2 : ℤ) (X Y : FA) : (r * u1) • X + (r * u2) • Y = r • (u1 • X + u2 • Y) := by
  simp only [mul_smul, smul_add]

theorem key_smula (r u1 u2 : ℤ) (f : FA) :
    u1 • DH (r • f) + u2 • DE (r • f) = r • (u1 • DH f + u2 • DE f) := by
  rw [DH_smul, DE_smul, smul_add, smul_comm u1 r, smul_comm u2 r]

theorem key_br (u1 u2 v1 v2 : ℤ) (f : FA) :
    (0 : ℤ) • DH f + (u1 * v2 - u2 * v1) • DE f =
      (u1 • DH (v1 • DH f + v2 • DE f) + u2 • DE (v1 • DH f + v2 • DE f)) +
        -(v1 • DH (u1 • DH f + u2 • DE f) + v2 • DE (u1 • DH f + u2 • DE f)) := by
  simp only [DH_add, DE_add, DH_smul, DE_smul, DHDE]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem upd0 {α : Type} (v : Fin 1 → α) (z : α) : updateFin v 0 z 0 = z := by simp [updateFin]

noncomputable def aff1Act : LieActionOnAlg intCommRing aff1LieAlg aff1Alg where
  act := fun u a => ofF (zs (u : ℤ × ℤ).1 (DH (toF a)) + zs (u : ℤ × ℤ).2 (DE (toF a)))
  act_add_vec := fun x y a => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, aff1LieAlg, add_smul]
    abel
  act_smul_vec := fun r x a => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, aff1LieAlg]
    exact key_smulv r x.1 x.2 _ _
  act_add_alg := fun x a b => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, DH_add, DE_add, smul_add]
    abel
  act_smul_alg := fun x r a => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs]
    exact key_smula r x.1 x.2 _
  leibniz := fun x a b => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, DH_mul, DE_mul, zsmul_eq_mul]
    ring
  act_bracket := fun x y a => by
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, aff1LieAlg]
    exact key_br x.1 x.2 y.1 y.2 _


theorem FA_one_coeff : (1 : FA).coeff (0, 0) = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_same

noncomputable def alphaF : AltForm intCommRing aff1LieAlg aff1Alg 1 where
  toFun := fun v => aff1Alg.smul (v 0 : ℤ × ℤ).1 aff1Alg.one
  map_add := fun v i x y => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [upd0, upd0, upd0]
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, aff1LieAlg]
    exact add_smul _ _ _
  map_smul := fun v i r x => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [upd0, upd0]
    apply toF_inj
    simp only [aff1Alg, toF_ofF, zs, aff1LieAlg]
    exact mul_smul (@id ℤ r) _ _
  map_alt := fun v i j hij _ => absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) hij

theorem part4 :
    (aff1LieAlg.bracket (1, 0) (0, 1) = (0, 1) ∧
      ∃ (aff1Alg : CommAlgData intCommRing)
        (aff1Act : LieActionOnAlg intCommRing aff1LieAlg aff1Alg)
        (aff1DR : RelDeRhamComplex aff1Act),
        ∃ (hCarr : aff1Alg.Carrier = Aff1Ring),
          (∀ (p : Aff1Poly),
            cast hCarr (aff1Act.act (1, 0) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
              Quot.mk Aff1PolyEq (aff1DerivH p)) ∧
          (∀ (p : Aff1Poly),
            cast hCarr (aff1Act.act (0, 1) (cast hCarr.symm (Quot.mk Aff1PolyEq p))) =
              Quot.mk Aff1PolyEq (aff1DerivE p)) ∧
          (∀ (p : Aff1Poly),
            IsLieInvariant aff1Act (cast hCarr.symm (Quot.mk Aff1PolyEq p)) ↔
            ∀ (i : Int) (j : Nat), (i ≠ 0 ∨ j ≠ 0) → p.coeff i j = 0) ∧
          (∀ p : Nat,
            (∀ ω1 ω2 : aff1DR.Form p,
              (∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω1 v = dRToCEFun aff1DR ω2 v) →
              ω1 = ω2) ∧
            (∀ α : AltForm intCommRing aff1LieAlg aff1Alg p,
              ∃ ω : aff1DR.Form p,
                ∀ v : Fin p → aff1LieAlg.Carrier, dRToCEFun aff1DR ω v = α.toFun v)) ∧
          (∃ (ω : aff1DR.Form 1),
            IsDRCocycle aff1DR ω ∧
            ∀ (f : aff1DR.Form 0), aff1DR.dR f ≠ ω)) := by
  refine ⟨rfl, aff1Alg, aff1Act, ceComplex aff1Act, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    show aff1Act.act (1, 0) (Quot.mk _ p) = _
    apply toF_inj
    show toF (ofF _) = _
    rw [toF_ofF]
    apply AddMonoidAlgebra.ext; ext ⟨i, j⟩
    rw [toF_coeff]
    simp [zs, DH_coeff, DE_coeff, toF_coeff, aff1DerivH]
  · intro p
    show aff1Act.act (0, 1) (Quot.mk _ p) = _
    apply toF_inj
    show toF (ofF _) = _
    rw [toF_ofF]
    apply AddMonoidAlgebra.ext; ext ⟨i, j⟩
    rw [toF_coeff]
    simp [zs, DH_coeff, DE_coeff, toF_coeff, aff1DerivE]
  · intro p
    show (∀ u, aff1Act.act u (Quot.mk _ p) = aff1Alg.zero) ↔ _
    constructor
    · intro h i j hij
      have hH := congrArg toF (h (1, 0))
      have hE := congrArg toF (h (0, 1))
      change toF (ofF _) = toF (ofF 0) at hH hE
      rw [toF_ofF, toF_ofF] at hH hE
      simp only [zs, one_smul, zero_smul, add_zero, zero_add] at hH hE
      rcases hij with hi | hj
      · have := congrArg (fun f : FA => f.coeff (i, j)) hH
        simp only [DH_coeff, toF_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply, mul_eq_zero] at this
        exact this.resolve_left hi
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have := congrArg (fun f : FA => f.coeff (i + 1, j')) hE
        simp only [DE_coeff, toF_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply, mul_eq_zero, add_sub_cancel_right] at this
        rcases this with h0 | h0
        · exact absurd h0 (by positivity)
        · exact h0
    · intro h u
      apply toF_inj
      show toF (ofF _) = toF (ofF 0)
      rw [toF_ofF, toF_ofF]
      have h1 : DH (toF (Quot.mk _ p)) = 0 := by
        apply AddMonoidAlgebra.ext; ext ⟨i, j⟩
        simp only [DH_coeff, toF_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hi : i = 0
        · simp [hi]
        · rw [h i j (Or.inl hi), mul_zero]
      have h2 : DE (toF (Quot.mk _ p)) = 0 := by
        apply AddMonoidAlgebra.ext; ext ⟨i, j⟩
        simp only [DE_coeff, toF_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [h (i - 1) (j + 1) (Or.inr (Nat.succ_ne_zero j)), mul_zero]
      simp only [zs]
      rw [h1, h2, smul_zero, smul_zero, add_zero]
  · intro p
    refine ⟨fun ω1 ω2 h => AltForm.ext' (funext fun v =>
      (phi_ce aff1Act ω1 v).symm.trans ((h v).trans (phi_ce aff1Act ω2 v))),
      fun α => ⟨α, fun v => phi_ce aff1Act α v⟩⟩
  · refine ⟨alphaF, ?_, ?_⟩
    · apply AltForm.ext'; funext v
      show ceDiffFun aff1Act alphaF v = 0
      refine closed_const aff1Act alphaF (fun u => (u : ℤ × ℤ).1) (fun v => rfl) ?_ v
      intro x y
      show aff1Alg.smul (0 : ℤ) aff1Alg.one = aff1Alg.zero
      apply toF_inj
      show toF (ofF _) = toF (ofF 0)
      rw [toF_ofF, toF_ofF]
      simp [zs]
    · intro f hf
      have h1 := congrArg (fun ω : AltForm intCommRing aff1LieAlg aff1Alg 1 =>
        ω.toFun (Fin.cons (((1 : ℤ), (0 : ℤ)) : aff1LieAlg.Carrier) (fun k => Fin.elim0 k))) hf
      change ceDiffFun aff1Act f _ = alphaF.toFun _ at h1
      have h1' := (dfun0_cons aff1Act f _ _).symm.trans h1
      have h2 := congrArg (fun a => (toF a).coeff (0, 0)) h1'
      change (toF (ofF (zs 1 (DH (toF (f.toFun _))) + zs 0 (DE (toF (f.toFun _)))))).coeff (0, 0) =
        (toF (ofF (zs 1 (toF (ofF 1))))).coeff (0, 0) at h2
      rw [toF_ofF, toF_ofF, toF_ofF] at h2
      simp only [zs, one_smul, zero_smul, add_zero, DH_coeff, zero_mul, FA_one_coeff] at h2
      exact absurd h2 (by decide)

end Aff2

end OMA.P_mo_464585

theorem OMA.solution : type_of% @OMA.S_mo_464585.main :=
  ⟨fun R g A act => OMA.P_mo_464585.part1 act, fun R g A act => OMA.P_mo_464585.part2 act,
    fun R g A act Ω => OMA.P_mo_464585.part3 Ω, OMA.P_mo_464585.part4⟩
