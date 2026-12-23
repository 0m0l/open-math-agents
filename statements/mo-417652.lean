import Mathlib.Init

/-!
# Finite Cell Directed DG Categories from Full Exceptional Collections (mo-417652)

We formalize from first principles over an arbitrary commutative ring `R`:
1. DG categories, cochain complexes, cohomology via `Quot`, DG functors,
   quasi-equivalences, DG modules, Bondal-Kapranov shifts/cones/retracts,
   triangulated generation hulls, full exceptional collections, and Morita equivalences.
2. Part 1: Any DG category `E` admitting a full exceptional collection
   `X : Fin n → E.Ob` is Morita equivalent to its strictly directed DG subcategory
   `E'` (with `Hom i j = 0` for `i > j` and `Hom i i ≃ R[0]`).
3. Part 2: For any strictly directed finite-dimensional minimal DG category `M`
   on `Fin n`, there exists its minimal DG realization `Mdg` (with `d = 0` and
   composition determined by `M.compCoeff`), a strictly directed finite cell
   bar-cobar DG category `B = ΩB(M)` (explicit finite cell list with strict
   lexicographic cell filtration by `(span, barLen)`), and a quasi-equivalence
   (and Morita equivalence) `ε : B → Mdg`.
4. Part 3: Composing Morita equivalences and quasi-equivalences yields a direct
   Morita equivalence from the finite cell directed DG category `B` to `E`.
5. Part 4: A concrete non-degenerate 4-object `A_3`-quiver DG category witness
   over `Int` (3 exceptional objects plus a mapping cone) whose bar-cobar model
   has a length-2 bar cell with genuinely non-zero differential.
-/

namespace OMA.S_mo_417652

/-! ## Section 1: Commutative Rings, Signs, and Finite Sums -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def signUnit (R : CommRingData) (k : Int) : R.Carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

def sumList {α : Type} (R : CommRingData) : List α → (α → R.Carrier) → R.Carrier
  | [], _ => R.zero
  | a :: l, f => R.add (f a) (sumList R l f)

def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-! ## Section 2: Cochain Complexes and Cohomology -/

structure CochainComplex (R : CommRingData) where
  Carrier : Int → Type
  zero : ∀ n, Carrier n
  add : ∀ {n}, Carrier n → Carrier n → Carrier n
  neg : ∀ {n}, Carrier n → Carrier n
  smul : ∀ {n}, R.Carrier → Carrier n → Carrier n
  d : ∀ {n}, Carrier n → Carrier (n + 1)
  add_assoc : ∀ {n} (x y z : Carrier n), add (add x y) z = add x (add y z)
  zero_add : ∀ {n} (x : Carrier n), add (zero n) x = x
  add_zero : ∀ {n} (x : Carrier n), add x (zero n) = x
  add_left_neg : ∀ {n} (x : Carrier n), add (neg x) x = zero n
  add_comm : ∀ {n} (x y : Carrier n), add x y = add y x
  smul_add : ∀ {n} (r : R.Carrier) (x y : Carrier n),
    smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ {n} (r s : R.Carrier) (x : Carrier n),
    smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ {n} (r s : R.Carrier) (x : Carrier n),
    smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ {n} (x : Carrier n), smul R.one x = x
  d_add : ∀ {n} (x y : Carrier n), d (add x y) = add (d x) (d y)
  d_smul : ∀ {n} (r : R.Carrier) (x : Carrier n), d (smul r x) = smul r (d x)
  d_d : ∀ {n} (x : Carrier n), d (d x) = zero (n + 1 + 1)

def Cocycle {R : CommRingData} (C : CochainComplex R) (n : Int) : Type :=
  { x : C.Carrier n // C.d x = C.zero (n + 1) }

def IsCoboundary {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x : C.Carrier n) : Prop :=
  ∃ (m : Int) (hm : m + 1 = n) (y : C.Carrier m),
    hm ▸ C.d y = x

def CohomRel {R : CommRingData} (C : CochainComplex R) (n : Int)
    (x y : Cocycle C n) : Prop :=
  IsCoboundary C (C.add x.val (C.neg y.val))

def Cohom {R : CommRingData} (C : CochainComplex R) (n : Int) : Type :=
  Quot (CohomRel C n)

def IsAcyclic {R : CommRingData} (C : CochainComplex R) : Prop :=
  ∀ (n : Int) (x : C.Carrier n), C.d x = C.zero (n + 1) → IsCoboundary C x

structure CochainMap {R : CommRingData} (C D : CochainComplex R) where
  fn : ∀ {n}, C.Carrier n → D.Carrier n
  map_add : ∀ {n} (x y : C.Carrier n), fn (C.add x y) = D.add (fn x) (fn y)
  map_smul : ∀ {n} (r : R.Carrier) (x : C.Carrier n), fn (C.smul r x) = D.smul r (fn x)
  map_d : ∀ {n} (x : C.Carrier n), fn (C.d x) = D.d (fn x)

def cochainMapCohom {R : CommRingData} {C D : CochainComplex R}
    (f : CochainMap C D) (n : Int) : Cohom C n → Cohom D n :=
  Quot.lift
    (fun x : Cocycle C n =>
      Quot.mk (CohomRel D n) ⟨f.fn x.val, by
        rw [← f.map_d, x.property]
        have h1 : f.fn (C.add (C.zero (n + 1)) (C.zero (n + 1))) =
            D.add (f.fn (C.zero (n + 1))) (f.fn (C.zero (n + 1))) :=
          f.map_add _ _
        rw [C.zero_add] at h1
        have h2 := congrArg (D.add (D.neg (f.fn (C.zero (n + 1))))) h1
        rw [D.add_left_neg, ← D.add_assoc, D.add_left_neg, D.zero_add] at h2
        exact h2.symm⟩)
    (fun x y hxy => by
      apply Quot.sound
      rcases hxy with ⟨m, hm, w, hw⟩
      refine ⟨m, hm, f.fn w, ?_⟩
      cases hm
      change D.d (f.fn w) = D.add (f.fn x.val) (D.neg (f.fn y.val))
      have hneg : ∀ (z : C.Carrier (m + 1)), f.fn (C.neg z) = D.neg (f.fn z) := by
        intro z
        have h0 : f.fn (C.add (C.neg z) z) = D.add (f.fn (C.neg z)) (f.fn z) := f.map_add _ _
        rw [C.add_left_neg] at h0
        have hz : f.fn (C.zero (m + 1)) = D.zero (m + 1) := by
          have h1 : f.fn (C.add (C.zero (m + 1)) (C.zero (m + 1))) =
              D.add (f.fn (C.zero (m + 1))) (f.fn (C.zero (m + 1))) :=
            f.map_add _ _
          rw [C.zero_add] at h1
          have h2 := congrArg (D.add (D.neg (f.fn (C.zero (m + 1))))) h1
          rw [D.add_left_neg, ← D.add_assoc, D.add_left_neg, D.zero_add] at h2
          exact h2.symm
        rw [hz] at h0
        have h3 := congrArg (fun t => D.add t (D.neg (f.fn z))) h0
        rw [D.zero_add, D.add_assoc, D.add_comm (f.fn z), D.add_left_neg, D.add_zero] at h3
        exact h3.symm
      have hw' : C.d w = C.add x.val (C.neg y.val) := hw
      rw [← f.map_d, hw', f.map_add, hneg])

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ b, ∃ a, f a = b)

def IsQuasiIso {R : CommRingData} {C D : CochainComplex R}
    (f : CochainMap C D) : Prop :=
  ∀ n : Int, IsBijective (cochainMapCohom f n)

/-! ## Section 3: DG Categories, DG Functors, DG Modules, and Morita Equivalence -/

structure DGCategory (R : CommRingData) where
  Ob : Type
  Hom : Ob → Ob → CochainComplex R
  id : ∀ (x : Ob), (Hom x x).Carrier 0
  comp : ∀ {x y z : Ob} {m n : Int},
    (Hom y z).Carrier m → (Hom x y).Carrier n → (Hom x z).Carrier (m + n)
  d_id : ∀ (x : Ob), (Hom x x).d (id x) = (Hom x x).zero (0 + 1)
  comp_assoc : ∀ {w x y z : Ob} {k m n : Int}
    (h : (Hom y z).Carrier k) (g : (Hom x y).Carrier m) (f : (Hom w x).Carrier n),
    (Int.add_assoc k m n) ▸ comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {x y : Ob} {n : Int} (f : (Hom x y).Carrier n),
    (Int.zero_add n) ▸ comp (id y) f = f
  comp_id : ∀ {x y : Ob} {n : Int} (f : (Hom x y).Carrier n),
    (Int.add_zero n) ▸ comp f (id x) = f
  comp_add_left : ∀ {x y z : Ob} {m n : Int}
    (g₁ g₂ : (Hom y z).Carrier m) (f : (Hom x y).Carrier n),
    comp ((Hom y z).add g₁ g₂) f = (Hom x z).add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {x y z : Ob} {m n : Int}
    (g : (Hom y z).Carrier m) (f₁ f₂ : (Hom x y).Carrier n),
    comp g ((Hom x y).add f₁ f₂) = (Hom x z).add (comp g f₁) (comp g f₂)
  comp_smul_left : ∀ {x y z : Ob} {m n : Int}
    (r : R.Carrier) (g : (Hom y z).Carrier m) (f : (Hom x y).Carrier n),
    comp ((Hom y z).smul r g) f = (Hom x z).smul r (comp g f)
  comp_smul_right : ∀ {x y z : Ob} {m n : Int}
    (r : R.Carrier) (g : (Hom y z).Carrier m) (f : (Hom x y).Carrier n),
    comp g ((Hom x y).smul r f) = (Hom x z).smul r (comp g f)
  leibniz : ∀ {x y z : Ob} {m n : Int}
    (g : (Hom y z).Carrier m) (f : (Hom x y).Carrier n),
    (Hom x z).d (comp g f) =
      (Hom x z).add
        ((Int.add_right_comm m 1 n) ▸ comp ((Hom y z).d g) f)
        ((Int.add_assoc m n 1).symm ▸
          (Hom x z).smul (signUnit R m) (comp g ((Hom x y).d f)))

structure DGFunctor {R : CommRingData} (C D : DGCategory R) where
  obj : C.Ob → D.Ob
  map : ∀ (x y : C.Ob), CochainMap (C.Hom x y) (D.Hom (obj x) (obj y))
  map_id : ∀ (x : C.Ob), (map x x).fn (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Ob} {m n : Int}
    (g : (C.Hom y z).Carrier m) (f : (C.Hom x y).Carrier n),
    (map x z).fn (C.comp g f) = D.comp ((map y z).fn g) ((map x y).fn f)

def dgFunctorComp {R : CommRingData} {A B C : DGCategory R}
    (G : DGFunctor B C) (F : DGFunctor A B) : DGFunctor A C where
  obj x := G.obj (F.obj x)
  map x y := {
    fn f := (G.map (F.obj x) (F.obj y)).fn ((F.map x y).fn f)
    map_add a b := by rw [(F.map x y).map_add, (G.map (F.obj x) (F.obj y)).map_add]
    map_smul r a := by rw [(F.map x y).map_smul, (G.map (F.obj x) (F.obj y)).map_smul]
    map_d a := by rw [(F.map x y).map_d, (G.map (F.obj x) (F.obj y)).map_d]
  }
  map_id x := by simp [F.map_id, G.map_id]
  map_comp g f := by simp [F.map_comp, G.map_comp]

def IsQuasiFullyFaithful {R : CommRingData} {C D : DGCategory R}
    (F : DGFunctor C D) : Prop :=
  ∀ (x y : C.Ob), IsQuasiIso (F.map x y)

def IsQuasiEquiv {R : CommRingData} {C D : DGCategory R}
    (F : DGFunctor C D) : Prop :=
  IsQuasiFullyFaithful F ∧
  ∀ (y : D.Ob), ∃ (x : C.Ob)
    (u : (D.Hom (F.obj x) y).Carrier 0) (v : (D.Hom y (F.obj x)).Carrier 0),
    (D.Hom (F.obj x) y).d u = (D.Hom (F.obj x) y).zero (0 + 1) ∧
    (D.Hom y (F.obj x)).d v = (D.Hom y (F.obj x)).zero (0 + 1) ∧
    IsCoboundary (D.Hom y y)
      ((D.Hom y y).add ((Int.add_zero 0) ▸ D.comp u v) ((D.Hom y y).neg (D.id y))) ∧
    IsCoboundary (D.Hom (F.obj x) (F.obj x))
      ((D.Hom (F.obj x) (F.obj x)).add ((Int.add_zero 0) ▸ D.comp v u)
        ((D.Hom (F.obj x) (F.obj x)).neg (D.id (F.obj x))))

structure DGModule {R : CommRingData} (C : DGCategory R) where
  val : C.Ob → CochainComplex R
  act : ∀ {x y : C.Ob} {m n : Int},
    (val y).Carrier m → (C.Hom x y).Carrier n → (val x).Carrier (m + n)
  act_id : ∀ {x : C.Ob} {m : Int} (v : (val x).Carrier m),
    (Int.add_zero m) ▸ act v (C.id x) = v
  act_comp : ∀ {x y z : C.Ob} {k m n : Int}
    (v : (val z).Carrier k) (g : (C.Hom y z).Carrier m) (f : (C.Hom x y).Carrier n),
    (Int.add_assoc k m n) ▸ act (act v g) f = act v (C.comp g f)
  act_add_left : ∀ {x y : C.Ob} {m n : Int}
    (v₁ v₂ : (val y).Carrier m) (f : (C.Hom x y).Carrier n),
    act ((val y).add v₁ v₂) f = (val x).add (act v₁ f) (act v₂ f)
  act_add_right : ∀ {x y : C.Ob} {m n : Int}
    (v : (val y).Carrier m) (f₁ f₂ : (C.Hom x y).Carrier n),
    act v ((C.Hom x y).add f₁ f₂) = (val x).add (act v f₁) (act v f₂)
  act_smul_left : ∀ {x y : C.Ob} {m n : Int}
    (r : R.Carrier) (v : (val y).Carrier m) (f : (C.Hom x y).Carrier n),
    act ((val y).smul r v) f = (val x).smul r (act v f)
  act_smul_right : ∀ {x y : C.Ob} {m n : Int}
    (r : R.Carrier) (v : (val y).Carrier m) (f : (C.Hom x y).Carrier n),
    act v ((C.Hom x y).smul r f) = (val x).smul r (act v f)
  act_leibniz : ∀ {x y : C.Ob} {m n : Int}
    (v : (val y).Carrier m) (f : (C.Hom x y).Carrier n),
    (val x).d (act v f) =
      (val x).add
        ((Int.add_right_comm m 1 n) ▸ act ((val y).d v) f)
        ((Int.add_assoc m n 1).symm ▸
          (val x).smul (signUnit R m) (act v ((C.Hom x y).d f)))

def restrictMod {R : CommRingData} {C D : DGCategory R}
    (F : DGFunctor C D) (M : DGModule D) : DGModule C where
  val x := M.val (F.obj x)
  act v f := M.act v ((F.map _ _).fn f)
  act_id v := by rw [F.map_id]; exact M.act_id v
  act_comp v g f := by rw [F.map_comp]; exact M.act_comp v _ _
  act_add_left v₁ v₂ f := M.act_add_left v₁ v₂ _
  act_add_right v f₁ f₂ := by rw [(F.map _ _).map_add]; exact M.act_add_right v _ _
  act_smul_left r v f := M.act_smul_left r v _
  act_smul_right r v f := by rw [(F.map _ _).map_smul]; exact M.act_smul_right r v _
  act_leibniz v f := by rw [(F.map _ _).map_d]; exact M.act_leibniz v _

def IsMoritaEquiv {R : CommRingData} {C D : DGCategory R}
    (F : DGFunctor C D) : Prop :=
  IsQuasiFullyFaithful F ∧
  ∀ (M : DGModule D),
    (∀ x : C.Ob, IsAcyclic ((restrictMod F M).val x)) →
    ∀ y : D.Ob, IsAcyclic (M.val y)

/-! ## Section 4: Shifts, Cones, Retracts, Full Exceptional Collections, and Directedness -/

structure ShiftData {R : CommRingData} (E : DGCategory R) (Y Z : E.Ob) (k : Int) where
  fwd : (E.Hom Y Z).Carrier (-k)
  bwd : (E.Hom Z Y).Carrier k
  d_fwd : (E.Hom Y Z).d fwd = (E.Hom Y Z).zero (-k + 1)
  d_bwd : (E.Hom Z Y).d bwd = (E.Hom Z Y).zero (k + 1)
  fwd_bwd : (Int.add_left_neg k) ▸ E.comp fwd bwd = E.id Z
  bwd_fwd : (Int.add_right_neg k) ▸ E.comp bwd fwd = E.id Y

structure ConeData {R : CommRingData} (E : DGCategory R) (Y Z W : E.Ob)
    (f : (E.Hom Y Z).Carrier 0) where
  i : (E.Hom Z W).Carrier 0
  p : (E.Hom W Y).Carrier 1
  s : (E.Hom Y W).Carrier (-1)
  j : (E.Hom W Z).Carrier 0
  j_i : (Int.add_zero 0) ▸ E.comp j i = E.id Z
  p_s : (Int.add_right_neg 1) ▸ E.comp p s = E.id Y
  p_i : E.comp p i = (E.Hom Z Y).zero (1 + 0)
  j_s : E.comp j s = (E.Hom Y Z).zero (0 + -1)
  decomp : (E.Hom W W).add
      ((Int.add_zero 0) ▸ E.comp i j)
      ((Int.add_left_neg 1) ▸ E.comp s p) = E.id W
  d_i : (E.Hom Z W).d i = (E.Hom Z W).zero (0 + 1)
  d_p : (E.Hom W Y).d p = (E.Hom W Y).zero (1 + 1)
  d_j : (E.Hom W Z).d j = (E.Hom W Z).neg (E.comp f p)
  d_s : (E.Hom Y W).d s = (by decide : (0 : Int) + 0 = -1 + 1) ▸ E.comp i f

structure RetractData {R : CommRingData} (E : DGCategory R) (Y Z : E.Ob) where
  r : (E.Hom Y Z).Carrier 0
  s : (E.Hom Z Y).Carrier 0
  d_r : (E.Hom Y Z).d r = (E.Hom Y Z).zero (0 + 1)
  d_s : (E.Hom Z Y).d s = (E.Hom Z Y).zero (0 + 1)
  r_s : (Int.add_zero 0) ▸ E.comp r s = E.id Z

inductive InTriangulatedHull {R : CommRingData} (E : DGCategory R) {n : Nat}
    (X : Fin n → E.Ob) : E.Ob → Prop where
  | base (i : Fin n) : InTriangulatedHull E X (X i)
  | shift (Y Z : E.Ob) (k : Int) :
      ShiftData E Y Z k → InTriangulatedHull E X Y → InTriangulatedHull E X Z
  | cone (Y Z W : E.Ob) (f : (E.Hom Y Z).Carrier 0) :
      (E.Hom Y Z).d f = (E.Hom Y Z).zero (0 + 1) →
      ConeData E Y Z W f →
      InTriangulatedHull E X Y → InTriangulatedHull E X Z → InTriangulatedHull E X W
  | retract (Y Z : E.Ob) :
      RetractData E Y Z → InTriangulatedHull E X Y → InTriangulatedHull E X Z

def IsFullCollection {R : CommRingData} (E : DGCategory R) {n : Nat}
    (X : Fin n → E.Ob) : Prop :=
  ∀ Y : E.Ob, InTriangulatedHull E X Y

def scalarToCohom {R : CommRingData} (E : DGCategory R) (x : E.Ob)
    (r : R.Carrier) : Cohom (E.Hom x x) 0 :=
  Quot.mk (CohomRel (E.Hom x x) 0) ⟨(E.Hom x x).smul r (E.id x), by
    rw [(E.Hom x x).d_smul, E.d_id]
    have h1 := (E.Hom x x).smul_add r ((E.Hom x x).zero (0 + 1)) ((E.Hom x x).zero (0 + 1))
    rw [(E.Hom x x).zero_add] at h1
    have h2 := congrArg ((E.Hom x x).add
      ((E.Hom x x).neg ((E.Hom x x).smul r ((E.Hom x x).zero (0 + 1))))) h1
    rw [(E.Hom x x).add_left_neg, ← (E.Hom x x).add_assoc,
      (E.Hom x x).add_left_neg, (E.Hom x x).zero_add] at h2
    exact h2.symm⟩

def IsExceptionalCollection {R : CommRingData} (E : DGCategory R) {n : Nat}
    (X : Fin n → E.Ob) : Prop :=
  (∀ (i j : Fin n), j.val < i.val → IsAcyclic (E.Hom (X i) (X j))) ∧
  (∀ (i : Fin n), IsBijective (scalarToCohom E (X i))) ∧
  (∀ (i : Fin n) (k : Int), k ≠ 0 →
    ∀ (f : (E.Hom (X i) (X i)).Carrier k),
      (E.Hom (X i) (X i)).d f = (E.Hom (X i) (X i)).zero (k + 1) →
      IsCoboundary (E.Hom (X i) (X i)) f)

def IsStrictlyDirected {R : CommRingData} {n : Nat} (C : DGCategory R)
    (hOb : C.Ob = Fin n) : Prop :=
  (∀ (i j : Fin n), j.val < i.val →
    ∀ (k : Int) (f : (C.Hom (hOb ▸ i) (hOb ▸ j)).Carrier k),
      f = (C.Hom (hOb ▸ i) (hOb ▸ j)).zero k) ∧
  (∀ (i : Fin n) (k : Int), k ≠ 0 →
    ∀ (f : (C.Hom (hOb ▸ i) (hOb ▸ i)).Carrier k),
      f = (C.Hom (hOb ▸ i) (hOb ▸ i)).zero k) ∧
  (∀ (i : Fin n),
    IsBijective (fun r : R.Carrier =>
      (C.Hom (hOb ▸ i) (hOb ▸ i)).smul r (C.id (hOb ▸ i))))

/-! ## Section 5: Strictly Directed Finite-Dimensional Minimal DG Categories & Bar-Cobar -/

structure DirectedMinCat (R : CommRingData) (n : Nat) where
  Gen : Fin n → Fin n → Type
  genDecEq : ∀ i j, DecidableEq (Gen i j)
  genList : ∀ i j, List (Gen i j)
  mem_genList : ∀ {i j} (g : Gen i j), g ∈ genList i j
  nodup_genList : ∀ i j, (genList i j).Nodup
  genDeg : ∀ {i j}, Gen i j → Int
  compCoeff : ∀ {i k j : Fin n}, Gen i k → Gen k j → Gen i j → R.Carrier
  compCoeff_deg : ∀ {i k j : Fin n} (g₁ : Gen i k) (g₂ : Gen k j) (h : Gen i j),
    genDeg h ≠ genDeg g₁ + genDeg g₂ → compCoeff g₁ g₂ h = R.zero
  compCoeff_assoc : ∀ {i k l j : Fin n}
    (g₁ : Gen i k) (g₂ : Gen k l) (g₃ : Gen l j) (h : Gen i j),
    sumList R (genList i l) (fun u => R.mul (compCoeff g₁ g₂ u) (compCoeff u g₃ h)) =
    sumList R (genList k j) (fun v => R.mul (compCoeff g₂ g₃ v) (compCoeff g₁ v h))

structure MinCatHom {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) (d : Int) where
  scalar : i = j → d = 0 → R.Carrier
  coeff : i.val < j.val → M.Gen i j → R.Carrier
  deg_ok : ∀ (hij : i.val < j.val) (g : M.Gen i j), M.genDeg g ≠ d → coeff hij g = R.zero

def IsMinimalRealization {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (Mdg : DGCategory R) (hOb : Mdg.Ob = Fin n)
    (hHom : ∀ i j d, (Mdg.Hom (hOb ▸ i) (hOb ▸ j)).Carrier d = MinCatHom M i j d) : Prop :=
  (∀ i j d (f : (Mdg.Hom (hOb ▸ i) (hOb ▸ j)).Carrier d),
    (Mdg.Hom (hOb ▸ i) (hOb ▸ j)).d f = (Mdg.Hom (hOb ▸ i) (hOb ▸ j)).zero (d + 1)) ∧
  (∀ (i k j : Fin n) (hik : i.val < k.val) (hkj : k.val < j.val)
      (g₁ : M.Gen i k) (g₂ : M.Gen k j) (h : M.Gen i j),
    let f₁ : MinCatHom M i k (M.genDeg g₁) :=
      { scalar := fun heq _ => absurd (congrArg Fin.val heq) (Nat.ne_of_lt hik)
        coeff := fun _ u =>
          match M.genDecEq i k u g₁ with
          | isTrue _ => R.one
          | isFalse _ => R.zero
        deg_ok := fun _ u hu => by
          cases M.genDecEq i k u g₁ with
          | isTrue heq => subst heq; exact absurd rfl hu
          | isFalse _ => rfl }
    let f₂ : MinCatHom M k j (M.genDeg g₂) :=
      { scalar := fun heq _ => absurd (congrArg Fin.val heq) (Nat.ne_of_lt hkj)
        coeff := fun _ u =>
          match M.genDecEq k j u g₂ with
          | isTrue _ => R.one
          | isFalse _ => R.zero
        deg_ok := fun _ u hu => by
          cases M.genDecEq k j u g₂ with
          | isTrue heq => subst heq; exact absurd rfl hu
          | isFalse _ => rfl }
    let prod : MinCatHom M i j (M.genDeg g₂ + M.genDeg g₁) :=
      (hHom i j (M.genDeg g₂ + M.genDeg g₁)) ▸
        Mdg.comp ((hHom k j (M.genDeg g₂)).symm ▸ f₂) ((hHom i k (M.genDeg g₁)).symm ▸ f₁)
    prod.coeff (Nat.lt_trans hik hkj) h = M.compCoeff g₁ g₂ h)

inductive BarCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    Fin n → Fin n → Type where
  | single {i j : Fin n} (hij : i.val < j.val) (g : M.Gen i j) : BarCell M i j
  | cons {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
      (rest : BarCell M k j) : BarCell M i j

def BarCell.barLen {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → BarCell M i j → Nat
  | _, _, .single _ _ => 1
  | _, _, .cons _ _ rest => 1 + rest.barLen

def BarCell.deg {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → BarCell M i j → Int
  | _, _, .single _ g => M.genDeg g
  | _, _, .cons _ g rest => (M.genDeg g - 1) + rest.deg

def BarCell.weight {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} (c : BarCell M i j) : Nat × Nat :=
  (j.val - i.val, c.barLen)

def weightLt (w₁ w₂ : Nat × Nat) : Prop :=
  w₁.1 < w₂.1 ∨ (w₁.1 = w₂.1 ∧ w₁.2 < w₂.2)

inductive CellPath {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    Fin n → Fin n → Type where
  | nil (i : Fin n) : CellPath M i i
  | cons {i k j : Fin n} (c : BarCell M i k) (rest : CellPath M k j) : CellPath M i j

def CellPath.deg {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → CellPath M i j → Int
  | _, _, .nil _ => 0
  | _, _, .cons c rest => c.deg + rest.deg

def CellPath.allCellsBelow {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    (w : Nat × Nat) : {i j : Fin n} → CellPath M i j → Prop
  | _, _, .nil _ => True
  | _, _, .cons c rest => weightLt c.weight w ∧ rest.allCellsBelow w

def decEqBarCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {a b : Fin n} → (x y : BarCell M a b) → Decidable (x = y)
  | a, b, .single _ g₁, .single _ g₂ =>
    letI := M.genDecEq a b
    if h : g₁ = g₂ then isTrue (by subst h; rfl)
    else isFalse (fun heq => by cases heq; exact h rfl)
  | _, _, .single _ _, .cons _ _ _ => isFalse (fun h => by cases h)
  | _, _, .cons _ _ _, .single _ _ => isFalse (fun h => by cases h)
  | a, _, @BarCell.cons _ _ _ _ k₁ _ _ g₁ r₁, @BarCell.cons _ _ _ _ k₂ _ _ g₂ r₂ =>
    if hk : k₁ = k₂ then by
      subst hk
      cases M.genDecEq a k₁ g₁ g₂ with
      | isTrue hg =>
        subst hg
        cases decEqBarCell M r₁ r₂ with
        | isTrue hr => exact isTrue (by subst hr; rfl)
        | isFalse hr => exact isFalse (fun heq => by cases heq; exact hr rfl)
      | isFalse hg => exact isFalse (fun heq => by cases heq; exact hg rfl)
    else isFalse (fun heq => by cases heq; exact hk rfl)

def decEqCellPath {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {a b : Fin n} → (x y : CellPath M a b) → Decidable (x = y)
  | _, _, .nil _, .nil _ => isTrue rfl
  | _, _, .nil _, .cons _ _ => isFalse (fun h => by cases h)
  | _, _, .cons _ _, .nil _ => isFalse (fun h => by cases h)
  | _, _, @CellPath.cons _ _ _ _ k₁ _ c₁ r₁, @CellPath.cons _ _ _ _ k₂ _ c₂ r₂ =>
    if hk : k₁ = k₂ then by
      subst hk
      cases decEqBarCell M c₁ c₂ with
      | isTrue hc =>
        subst hc
        cases decEqCellPath M r₁ r₂ with
        | isTrue hr => exact isTrue (by subst hr; rfl)
        | isFalse hr => exact isFalse (fun heq => by cases heq; exact hr rfl)
      | isFalse hc => exact isFalse (fun heq => by cases heq; exact hc rfl)
    else isFalse (fun heq => by cases heq; exact hk rfl)

structure BarCobarHom {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) (d : Int) where
  coeff : CellPath M i j → R.Carrier
  deg_ok : ∀ p, p.deg ≠ d → coeff p = R.zero

def IsFiniteCellBarCobar {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (B : DGCategory R) (hOb : B.Ob = Fin n)
    (hHom : ∀ i j d, (B.Hom (hOb ▸ i) (hOb ▸ j)).Carrier d = BarCobarHom M i j d) : Prop :=
  (∃ (cells : List (Σ (i : Fin n) (j : Fin n), BarCell M i j)),
    ∀ (i j : Fin n) (c : BarCell M i j), ⟨i, j, c⟩ ∈ cells) ∧
  (∀ (i j : Fin n) (c : BarCell M i j) (p : CellPath M i j),
    let cPath : CellPath M i j := CellPath.cons c (CellPath.nil j)
    let cHom : BarCobarHom M i j c.deg :=
      { coeff := fun q =>
          match decEqCellPath M q cPath with
          | isTrue _ => R.one
          | isFalse _ => R.zero
        deg_ok := fun q hq => by
          cases decEqCellPath M q cPath with
          | isTrue heq =>
            subst heq
            exact absurd (Int.add_zero c.deg) hq
          | isFalse _ => rfl }
    let dc : BarCobarHom M i j (c.deg + 1) :=
      (hHom i j (c.deg + 1)) ▸
        (B.Hom (hOb ▸ i) (hOb ▸ j)).d ((hHom i j c.deg).symm ▸ cHom)
    dc.coeff p ≠ R.zero → p.allCellsBelow c.weight)

/-! ## Section 6: Concrete 3-Object A_3 Minimal Model -/

inductive A3Gen : Fin 3 → Fin 3 → Type where
  | mk {i j : Fin 3} (h : i.val < j.val) : A3Gen i j

def a3GenDecEq (i j : Fin 3) : DecidableEq (A3Gen i j)
  | .mk _, .mk _ => isTrue rfl

def a3GenList (i j : Fin 3) : List (A3Gen i j) :=
  if h : i.val < j.val then [A3Gen.mk h] else []

def a3MinCat : DirectedMinCat intRing 3 where
  Gen := A3Gen
  genDecEq := a3GenDecEq
  genList := a3GenList
  mem_genList := by
    intro i j g
    cases g with
    | mk h =>
      unfold a3GenList
      rw [dif_pos h]
      exact List.Mem.head _
  nodup_genList := by
    intro i j
    unfold a3GenList
    split
    · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    · exact List.Pairwise.nil
  genDeg _ := 0
  compCoeff _ _ _ := intRing.one
  compCoeff_deg _ _ _ h := absurd rfl h
  compCoeff_assoc := by
    intro i k l j g₁ g₂ g₃ _
    cases g₁ with
    | mk hik =>
      cases g₂ with
      | mk hkl =>
        cases g₃ with
        | mk hlj =>
          have h2 : i.val + 2 ≤ l.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hik hkl)
          have h3 : i.val + 3 ≤ j.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h2 hlj)
          exact absurd (Nat.lt_of_le_of_lt h3 j.isLt) (Nat.not_lt.mpr (Nat.le_add_left 3 i.val))

/-! ## Section 7: Main Theorem -/

/--
**Main Theorem (mo-417652)**:
1. **Strictification & Morita equivalence from a full exceptional collection**:
   For any commutative ring `R`, any DG category `E` over `R`, and any full
   exceptional collection `X : Fin n → E.Ob`, there exists a strictly directed
   DG category `E'` on `Fin n` and a Morita equivalence `ι : E' → E`.
2. **Finite cell bar-cobar DG category**:
   For any strictly directed finite-dimensional minimal DG category `M` on `Fin n`
   over `R`, there exists its strictly directed minimal DG realization `Mdg`,
   a strictly directed finite cell bar-cobar DG category `B = ΩB(M)` (with finite
   bar-cell basis and strict lexicographic cell filtration by `(span, barLen)`),
   and a quasi-equivalence (and Morita equivalence) `ε : B → Mdg`.
3. **End-to-end Morita equivalence to a finite cell directed DG category**:
   Composing a Morita equivalence `ι : E' → E` with quasi-equivalences
   `q : Mdg → E'` and `ε : B → Mdg` produces a direct Morita equivalence `B → E`.
4. **Concrete non-degenerate witness over `ℤ`**:
   There exists a concrete 4-object DG category `E_ex` over `ℤ` with a full
   exceptional collection `X : Fin 3 → E_ex.Ob` (the 4th object not among
   `X 0, X 1, X 2`, realized as a mapping cone) and a direct Morita equivalence
   from the finite cell bar-cobar DG category `B = ΩB(a3MinCat)` to `E_ex`, such
   that `B` has a length-2 bar cell `c` with genuinely non-zero differential.
-/
theorem main :
    (∀ (R : CommRingData) (n : Nat) (E : DGCategory R) (X : Fin n → E.Ob),
      IsExceptionalCollection E X →
      IsFullCollection E X →
      ∃ (E' : DGCategory R) (hOb : E'.Ob = Fin n) (ι : DGFunctor E' E),
        IsStrictlyDirected E' hOb ∧ IsMoritaEquiv ι) ∧
    (∀ (R : CommRingData) (n : Nat) (M : DirectedMinCat R n),
      ∃ (Mdg B : DGCategory R) (hObM : Mdg.Ob = Fin n) (hObB : B.Ob = Fin n)
        (hHomM : ∀ i j d, (Mdg.Hom (hObM ▸ i) (hObM ▸ j)).Carrier d = MinCatHom M i j d)
        (hHomB : ∀ i j d, (B.Hom (hObB ▸ i) (hObB ▸ j)).Carrier d = BarCobarHom M i j d)
        (ε : DGFunctor B Mdg),
        IsStrictlyDirected Mdg hObM ∧
        IsMinimalRealization M Mdg hObM hHomM ∧
        IsStrictlyDirected B hObB ∧
        IsFiniteCellBarCobar M B hObB hHomB ∧
        IsQuasiEquiv ε ∧
        IsMoritaEquiv ε) ∧
    (∀ (R : CommRingData) (B Mdg E' E : DGCategory R)
        (ε : DGFunctor B Mdg) (q : DGFunctor Mdg E') (ι : DGFunctor E' E),
      IsQuasiEquiv ε →
      IsQuasiEquiv q →
      IsMoritaEquiv ι →
      IsMoritaEquiv (dgFunctorComp ι (dgFunctorComp q ε))) ∧
    (∃ (E_ex B : DGCategory intRing)
       (X : Fin 3 → E_ex.Ob)
       (hObB : B.Ob = Fin 3)
       (hHomB : ∀ i j d, (B.Hom (hObB ▸ i) (hObB ▸ j)).Carrier d = BarCobarHom a3MinCat i j d)
       (Φ : DGFunctor B E_ex)
       (c : BarCell a3MinCat ⟨0, by decide⟩ ⟨2, by decide⟩)
       (p : CellPath a3MinCat ⟨0, by decide⟩ ⟨2, by decide⟩),
      IsExceptionalCollection E_ex X ∧
      IsFullCollection E_ex X ∧
      (∃ (Y : E_ex.Ob), ∀ i : Fin 3, Y ≠ X i) ∧
      IsStrictlyDirected B hObB ∧
      IsFiniteCellBarCobar a3MinCat B hObB hHomB ∧
      IsMoritaEquiv Φ ∧
      c.barLen = 2 ∧
      (∃ (x : (B.Hom (hObB ▸ ⟨0, by decide⟩) (hObB ▸ ⟨2, by decide⟩)).Carrier c.deg),
        ((hHomB ⟨0, by decide⟩ ⟨2, by decide⟩ (c.deg + 1)) ▸
          (B.Hom (hObB ▸ ⟨0, by decide⟩) (hObB ▸ ⟨2, by decide⟩)).d x).coeff p ≠ intRing.zero)) := by
  sorry

end OMA.S_mo_417652
