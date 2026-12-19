import OMAStatements.S_mo_366771
import Mathlib

/-!
Two nonisomorphic kernels.

A group invariant counts pairs of mod-two characters extending a fixed
pair to a homomorphism into a five-coordinate unitriangular group.
We use a concrete threshold to avoid computing either count in full.
Characters and lifts on the kernels are represented by normalized
edge labels on the two 32-vertex quotient graphs.

On the plus side we give an injective eleven-parameter family of lifts.
On the minus side we eliminate edge coordinates by explicit binary row
operations and bound the number of possible pairs by eliminating columns.
All tables are witnesses checked against the presentations below.
-/

namespace Braid

/-- Multiplicative notation for the group of order two. -/
def F := Bool

instance : DecidableEq F := inferInstanceAs (DecidableEq Bool)
instance : Fintype F := inferInstanceAs (Fintype Bool)

instance : CommGroup F where
  one := false
  mul := Bool.xor
  inv := id
  one_mul := Bool.false_xor
  mul_one := Bool.xor_false
  mul_assoc := Bool.xor_assoc
  mul_comm := Bool.xor_comm
  inv_mul_cancel := Bool.xor_self

@[simp] theorem F.inv_eq (a : F) : a⁻¹ = a := rfl
@[simp] theorem F.mul_self (a : F) : a * a = 1 := Bool.xor_self a

/-- Multiplication of bits, as opposed to the group operation XOR. -/
def F.bit (a b : F) : F := (a && b)

@[simp] theorem F.bit_one (a : F) : F.bit a 1 = 1 := by cases a <;> rfl
@[simp] theorem F.one_bit (a : F) : F.bit 1 a = 1 := by cases a <;> rfl
theorem F.bit_mul (a b c : F) :
    F.bit a (b * c) = F.bit a b * F.bit a c := Bool.and_xor_distrib_left a b c
theorem F.mul_bit (a b c : F) :
    F.bit (a * b) c = F.bit a c * F.bit b c := Bool.and_xor_distrib_right a b c

/-- Central extension with cocycle given by the dot product on pairs of bits. -/
structure U where
  x : F
  y : F
  u : F
  v : F
  z : F
  deriving DecidableEq

namespace U

theorem eq_of_coords {a b : U} (hx : a.x = b.x) (hy : a.y = b.y) (hu : a.u = b.u)
    (hv : a.v = b.v) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

instance : One U := ⟨⟨1, 1, 1, 1, 1⟩⟩
instance : Mul U := ⟨fun a b =>
  ⟨a.x * b.x, a.y * b.y, a.u * b.u, a.v * b.v,
    a.z * b.z * (F.bit a.x b.u * F.bit a.y b.v)⟩⟩
instance : Inv U := ⟨fun a =>
  ⟨a.x, a.y, a.u, a.v, a.z * (F.bit a.x a.u * F.bit a.y a.v)⟩⟩

@[simp] theorem one_x : (1 : U).x = 1 := rfl
@[simp] theorem one_y : (1 : U).y = 1 := rfl
@[simp] theorem one_u : (1 : U).u = 1 := rfl
@[simp] theorem one_v : (1 : U).v = 1 := rfl
@[simp] theorem one_z : (1 : U).z = 1 := rfl

@[simp] theorem mul_x (a b : U) : (a * b).x = a.x * b.x := rfl
@[simp] theorem mul_y (a b : U) : (a * b).y = a.y * b.y := rfl
@[simp] theorem mul_u (a b : U) : (a * b).u = a.u * b.u := rfl
@[simp] theorem mul_v (a b : U) : (a * b).v = a.v * b.v := rfl
@[simp] theorem mul_z (a b : U) :
    (a * b).z = a.z * b.z * (F.bit a.x b.u * F.bit a.y b.v) := rfl

@[simp] theorem inv_x (a : U) : a⁻¹.x = a.x := rfl
@[simp] theorem inv_y (a : U) : a⁻¹.y = a.y := rfl
@[simp] theorem inv_u (a : U) : a⁻¹.u = a.u := rfl
@[simp] theorem inv_v (a : U) : a⁻¹.v = a.v := rfl
@[simp] theorem inv_z (a : U) : a⁻¹.z = a.z * (F.bit a.x a.u * F.bit a.y a.v) := rfl

instance : Group U where
  one_mul a := by apply U.eq_of_coords <;> simp
  mul_one a := by apply U.eq_of_coords <;> simp
  mul_assoc a b c := by
    apply U.eq_of_coords <;> simp only [mul_x, mul_y, mul_u, mul_v, mul_z, F.bit_mul, F.mul_bit] <;> ac_rfl
  inv_mul_cancel a := by
    apply U.eq_of_coords <;> simp
    rw [mul_right_comm a.z, F.mul_self, one_mul, F.mul_self]

def X : U →* F := ⟨⟨x, rfl⟩, mul_x⟩
def Y : U →* F := ⟨⟨y, rfl⟩, mul_y⟩
def A : U →* F := ⟨⟨u, rfl⟩, mul_u⟩
def B : U →* F := ⟨⟨v, rfl⟩, mul_v⟩

end U

variable {K H : Type*} [Group K] [Group H]

/-- The four characters lift through the central extension. -/
def Lift (x y u v : K →* F) : Prop :=
  ∃ f : K →* U, ∀ a, (f a).x = x a ∧ (f a).y = y a ∧ (f a).u = u a ∧ (f a).v = v a

def Good (x y : K →* F) : Prop :=
  x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ Lift x 1 x 1 ∧ Lift y 1 y 1 ∧ Lift x 1 y 1

/-- A distinguished pair admitting at least 2048 distinct soluble pairs. -/
def Invariant (G : Type*) [Group G] : Prop :=
  ∃ x y : G →* F, Good x y ∧
    ∃ p : Fin 2048 → (G →* F) × (G →* F),
      Function.Injective p ∧ ∀ i, Lift x y (p i).1 (p i).2

theorem Lift.comp {x y u v : K →* F} (h : Lift x y u v) (e : H →* K) :
    Lift (x.comp e) (y.comp e) (u.comp e) (v.comp e) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.comp e, fun a => hf (e a)⟩

theorem char_injective (e : H ≃* K) :
    Function.Injective (fun x : K →* F => x.comp e.toMonoidHom) := by
  intro x y h
  ext a
  obtain ⟨b, rfl⟩ := e.surjective a
  exact DFunLike.congr_fun h b

theorem Good.comp {x y : K →* F} (h : Good x y) (e : H ≃* K) :
    Good (x.comp e.toMonoidHom) (y.comp e.toMonoidHom) := by
  obtain ⟨hx, hy, hxy, hxx, hyy, hxy'⟩ := h
  exact ⟨(char_injective e).ne hx, (char_injective e).ne hy, (char_injective e).ne hxy,
    hxx.comp e.toMonoidHom, hyy.comp e.toMonoidHom, hxy'.comp e.toMonoidHom⟩

theorem Invariant.transfer (e : K ≃* H) (h : Invariant K) : Invariant H := by
  obtain ⟨x, y, hg, p, hp, hl⟩ := h
  let f := e.symm.toMonoidHom
  refine ⟨x.comp f, y.comp f, hg.comp e.symm, fun i => ((p i).1.comp f, (p i).2.comp f),
    ?_, fun i => (hl i).comp f⟩
  intro i j hij
  exact hp (Prod.ext (char_injective e.symm (congrArg Prod.fst hij))
    (char_injective e.symm (congrArg Prod.snd hij)))

end Braid

namespace Braid

open OMA.S_mo_366771

/-- Normal coordinates in the order r₁, t₁, r₂, t₂, z. -/
def Q (_m : Bool) := Bool × Bool × Bool × Bool × Bool

instance (m : Bool) : DecidableEq (Q m) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × Bool × Bool))

instance (m : Bool) : Fintype (Q m) :=
  inferInstanceAs (Fintype (Bool × Bool × Bool × Bool × Bool))

def twist (m : Bool) (x y : Q m) : Bool :=
  (x.2.1 && y.1) ^^ (x.2.2.2.1 && y.2.2.1) ^^
    (m && ((x.2.2.1 && y.2.2.1) ^^ (x.2.2.2.1 && y.2.2.2.1)))

def qMul (m : Bool) (x y : Q m) : Q m :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2.1 ^^ y.2.2.2.1,
    x.2.2.2.2 ^^ y.2.2.2.2 ^^ twist m x y)

def qOne (m : Bool) : Q m := (false, false, false, false, false)

def qInv (m : Bool) (x : Q m) : Q m :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2 ^^ twist m x x)

private lemma qAssoc (m : Bool) (x y z : Q m) :
    qMul m (qMul m x y) z = qMul m x (qMul m y z) := by
  let _ : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  simp only [twist, qMul, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
    Bool.xor_assoc]
  ac_rfl

instance (m : Bool) : Group (Q m) where
  mul := qMul m
  one := qOne m
  inv := qInv m
  mul_assoc := qAssoc m
  one_mul x := by
    change qMul m (qOne m) x = x
    simp [qMul, qOne, twist]
    rfl
  mul_one x := by
    change qMul m x (qOne m) = x
    simp [qMul, qOne, twist]
    rfl
  inv_mul_cancel x := by
    change qMul m (qInv m x) x = qOne m
    have h (u v : Bool) : (u ^^ v ^^ u ^^ v) = false := by cases u <;> cases v <;> rfl
    simp only [qMul, qInv, qOne, Bool.xor_self]
    exact congrArg (fun w => (false, false, false, false, w)) (h x.2.2.2.2 (twist m x x))

/-- Images of the nine source generators in normal coordinates. -/
def img (m : Bool) : Fin 9 → Q m :=
  ![(false,false,false,true,false), (false,true,false,false,false),
    (false,true,true,false,false), (true,false,false,false,false),
    (true,false,false,true,false), (false,false,true,false,false),
    (false,true,false,false,false), (false,false,false,true,false),
    (false,false,false,false,true)]

private def qBasis (m : Bool) : Fin 5 → Q m :=
  ![(true,false,false,false,false), (false,true,false,false,false),
    (false,false,true,false,false), (false,false,false,true,false),
    (false,false,false,false,true)]

private lemma qRelations (m : Bool) :
    ∀ r ∈ targetRelations m, FreeGroup.lift (qBasis m) r = 1 := by
  cases m <;>
    simp only [targetRelations, Set.mem_ofPred_eq, List.forall_mem_cons,
      OMA.S_mo_366771.commutator, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, ↓reduceIte, map_one,
      Bool.false_eq_true] <;>
    decide

private noncomputable def qMap (m : Bool) :
    PresentedGroup (targetRelations m) →* Q m := PresentedGroup.toGroup (qRelations m)

private lemma qMap_gen (m : Bool) (i : Fin 5) :
    qMap m (PresentedGroup.of i) = qBasis m i := PresentedGroup.toGroup.of (qRelations m)

private def qBit {G : Type} [Group G] (g : G) (a : Bool) : G := if a then g else 1

private noncomputable def qNormal (m : Bool) (v : Q m) : PresentedGroup (targetRelations m) :=
  qBit (PresentedGroup.of 0) v.1 * qBit (PresentedGroup.of 1) v.2.1 *
  qBit (PresentedGroup.of 2) v.2.2.1 * qBit (PresentedGroup.of 3) v.2.2.2.1 *
  qBit (PresentedGroup.of 4) v.2.2.2.2

private lemma qMap_normal (m : Bool) (v : Q m) : qMap m (qNormal m v) = v := by
  rcases v with ⟨a,b,c,d,e⟩
  simp only [qNormal, qBit, map_mul, apply_ite (qMap m), qMap_gen, map_one]
  cases m <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

section
variable {G : Type} [Group G] {a b z : G}

private lemma bitMove (h : a*b = b*a) (p : G) (u : Bool) :
    p * qBit a u * b = p * b * qBit a u := by
  cases u <;> simp [qBit, mul_assoc, h]

private lemma bitSwap (h : b*a = a*b) (p : G) (u v : Bool) :
    p * qBit a u * qBit b v = p * qBit b v * qBit a u := by
  cases u <;> cases v <;> simp [qBit, mul_assoc, h]

private lemma bitTwist (h : b*a = a*b*z) (p : G) (u : Bool) :
    p * qBit b u * a = p * a * qBit b u * qBit z u := by
  cases u <;> simp [qBit, mul_assoc, h]

private lemma bitToggle (h : a*a = 1) (u : Bool) :
    qBit a u * a = qBit a (!u) := by
  cases u <;> simp [qBit, h]

private lemma bitTurn {m : Bool} (h : a*a = qBit z m) (u : Bool) :
    qBit a u * a = qBit a (!u) * qBit z (m && u) := by
  cases u <;> simp [qBit, h]

private lemma bitJoin (h : z*z = 1) (p : G) (u v : Bool) :
    p * qBit z u * qBit z v = p * qBit z (v ^^ u) := by
  cases u <;> cases v <;> simp [qBit, mul_assoc, h]

private lemma centralSwap (h : a*b*a⁻¹*b⁻¹*z = 1) (ha : a*z = z*a) (hb : b*z = z*b) :
    b*a = a*b*z := by
  have ht : (a*b*a⁻¹*b⁻¹)⁻¹ = z := by
    rw [inv_eq_iff_mul_eq_one]
    exact h
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv,
      ← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at ht
  rw [ht, ← ha, mul_assoc, ← hb, mul_assoc]

end

/-- Moving one letter to its normal place using the fifteen given relators. -/
private lemma qOperationAux {G : Type} [Group G] (m : Bool) (f : FreeGroup (Fin 5) →* G)
    (h : ∀ r ∈ targetRelations m, f r = 1) (x : Q m) (i : Fin 5) :
    let g : Fin 5 → G := fun j => f (FreeGroup.of j)
    let norm : Q m → G := fun v => qBit (g 0) v.1 * qBit (g 1) v.2.1 *
        qBit (g 2) v.2.2.1 * qBit (g 3) v.2.2.2.1 * qBit (g 4) v.2.2.2.2
    norm (x * qBasis m i) = norm x * g i := by
  intro g norm
  simp only [targetRelations, Set.mem_ofPred_eq, List.forall_mem_cons,
    OMA.S_mo_366771.commutator, map_mul, map_inv, apply_ite f, map_one, pow_two,
    mul_inv_eq_iff_eq_mul, one_mul] at h
  obtain ⟨ha,hb,hc,hd,hz,haz,hbz,hcz,hdz,hac,hbd,hu,had,hcb,hv,_⟩ := h
  have hba : g 1 * g 0 = g 0 * g 1 * g 4 := centralSwap hu haz hbz
  have hdc : g 3 * g 2 = g 2 * g 3 * g 4 := centralSwap hv hcz hdz
  have hcc : g 2 * g 2 = qBit (g 4) m := hc
  have hdd : g 3 * g 3 = qBit (g 4) m := hd
  rcases x with ⟨a,b,c,d,e⟩
  change norm (qMul m (a,b,c,d,e) (qBasis m i)) = _
  fin_cases i <;> simp [norm, qMul, qBasis, twist]
  · rw [bitMove haz.symm, bitMove had.symm, bitMove hac.symm, bitTwist hba,
      bitToggle ha, bitSwap hcz, bitSwap hdz, bitJoin hz]
  · rw [bitMove hbz.symm, bitMove hbd.symm, bitMove hcb, mul_assoc _ (qBit (g 1) b) (g 1),
      bitToggle hb]
  · rw [bitMove hcz.symm, bitTwist hdc, mul_assoc _ (qBit (g 2) c) (g 2), bitTurn hcc,
      ← mul_assoc _ _ (qBit (g 4) (m && c)), bitSwap hdz, bitJoin hz _ (m && c) d, bitJoin hz]
  · rw [bitMove hdz.symm, mul_assoc _ (qBit (g 3) d) (g 3), bitTurn hdd,
      ← mul_assoc _ _ (qBit (g 4) (m && d)), bitJoin hz]
  · rw [mul_assoc _ (qBit (g 4) e) (g 4), bitToggle hz]

private theorem qNormal_step (m : Bool) (x : Q m) (i : Fin 5) :
    qNormal m (x * qBasis m i) = qNormal m x * PresentedGroup.of i :=
  qOperationAux m (PresentedGroup.mk (targetRelations m))
    (fun _ h => PresentedGroup.one_of_mem h) x i

/-- The right translation identity extends from the generators to the whole quotient. -/
private theorem qNormal_map (m : Bool) (t : PresentedGroup (targetRelations m)) :
    qNormal m (qMap m t) = t := by
  let H : Subgroup (PresentedGroup (targetRelations m)) :=
    { carrier := {g | ∀ x, qNormal m (x * qMap m g) = qNormal m x * g}
      one_mem' := by intro x; simp
      mul_mem' := by
        intro a b ha hb x
        rw [map_mul, ← mul_assoc, hb, ha, mul_assoc]
      inv_mem' := by
        intro a ha x
        have ht := ha (x * qMap m a⁻¹)
        rw [map_inv, inv_mul_cancel_right] at ht
        rw [map_inv, ← eq_mul_inv_iff_mul_eq.mpr ht.symm] }
  have gen : ∀ i : Fin 5, PresentedGroup.of i ∈ H := by
    intro i x
    rw [qMap_gen, qNormal_step]
  have ht : ∀ x, qNormal m (x * qMap m t) = qNormal m x * t :=
    PresentedGroup.generated_by _ H gen t
  have h0 : qNormal m 1 = 1 := by
    change qNormal m (qOne m) = _
    simp [qNormal, qOne, qBit]
  simpa only [one_mul, h0] using ht 1

/-- The five generator presentation gives exactly the 32 normal forms. -/
noncomputable def qEquiv (m : Bool) : PresentedGroup (targetRelations m) ≃* Q m where
  toFun := qMap m
  invFun := qNormal m
  left_inv := qNormal_map m
  right_inv := qMap_normal m
  map_mul' := map_mul (qMap m)

theorem q_img (m : Bool) (i : Fin 9) : qEquiv m (generatorImages m i) = img m i := by
  fin_cases i <;> cases m <;> rfl

end Braid

namespace Braid
open OMA.S_mo_366771

abbrev IX := Fin 9
abbrev Word9 := List (IX × Bool)
abbrev B := PresentedGroup sourceRelations

def word9 : Word9 → FreeGroup IX
  | [] => 1
  | (i,b)::w => (if b then (FreeGroup.of i)⁻¹ else FreeGroup.of i) * word9 w

def rels : List Word9 := [
  [(8, false),(8, false)],
  [(2, true),(3, true),(2, false),(3, false),(3, true),(0, true),(1, true),(0, false),(1, false),(3, false),(8, true)],
  [(4, true),(5, false),(4, false),(5, true),(5, false),(6, true),(7, false),(6, false),(7, true),(5, true),(8, false)],
  [(0, false),(6, false),(0, true),(6, true)],
  [(0, false),(4, false),(0, true),(4, true)],
  [(0, false),(7, false),(0, true),(7, true)],
  [(0, false),(5, false),(0, true),(5, true),(8, false)],
  [(0, false),(8, false),(0, true),(8, true),(8, false),(4, true),(8, true),(4, false)],
  [(2, false),(6, false),(2, true),(6, true)],
  [(2, false),(4, false),(2, true),(4, true),(4, false),(6, true),(8, true),(6, false),(4, true),(8, false)],
  [(2, false),(7, false),(2, true),(7, true),(8, false)],
  [(2, false),(5, false),(2, true),(5, true),(5, false),(8, true),(5, true),(8, false)],
  [(2, false),(8, false),(2, true),(8, true),(8, false),(6, true),(8, true),(6, false)],
  [(1, false),(6, false),(1, true),(6, true)],
  [(1, false),(4, false),(1, true),(4, true),(5, true),(8, true),(5, false)],
  [(1, false),(7, false),(1, true),(7, true)],
  [(1, false),(5, false),(1, true),(5, true),(8, false),(5, true),(8, true),(5, false)],
  [(1, false),(8, false),(1, true),(8, true),(8, false),(5, true),(8, true),(5, false)],
  [(3, false),(6, false),(3, true),(6, true),(7, true),(8, true),(7, false)],
  [(3, false),(4, false),(3, true),(4, true),(8, false),(7, true),(8, true),(7, false)],
  [(3, false),(7, false),(3, true),(7, true),(8, false),(7, true),(8, true),(7, false)],
  [(3, false),(5, false),(3, true),(5, true),(5, false),(7, true),(8, false),(7, false),(8, true),(5, true),(8, false),(7, true),(8, true),(7, false)],
  [(3, false),(8, false),(3, true),(8, true),(8, false),(7, true),(8, true),(7, false)]]

set_option maxHeartbeats 2000000 in
theorem words_eq : sourceRelations = {w | w ∈ rels.map word9} := by
  rfl

end Braid

namespace Braid

section Bridge

variable {I Q G : Type} [Group Q] [Group G] {r : Set (FreeGroup I)}
  (f : PresentedGroup r →* Q) (l : Q → I → G)

/-- Mathlib's regular wreath product shifts by left multiplication by the inverse.
Indexing by inverse vertices gives the right action used in the presentation. -/
def pathGen (i : I) : RegularWreathProduct G Q :=
  ⟨fun q => l q⁻¹ i, f (PresentedGroup.of i)⟩

def path (q : Q) (w : FreeGroup I) : G :=
  (FreeGroup.lift (pathGen f l) w).left q⁻¹

theorem path_right (w : FreeGroup I) :
    (FreeGroup.lift (pathGen f l) w).right = f (PresentedGroup.mk r w) := by
  have he : RegularWreathProduct.rightHom.comp (FreeGroup.lift (pathGen f l)) =
      f.comp (PresentedGroup.mk r) := by
    apply FreeGroup.ext_hom
    intro i
    simp [pathGen, PresentedGroup.of]
  exact DFunLike.congr_fun he w

@[simp] theorem path_one (q : Q) : path f l q 1 = 1 := by
  simp [path]

@[simp] theorem path_of (q : Q) (i : I) : path f l q (FreeGroup.of i) = l q i := by
  simp [path, pathGen]

theorem path_mul (q : Q) (u v : FreeGroup I) :
    path f l q (u * v) = path f l q u * path f l (q * f (PresentedGroup.mk r u)) v := by
  simp [path, path_right]

theorem path_inv (q : Q) (u : FreeGroup I) :
    path f l q u⁻¹ = (path f l (q * (f (PresentedGroup.mk r u))⁻¹) u)⁻¹ := by
  simp [path, path_right]

variable (t : Q → FreeGroup I)

/-- Flatness on each lifted relation and normalization along the chosen paths. -/
def Flat (l : Q → I → G) : Prop :=
  (∀ w ∈ r, ∀ q, path f l q w = 1) ∧ ∀ q, path f l 1 (t q) = 1

variable (ht : ∀ q, f (PresentedGroup.mk r (t q)) = q)

/-- Travel to q along the section, follow b and return along the section. -/
def basedLoop (q : Q) (b : PresentedGroup r) : f.ker :=
  ⟨PresentedGroup.mk r (t q) * b * (PresentedGroup.mk r (t (q * f b)))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, ht, ht, mul_inv_cancel]⟩

def edge (q : Q) (i : I) : f.ker :=
  basedLoop f t ht q (PresentedGroup.of i)

def labels (h : f.ker →* G) (q : Q) (i : I) : G :=
  h (edge f t ht q i)

theorem basedLoop_one (q : Q) : basedLoop f t ht q 1 = 1 := by
  apply Subtype.ext
  simp [basedLoop]

theorem basedLoop_mul (q : Q) (b c : PresentedGroup r) :
    basedLoop f t ht q (b * c) = basedLoop f t ht q b * basedLoop f t ht (q * f b) c := by
  apply Subtype.ext
  simp [basedLoop, mul_assoc]

theorem basedLoop_inv (q : Q) (b : PresentedGroup r) :
    basedLoop f t ht q b⁻¹ = (basedLoop f t ht (q * (f b)⁻¹) b)⁻¹ := by
  apply Subtype.ext
  simp [basedLoop, mul_assoc]

theorem path_labels (h : f.ker →* G) (q : Q) (w : FreeGroup I) :
    path f (labels f t ht h) q w = h (basedLoop f t ht q (PresentedGroup.mk r w)) := by
  induction w generalizing q with
  | C1 => simp [basedLoop_one]
  | of i => exact path_of f _ q i
  | inv_of i ih => rw [path_inv, ih, map_inv, basedLoop_inv, map_inv]
  | mul u v hu hv => rw [path_mul, hu, hv, map_mul, basedLoop_mul, map_mul]

theorem labels_flat (h1 : t 1 = 1) (h : f.ker →* G) : Flat f t (labels f t ht h) := by
  constructor
  · intro w hw q
    rw [path_labels, PresentedGroup.one_of_mem hw, basedLoop_one, map_one]
  · intro q
    have he : basedLoop f t ht 1 (PresentedGroup.mk r (t q)) = 1 := by
      apply Subtype.ext
      simp [basedLoop, ht, h1]
    rw [path_labels, he, map_one]

theorem labels_injective (h1 : t 1 = 1) : Function.Injective (labels f t ht (G := G)) := by
  intro h k he
  apply MonoidHom.ext
  intro b
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective r b.val
  have hb : basedLoop f t ht 1 (PresentedGroup.mk r w) = b := by
    apply Subtype.ext
    simp [basedLoop, hw, h1, MonoidHom.mem_ker.mp b.property]
  have eq := path_labels f t ht h 1 w
  rw [he, path_labels, hb] at eq
  exact eq.symm

theorem exists_labels (_h1 : t 1 = 1) (l : Q → I → G) (hl : Flat f t l) :
    ∃ h : f.ker →* G, labels f t ht h = l := by
  have hr : ∀ w ∈ r, FreeGroup.lift (pathGen f l) w = 1 := by
    intro w hw
    apply RegularWreathProduct.ext
    · funext q
      simpa only [path, inv_inv, RegularWreathProduct.one_left, Pi.one_apply] using hl.1 w hw q⁻¹
    · rw [path_right, PresentedGroup.one_of_mem hw, map_one]
      rfl
  let L := PresentedGroup.toGroup hr
  have hR (b : PresentedGroup r) : (L b).right = f b := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective r b
    exact path_right f l w
  let h : f.ker →* G := {
    toFun := fun b => (L b.val).left 1
    map_one' := by simp
    map_mul' := by
      intro a b
      simp [hR, MonoidHom.mem_ker.mp a.property] }
  refine ⟨h, ?_⟩
  funext q i
  let w := t q * FreeGroup.of i * (t (q * f (PresentedGroup.of i)))⁻¹
  have hw : PresentedGroup.mk r w = (edge f t ht q i).val := by
    simp only [w, map_mul, map_inv]
    rfl
  change (L (edge f t ht q i).val).left 1 = l q i
  rw [← hw, ← inv_one (G := Q)]
  change path f l 1 w = l q i
  unfold w
  rw [path_mul, path_mul, hl.2, path_of, ht, one_mul, one_mul, path_inv,
    map_mul, map_mul, ht, ht]
  simp [PresentedGroup.of, hl.2]

end Bridge

end Braid

namespace Braid
open OMA.S_mo_366771

abbrev Edges := List (ℕ × Bool)
variable {m : Bool} {G : Type}

def num (q : Q m) : ℕ :=
  q.1.toNat + 2*q.2.1.toNat + 4*q.2.2.1.toNat + 8*q.2.2.2.1.toNat + 16*q.2.2.2.2.toNat

def point (m : Bool) (i : ℕ) : Q m :=
  (i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3,i.testBit 4)

theorem decodePoint (q : Q m) : point m (num q) = q ∧ num q < 32 := by
  revert q m
  decide +kernel

def index (q : Q m) (i : IX) := 9*num q + i.val

def readL (l : Q m → IX → G) (e : ℕ) : G := l (point m (e / 9)) ⟨e%9, Nat.mod_lt _ (by decide)⟩

theorem read_index (l : Q m → IX → G) (q : Q m) (i : IX) :
    readL l (index q i) = l q i := by
  unfold readL index
  rw [show (9 * num q + i.val)/9 = num q by omega, (decodePoint q).1]
  congr 1
  ext; simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]

def allQ (m : Bool) := (List.range 32).map (point m)
theorem mem_allQ (q : Q m) : q ∈ allQ m :=
  List.mem_map.mpr ⟨num q,List.mem_range.mpr (decodePoint q).2,(decodePoint q).1⟩

def paths {m : Bool} (q : Q m) : Word9 → Edges
  | [] => []
  | (i,b)::w =>
    let q' := q * (if b then (img m i)⁻¹ else img m i)
    (index (if b then q' else q) i, b) :: paths q' w

variable [Group G]

def walk (l : ℕ → G) : Edges → G
  | [] => 1
  | (e,b)::es => (if b then (l e)⁻¹ else l e) * walk l es

theorem walk_path (f : B →* Q m) (hf : ∀ i, f (PresentedGroup.of i) = img m i) (l : Q m → IX → G) (q : Q m) (w : Word9) :
    path f l q (word9 w) = walk (readL l) (paths q w) := by
  induction w generalizing q with
  | nil => simp [word9,walk,paths]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have e : f (PresentedGroup.mk sourceRelations (FreeGroup.of i)) = img m i := hf i
    cases b <;> simp only [word9, Bool.false_eq_true, ↓reduceIte, path_mul, path_inv,
      path_of, map_inv, e, paths, walk, read_index, ih]

def steps (q : Q m) : Word9 :=
  let a : List Word9 := if m then [
  [],
  [(3,false)],
  [(1,false)],
  [(3,false),(1,false)],
  [(5,false)],
  [(3,false),(5,false)],
  [(2,false)],
  [(3,false),(2,false)],
  [(0,false)],
  [(4,false)],
  [(0,false),(1,false)],
  [(4,false),(1,false)],
  [(5,false),(0,false)],
  [(5,false),(4,false)],
  [(2,false),(0,false)],
  [(0,false),(2,false),(3,false)],
  [(8,false)],
  [(0,false),(4,false)],
  [(1,false),(8,false)],
  [(1,false),(3,false)],
  [(5,false),(8,false)],
  [(0,false),(4,false),(5,false)],
  [(2,false),(8,false)],
  [(2,false),(3,false)],
  [(0,false),(8,false)],
  [(4,false),(8,false)],
  [(0,false),(1,false),(8,false)],
  [(1,false),(4,false)],
  [(0,false),(5,false)],
  [(4,false),(5,false)],
  [(0,false),(2,false)],
  [(2,false),(4,false)]] else [
  [],
  [(3,false)],
  [(1,false)],
  [(3,false),(1,false)],
  [(5,false)],
  [(3,false),(5,false)],
  [(2,false)],
  [(3,false),(2,false)],
  [(0,false)],
  [(4,false)],
  [(0,false),(1,false)],
  [(4,false),(1,false)],
  [(5,false),(0,false)],
  [(5,false),(4,false)],
  [(2,false),(0,false)],
  [(0,false),(2,false),(3,false)],
  [(8,false)],
  [(3,false),(8,false)],
  [(1,false),(8,false)],
  [(1,false),(3,false)],
  [(5,false),(8,false)],
  [(0,false),(5,false),(4,false)],
  [(2,false),(8,false)],
  [(2,false),(3,false)],
  [(0,false),(8,false)],
  [(4,false),(8,false)],
  [(0,false),(1,false),(8,false)],
  [(1,false),(4,false)],
  [(0,false),(5,false)],
  [(4,false),(5,false)],
  [(0,false),(2,false)],
  [(2,false),(4,false)]]
  a.getD (num q) []

def reprQ (q : Q m) := word9 (steps q)

theorem repr_one : reprQ (1 : Q m) = 1 := by cases m <;> rfl

def eval9 (m : Bool) : Word9 → Q m
  | [] => 1
  | (i,b)::w => (if b then (img m i)⁻¹ else img m i) * eval9 m w

theorem steps_ok : ∀ (m : Bool) (q : Q m), eval9 m (steps q) = q := by
  decide +kernel

theorem repr_spec (f : B →* Q m) (hf : ∀ i, f (PresentedGroup.of i) = img m i) (q : Q m) : f (PresentedGroup.mk sourceRelations (reprQ q)) = q := by
  have e (i : IX) : f (PresentedGroup.mk sourceRelations (FreeGroup.of i)) = img m i := hf i
  have h (w : Word9) : f (PresentedGroup.mk sourceRelations (word9 w)) = eval9 m w := by
    induction w with
    | nil => simp [word9,eval9]
    | cons a w ih =>
      rcases a with ⟨i,_|_⟩ <;> simp [word9,eval9,ih,e]
  exact (h (steps q)).trans (steps_ok m q)

def loops (m : Bool) : List Edges :=
  ((allQ m).map fun q => paths (1 : Q m) (steps q)) ++
  (allQ m).flatMap fun q => rels.map fun w => paths q w

theorem flat_iff (f : B →* Q m) (hf : ∀ i, f (PresentedGroup.of i) = img m i) (l : Q m → IX → G) :
    Flat f reprQ l ↔ ∀ w ∈ loops m, walk (readL l) w = 1 := by
  unfold Flat
  have hw (w) : w ∈ sourceRelations ↔ w ∈ rels.map word9 := Iff.rfl
  simp only [hw, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, reprQ, walk_path f hf, loops, List.mem_append,
    List.mem_flatMap, or_imp, forall_and]
  grind [mem_allQ]

end Braid

namespace Braid

/-- A binary linear functional on the space of bit strings of finite support. -/
structure Lin where
  ev : ℕ → Bool
  zero : ev 0 = false
  add : ∀ a b, ev (a ^^^ b) = (ev a ^^ ev b)

/-- Combine selected rows by XOR. A missing row contributes zero. -/
def comb (src : List ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => src[i]?.getD 0 ^^^ comb src is

theorem comb_valid (d : Lin) (src : List ℕ) (hs : ∀ a ∈ src, d.ev a = false)
    (idx : List ℕ) : d.ev (comb src idx) = false := by
  induction idx with
  | nil => exact d.zero
  | cons i is ih =>
    rw [comb, d.add, ih, Bool.xor_false]
    by_cases hi : i < src.length
    · rw [List.getElem?_eq_getElem hi]
      exact hs _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (by omega)]
      exact d.zero

/-- Sum the selected values of a sequence up to but excluding position n. -/
def sumBits (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => sumBits f a n ^^ (a.testBit n && f n)

theorem sumBits_zero (f : ℕ → Bool) (a n : ℕ)
    (h : ∀ i < n, a.testBit i = false) : sumBits f a n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits, ih (fun i hi => h i (by omega)), h n (by omega)]
    rfl

theorem sumBits_xor (f : ℕ → Bool) (a b n : ℕ) :
    sumBits f (a ^^^ b) n = (sumBits f a n ^^ sumBits f b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBits, sumBits, sumBits, ih, Nat.testBit_xor, Bool.and_xor_distrib_right]
    rw [Bool.xor_assoc, Bool.xor_left_comm (sumBits f b n), ← Bool.xor_assoc]

theorem sumBits_stable (f : ℕ → Bool) (a k n : ℕ) (hk : a < 2^k) (hkn : k ≤ n) :
    sumBits f a n = sumBits f a k := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sumBits, Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hn)),
      Bool.false_and, Bool.xor_false, ih]

def evalBits (f : ℕ → Bool) (a : ℕ) : Bool := sumBits f a (a.log2 + 1)

theorem evalBits_eq (f : ℕ → Bool) {a n : ℕ} (h : a < 2^n) :
    evalBits f a = sumBits f a n := by
  by_cases ha : a = 0
  · subst a
    rw [evalBits, sumBits_zero f 0 _ (fun i _ => Nat.zero_testBit i),
      sumBits_zero f 0 _ (fun i _ => Nat.zero_testBit i)]
  exact (sumBits_stable f a _ n Nat.lt_log2_self ((Nat.log2_lt ha).2 h)).symm

theorem evalBits_bit (f : ℕ → Bool) (i : ℕ) : evalBits f (2^i) = f i := by
  rw [evalBits, Nat.log2_two_pow, sumBits, Nat.testBit_two_pow_self,
    sumBits_zero f _ _ (fun j hj => Nat.testBit_two_pow_of_ne (by omega)),
    Bool.true_and, Bool.false_xor]

theorem evalBits_xor (f : ℕ → Bool) (a b : ℕ) :
    evalBits f (a ^^^ b) = (evalBits f a ^^ evalBits f b) := by
  let n := max (a.log2 + 1) (b.log2 + 1)
  have ha : a < 2^n :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2^n :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [evalBits_eq f (Nat.xor_lt_two_pow ha hb), evalBits_eq f ha, evalBits_eq f hb,
    sumBits_xor]

theorem extend (f : ℕ → Bool) : ∃ d : Lin, ∀ i : ℕ, d.ev (2^i) = f i := by
  exact ⟨⟨evalBits f, rfl, evalBits_xor f⟩, evalBits_bit f⟩

/-- Parity of the common set bits of two binary vectors. -/
def dot (a x : ℕ) : Bool := evalBits (Nat.testBit x) a

@[simp] theorem dot_zero (x : ℕ) : dot 0 x = false := rfl

theorem dot_xor (a b x : ℕ) : dot (a ^^^ b) x = (dot a x ^^ dot b x) :=
  evalBits_xor _ _ _

theorem dot_bit (i x : ℕ) : dot (2^i) x = x.testBit i := evalBits_bit _ _

theorem Lin.eq_dot (d : Lin) (x a : ℕ)
    (h : ∀ i, a.testBit i → d.ev (2^i) = x.testBit i) : d.ev a = dot a x := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      exact d.zero
    let k := a.log2
    have htop : a.testBit k = true := Nat.testBit_log2 ha
    have small : a ^^^ 2^k < 2^k := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor]
      rcases hi.eq_or_lt with hki | hki
      · subst i
        rw [htop, Nat.testBit_two_pow_self]
        rfl
      rw [Nat.testBit_two_pow_of_ne hki.ne, Bool.xor_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) hki))
    have lower : a ^^^ 2^k < a := lt_of_lt_of_le small (Nat.log2_self_le ha)
    have heq := ih _ lower (by
      intro i hi
      apply h i
      by_cases hki : k = i
      · subst i
        rw [Nat.testBit_xor, htop, Nat.testBit_two_pow_self] at hi
        contradiction
      rwa [Nat.testBit_xor, Nat.testBit_two_pow_of_ne hki, Bool.xor_false] at hi)
    rw [d.add, dot_xor, h k htop, dot_bit] at heq
    exact Bool.xor_left_inj.mp heq

end Braid

namespace Braid

def cols : List ℕ :=
  [ 7412997816320, 3009315733504, 13924228007936, 8923304230920, 11535396765696,
    6777712279552, 1084457879552, 141383844096, 104790638690, 34796109904,
    705331408, 570425472, 3009315733504, 0, 8385461223936,
    3155178426889, 5586045370880, 3009315733504, 2976381927424, 4401455038464,
    638510974208, 8254390272, 8556904448, 302514176, 13924228007936,
    8385461223936, 5586045370880, 14997519405568, 7532517982208, 9489504405504,
    7532517982208, 4621833275392, 642535433216, 50534547456, 36273389568,
    235405312, 8923304230920, 3155178426889, 14997519405568, 5586045370880,
    11724971835401, 11728655548424, 824802738688, 681879603208, 615440845824,
    36258709632, 842530944, 100794368, 11535396765696, 5586045370880,
    7532517982208, 11724971835401, 5586045370880, 16400653615104, 1041146249216,
    219977091072, 558011778048, 46810005504, 5504499712, 67108864,
    6777712279552, 3009315733504, 9489504405504, 11728655548424, 16400653615104,
    7412997816320, 428028856320, 187756053504, 558983413828, 35366502464,
    738853056, 33554560, 1084457879552, 2976381927424, 7532517982208,
    824802738688, 1041146249216, 428028856320, 0, 633943949312,
    594521137152, 39225131008, 5234491392, 134217728, 141383844096,
    4401455038464, 4621833275392, 681879603208, 219977091072, 187756053504,
    633943949312, 684631672064, 4127866944, 41271953536, 1913127040,
    2048, 104790638690, 638510974208, 642535433216, 615440845824,
    558011778048, 558983413828, 594521137152, 4127866944, 100696080,
    403185712, 503873584, 8208, 34796109904, 8254390272,
    50534547456, 36258709632, 46810005504, 35366502464, 39225131008,
    41271953536, 403185712, 100696080, 604012544, 33554448,
    705331408, 8556904448, 36273389568, 842530944, 5504499712,
    738853056, 5234491392, 1913127040, 503873584, 604012544,
    100696080, 16, 570425472, 302514176, 235405312,
    100794368, 67108864, 33554560, 134217728, 2048,
    8208, 33554448, 16, 0 ]

def xorSum (xs : List ℕ) : ℕ := xs.foldr (· ^^^ ·) 0

def proj (x u : ℕ) : ℕ :=
  xorSum ((List.range 12).map fun i =>
    if x.testBit i then xorSum ((List.range 12).map fun j =>
      if u.testBit j then cols.getD (i * 12 + j) 0 else 0) else 0)

end Braid

namespace Braid

/-- Record parity in the high coordinates, reserving the low twelve for character values. -/
def linearRow : Edges → ℕ
  | [] => 0
  | (e,_) :: es => 2^(12 + e) ^^^ linearRow es

def linearSrc (free : List ℕ) : List ℕ :=
  (loops true).map linearRow ++
    (List.range 12).map (fun i => 2^(12 + free.getD i 0) ^^^ 2^i)

end Braid

namespace Braid
open OMA.S_mo_366771

/-- Store the first n values of a Boolean sequence in the low bits. -/
def pack (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack b n ^^^ (if b n then 2^n else 0)

theorem pack_lt (b : ℕ → Bool) (n : ℕ) : pack b n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h : 2^n < (2:ℕ)^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [pack]
    apply Nat.xor_lt_two_pow (ih.trans h)
    split
    · exact h
    · exact Nat.two_pow_pos _

theorem pack_bit (b : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    (pack b n).testBit i = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack, Nat.testBit_xor]
    by_cases h : i = n
    · subst i
      rw [Nat.testBit_lt_two_pow (pack_lt b n), Bool.false_xor]
      cases hb : b n <;> simp
    · rw [ih (by omega)]
      split
      · rw [Nat.testBit_two_pow_of_ne (Ne.symm h), Bool.xor_false]
      · rw [Nat.zero_testBit, Bool.xor_false]

theorem pack_nil (n : ℕ) : pack (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

private lemma ev_linearRow (d : Lin) (l : ℕ → F)
    (high : ∀ e, d.ev (2^(12+e)) = l e) (w : Edges) :
    d.ev (linearRow w) = walk l w := by
  induction w with
  | nil => exact d.zero
  | cons a w ih =>
    obtain ⟨e,b⟩ := a
    rw [linearRow, d.add, high, ih]
    cases b <;> rfl

private lemma decode_edges (free mask : List ℕ)
    (cert : ∀ d : Lin, (∀ a ∈ linearSrc free, d.ev a = false) →
      ∀ e < 288, d.ev (2^(12+e) ^^^ mask.getD e 0) = false)
    (bd : ∀ e < 288, mask.getD e 0 < 4096)
    (l : ℕ → F) (hl : ∀ w ∈ loops true, walk l w = 1) :
    ∀ e < 288, l e = dot (mask.getD e 0) (pack (fun i => l (free.getD i 0)) 12) := by
  let t : ℕ → Bool := l
  let b : ℕ → Bool := fun i => t (free.getD i 0)
  let x := pack b 12
  obtain ⟨d,hd⟩ := extend (fun i => if i < 12 then x.testBit i else t (i-12))
  have high (e : ℕ) : d.ev (2^(12+e)) = t e := by
    rw [hd, if_neg (by omega : ¬12 + e < 12), show 12+e-12 = e by omega]
  have hs : ∀ a ∈ linearSrc free, d.ev a = false := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      exact (ev_linearRow d l high w).trans (hl w hw)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hi' := List.mem_range.mp hi
      rw [d.add, high, hd, if_pos hi', show x.testBit i = b i from pack_bit b 12 i hi']
      exact Bool.xor_self _
  intro e he
  have hmask : d.ev (mask.getD e 0) = dot (mask.getD e 0) x := by
    apply d.eq_dot x
    intro i hi
    have ilt : i < 12 := by
      by_contra! h
      have hle : mask.getD e 0 < 2^i :=
        lt_of_lt_of_le (show mask.getD e 0 < 2^12 from bd e he)
          (Nat.pow_le_pow_right (by decide) h)
      rw [Nat.testBit_lt_two_pow hle] at hi
      contradiction
    rw [hd, if_pos ilt]
  have hz := cert d hs e he
  rw [d.add, high, hmask] at hz
  exact Bool.xor_left_inj.mp (hz.trans (Bool.xor_self _).symm)

/-- A span certificate expresses each of the 288 edge labels in twelve coordinates. -/
theorem decode (f : B →* Q true) (hf : ∀ i, f (PresentedGroup.of i) = img true i)
    (free mask : List ℕ)
    (cert : ∀ d : Lin, (∀ a ∈ linearSrc free, d.ev a = false) →
      ∀ e < 288, d.ev (2^(12+e) ^^^ mask.getD e 0) = false)
    (bd : ∀ e < 288, mask.getD e 0 < 4096) :
    ∃ en : (f.ker →* F) → ℕ, Function.Injective en ∧ en 1 = 0 ∧
      (∀ x, en x < 4096) ∧ ∀ x e, e < 288 →
      readL (labels f reprQ (repr_spec f hf) x) e = dot (mask.getD e 0) (en x) := by
  let lab := labels f reprQ (repr_spec f hf) (G := F)
  let en (x : f.ker →* F) := pack (fun i => readL (lab x) (free.getD i 0)) 12
  have corr (x : f.ker →* F) : ∀ e < 288,
      readL (lab x) e = dot (mask.getD e 0) (en x) :=
    decode_edges free mask cert bd (readL (lab x))
      ((flat_iff f hf (lab x)).mp (labels_flat f reprQ (repr_spec f hf) repr_one x))
  refine ⟨en, ?_, pack_nil 12, fun _ => pack_lt _ 12, corr⟩
  intro x y hxy
  apply labels_injective f reprQ (repr_spec f hf) repr_one
  funext q i
  have hi : index q i < 288 := by
    have hq := (decodePoint q).2
    have h := i.isLt
    unfold index
    omega
  change lab x q i = lab y q i
  rw [← read_index (lab x) q i, ← read_index (lab y) q i, corr x _ hi, corr y _ hi, hxy]

end Braid

namespace Braid

def stripe (i a : ℕ) := a <<< (12*i)
def tensor (a b : ℕ) := xorSum ((List.range 12).map fun i =>
  if a.testBit i then stripe i b else 0)

lemma lin_sum (d : Lin) (l : List ℕ) (f : ℕ → ℕ) :
    d.ev (xorSum (l.map f)) = (l.map fun i => d.ev (f i)).foldr (· ^^ ·) false := by
  induction l with
  | nil => exact d.zero
  | cons a l ih =>
    simp only [List.map_cons, xorSum, List.foldr_cons, d.add] at *
    rw [ih]

lemma lin_dot (d : Lin) (a : ℕ) (ha : a < 4096) :
    d.ev a = (List.range 12).foldr
      (fun i v => (if a.testBit i then d.ev (2^i) else false) ^^ v) false := by
  have ex (n : ℕ) (b : ℕ) (h : b < 2^n) :
      b = xorSum ((List.range n).map fun i => if b.testBit i then 2^i else 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    have hh (k : ℕ) : (xorSum ((List.range k).map fun i =>
        if b.testBit i then 2^i else 0)).testBit j = (decide (j < k) && b.testBit j) := by
      induction k with
      | zero => simp [xorSum]
      | succ k ih =>
        rw [List.range_succ,List.map_append]
        have xx (l : List ℕ) (x : ℕ) : xorSum (l ++ [x]) = xorSum l ^^^ x := by
          induction l with
          | nil => simp [xorSum]
          | cons y l hh =>
            simp only [List.cons_append, xorSum, List.foldr_cons] at *
            rw [hh, Nat.xor_assoc]
        rw [List.map_singleton,xx,Nat.testBit_xor,ih]
        rcases lt_trichotomy j k with h'|h'|h'
        · split <;> simp [h',h'.ne', Nat.lt_succ_of_lt h']
        · subst j
          split <;> simp_all
        · split <;> simp [h'.ne,not_lt_of_ge h'.le,not_le_of_gt h']
    rw [hh]
    by_cases e : j < n
    · simp [e]
    · have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt e)))
      simp [hb]
  conv_lhs => rw [ex 12 a ha]
  rw [lin_sum,List.foldr_map]
  simp [apply_ite d.ev, d.zero]

lemma dot_fold (a b : ℕ) (ha : a < 4096) :
    dot a b = (List.range 12).foldr
      (fun i v => (if a.testBit i then b.testBit i else false) ^^ v) false := by
  let d : Lin := ⟨fun u => dot u b, dot_zero b,fun i j => dot_xor i j b⟩
  simpa only [d, dot_bit] using lin_dot d a ha

def MatchBits (d : Lin) (x y u v : ℕ) : Prop :=
  ∀ i < 12, ∀ j < 12, d.ev (2^(12*i+j)) =
    ((x.testBit i && u.testBit j) ^^ (y.testBit i && v.testBit j))

lemma lin_stripe {d : Lin} {x y u v : ℕ} (h : MatchBits d x y u v)
    {i : ℕ} (hi : i < 12) {b : ℕ} (hb : b < 4096) :
    d.ev (stripe i b) = ((x.testBit i && dot b u) ^^ (y.testBit i && dot b v)) := by
  let e : Lin := {
    ev := fun a => d.ev (stripe i a)
    zero := by simp [stripe,d.zero]
    add := fun a b => by
      have eq : stripe i (a ^^^ b) = stripe i a ^^^ stripe i b := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [stripe,Nat.testBit_xor,Nat.testBit_shiftLeft,Bool.and_xor_distrib_left]
      exact (congrArg d.ev eq).trans (d.add _ _) }
  change e.ev b = _
  rw [lin_dot e b hb,dot_fold b u hb,dot_fold b v hb]
  have eq (j : ℕ) (hj : j < 12) :
      e.ev (2^j) = ((x.testBit i && u.testBit j) ^^ (y.testBit i && v.testBit j)) := by
    have he : stripe i (2^j) = 2^(12*i+j) := by rw [stripe,Nat.shiftLeft_eq_mul_pow,Nat.mul_comm,←pow_add]
    exact (congrArg d.ev he).trans (h i hi j hj)
  generalize hl : List.range 12 = l
  have hr : ∀ j ∈ l, j < 12 := by simp [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, eq j (hr j (by simp)), ih (fun k hk => hr k (by simp [hk]))]
    split <;> simp [Bool.and_xor_distrib_left,Bool.xor_left_comm,Bool.xor_comm]

lemma lin_tensor {d : Lin} {x y u v : ℕ} (h : MatchBits d x y u v)
    {a b : ℕ} (ha : a < 4096) (hb : b < 4096) :
    d.ev (tensor a b) = ((dot a x && dot b u) ^^ (dot a y && dot b v)) := by
  rw [tensor,lin_sum,List.foldr_map,dot_fold a x ha,dot_fold a y ha]
  generalize hl : List.range 12 = l
  have hr : ∀ j ∈ l, j < 12 := by simp [← hl]
  clear hl
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons,ih (fun k hk => hr k (by simp [hk]))]
    split <;> simp [lin_stripe h (hr j (by simp)) hb,d.zero,Bool.and_xor_distrib_right,
      Bool.xor_left_comm,Bool.xor_comm]

end Braid

namespace Braid

/-- Parity mask of an edge path. -/
def pmask (s : List ℕ) : Edges → ℕ
  | [] => 0
  | (e,_)::es => s.getD e 0 ^^^ pmask s es

/-- Low 144 columns represent the two bilinear terms, higher columns the central edges. -/
def liftedRow (s : List ℕ) : Edges → ℕ
  | [] => 0
  | (e,b)::es =>
    let t := if b then pmask s ((e,b)::es) else pmask s es
    2^(144+e) ^^^ liftedRow s es ^^^ tensor (s.getD e 0) t

def boundedPath (w : Edges) := ∀ a ∈ w, a.1 < 288

lemma bound_paths {m : Bool} (q : Q m) (w : Word9) : boundedPath (paths q w) := by
  induction w generalizing q with
  | nil => simp [boundedPath,paths]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    have e (r : Q m) : index r i < 288 := by
      have := (decodePoint r).2
      unfold index
      omega
    simp only [boundedPath,paths,List.forall_mem_cons]
    exact ⟨e _,ih _⟩

lemma bound_loop (m : Bool) (w : Edges) (hw : w ∈ loops m) : boundedPath w := by
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact bound_paths _ _
  · obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact bound_paths _ _

lemma pmask_bound {s : List ℕ} (bd : ∀ e < 288, s.getD e 0 < 4096) (w : Edges) (hw : boundedPath w) : pmask s w < 4096 := by
  induction w with
  | nil => simp [pmask]
  | cons a w ih =>
    obtain ⟨e,b⟩ := a
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp hw
    exact Nat.xor_lt_two_pow (n:=12) (bd e he) (ih ht)

lemma lifted_eval {s : List ℕ} (bd : ∀ e < 288, s.getD e 0 < 4096) {x y u v : ℕ} (l : ℕ → U) (d : Lin) (hm : MatchBits d x y u v)
    (he : ∀ e < 288, (l e).x = dot (s.getD e 0) x ∧ (l e).y = dot (s.getD e 0) y ∧
      (l e).u = dot (s.getD e 0) u ∧ (l e).v = dot (s.getD e 0) v)
    (hz : ∀ e, (l e).z = d.ev (2^(144+e)))
    (w : Edges) (hw : boundedPath w) :
    (walk l w).u = dot (pmask s w) u ∧ (walk l w).v = dot (pmask s w) v ∧
    (walk l w).z = d.ev (liftedRow s w) := by
  induction w with
  | nil => simp [walk,pmask,liftedRow,d.zero]; rfl
  | cons a w ih =>
    obtain ⟨e,b⟩ := a
    obtain ⟨he',ht⟩ := List.forall_mem_cons.mp hw
    obtain ⟨iu,iv,iz⟩ := ih ht
    obtain ⟨ex,ey,eu,ev⟩ := he e he'
    have h1 := bd e he'
    have h2 := pmask_bound bd w ht
    have h3 := pmask_bound bd _ hw
    cases b
    · simp only [walk, Bool.false_eq_true, ↓reduceIte, U.mul_u, U.mul_v, U.mul_z, liftedRow,
        d.add, lin_tensor hm h1 h2, pmask, dot_xor, iu, iv, iz, ex, ey, eu, ev, hz]
      exact ⟨rfl,rfl,rfl⟩
    · simp only [walk, ↓reduceIte, U.mul_u, U.mul_v, U.mul_z, U.inv_u,U.inv_v,U.inv_x,U.inv_y,
        U.inv_z, liftedRow, d.add, lin_tensor hm h1 h3]
      simp only [pmask, dot_xor, iu, iv, iz, ex, ey, eu, ev, hz]
      refine ⟨rfl,rfl,?_⟩
      change ((d.ev (2^(144+e)) ^^ ((dot (s.getD e 0) x && dot (s.getD e 0) u) ^^
        (dot (s.getD e 0) y && dot (s.getD e 0) v))) ^^ d.ev (liftedRow s w) ^^
        ((dot (s.getD e 0) x && dot (pmask s w) u) ^^ (dot (s.getD e 0) y && dot (pmask s w) v))) = _
      simp only [Bool.and_xor_distrib_left,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

end Braid

namespace Braid

namespace Obstruction

def step (c x : ℕ) : ℕ := if x.testBit c.log2 then x ^^^ c else x

theorem step_xor (c x y : ℕ) : step c (x ^^^ y) = step c x ^^^ step c y := by
  unfold step
  rw [Nat.testBit_xor]
  cases hx : x.testBit c.log2 <;> cases hy : y.testBit c.log2 <;> simp
  · ac_rfl
  · ac_rfl
  · rw [show x ^^^ c ^^^ (y ^^^ c) = x ^^^ y ^^^ (c ^^^ c) by ac_rfl]
    simp

theorem step_self (c : ℕ) : step c c = 0 := by
  by_cases hc : c = 0
  · simp [hc, step]
  · simp [step, Nat.testBit_log2 hc]

def lin : List ℕ → List Bool → ℕ
  | c :: cs, b :: bs => (if b then c else 0) ^^^ lin cs bs
  | _, _ => 0

theorem lin_step (c : ℕ) (cs : List ℕ) (bs : List Bool) :
    lin (cs.map (step c)) bs = step c (lin cs bs) := by
  induction cs generalizing bs with
  | nil => simp [lin, step]
  | cons a as ih =>
    cases bs with
    | nil => simp [lin, step]
    | cons b bs =>
      cases b <;> simp [lin, ih, step_xor]

theorem lin_tail (c : ℕ) (cs : List ℕ) (b : Bool) (bs : List Bool) :
    lin (cs.map (step c)) bs = step c (lin (c :: cs) (b :: bs)) := by
  rw [lin_step]
  cases b <;> simp [lin, step_xor, step_self]

def bound : ℕ → List ℕ → ℕ
  | n + 1, c :: cs =>
    if c == 0 then 2 * bound n cs else bound n (cs.map (step c))
  | _, _ => 1

theorem cancel_xor {x y z : ℕ} (h : x ^^^ z = y ^^^ z) : x = y := by
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using congrArg (· ^^^ z) h

/-- At each nonzero column, eliminate one bit. Only zero columns require an extra bit
to identify an input, once the value of the linear combination is known. -/
theorem compress (n : ℕ) (cs : List ℕ) (hc : cs.length = n) :
    ∃ e : List Bool → ℕ, (∀ bs, e bs < bound n cs) ∧
      ∀ bs ds, bs.length = n → ds.length = n → lin cs bs = lin cs ds → e bs = e ds → bs = ds := by
  induction n generalizing cs with
  | zero =>
    refine ⟨fun _ => 0, fun _ => by simp [bound], ?_⟩
    intro bs ds hb hd _ _
    simp [List.length_eq_zero_iff.mp hb, List.length_eq_zero_iff.mp hd]
  | succ n ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hc
      by_cases h : c = 0
      · subst c
        obtain ⟨e, he, hi⟩ := ih cs hc
        refine ⟨fun bs => 2 * e bs.tail + (bs.headD false).toNat, ?_, ?_⟩
        · intro bs
          simp only [bound, beq_self_eq_true, if_true]
          have hlt := he bs.tail
          cases bs.headD false <;> simp <;> omega
        · rintro (_ | ⟨b,bs⟩) (_ | ⟨d,ds⟩) hb hd hlin heq <;> simp at hb hd
          simp only [List.tail_cons, List.headD_cons] at heq
          have hbd : b = d := by cases b <;> cases d <;> simp at heq ⊢ <;> omega
          subst d
          simp [lin] at hlin
          exact congrArg (List.cons b) (hi bs ds hb hd hlin (by omega))
      · obtain ⟨e, he, hi⟩ := ih (cs.map (step c)) (by simp [hc])
        refine ⟨fun bs => e bs.tail, ?_, ?_⟩
        · intro bs
          simpa [bound, h] using he bs.tail
        · rintro (_ | ⟨b,bs⟩) (_ | ⟨d,ds⟩) hb hd hlin heq <;> simp at hb hd
          have ht := hi bs ds hb hd (by rw [lin_tail c cs b, lin_tail c cs d, hlin]) heq
          subst ds
          have he' := cancel_xor (show (if b then c else 0) ^^^ lin cs bs =
              (if d then c else 0) ^^^ lin cs bs from hlin)
          have hbd : b = d := by cases b <;> cases d <;> simp_all
          rw [hbd]

def matrix (x : ℕ) : List ℕ :=
  (List.range 12).map fun i => xorSum ((List.range 12).map fun j =>
      if x.testBit j then cols.getD (i * 12 + j) 0 else 0)

def special : List ℕ :=
  [2, 33, 35, 84, 86, 117, 119, 3584, 3586, 3617, 3619, 3668, 3670, 3701, 3703]

def acc (is : List ℕ) (a : ℕ → ℕ) := xorSum (is.map a)

@[simp] theorem acc_nil (a : ℕ → ℕ) : acc [] a = 0 := rfl
@[simp] theorem acc_cons (i : ℕ) (is : List ℕ) (a : ℕ → ℕ) :
    acc (i :: is) a = a i ^^^ acc is a := rfl

theorem acc_congr {is : List ℕ} {a b : ℕ → ℕ} (h : ∀ i ∈ is, a i = b i) :
    acc is a = acc is b := congrArg xorSum (List.map_congr_left h)

@[simp] theorem acc_zero (is : List ℕ) : acc is (fun _ => 0) = 0 := by
  induction is <;> simp_all

theorem acc_xor (is : List ℕ) (a b : ℕ → ℕ) :
    acc is (fun i => a i ^^^ b i) = acc is a ^^^ acc is b := by
  induction is with
  | nil => simp
  | cons i is ih => rw [acc_cons, ih, acc_cons, acc_cons]; ac_rfl

theorem acc_swap (is js : List ℕ) (a : ℕ → ℕ → ℕ) :
    acc is (fun i => acc js (a i)) = acc js (fun j => acc is (fun i => a i j)) := by
  induction is with
  | nil => simp
  | cons i is ih => simp only [acc_cons, acc_xor, ih]

theorem diag (is : List ℕ) (a : ℕ → ℕ → ℕ) (h : ∀ i ∈ is, ∀ j ∈ is, a i j = a j i) :
    acc is (fun i => acc is (a i)) = acc is (fun i => a i i) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have ht : ∀ k ∈ is, ∀ j ∈ is, a k j = a j k :=
      fun k hk j hj => h k (List.mem_cons_of_mem _ hk) j (List.mem_cons_of_mem _ hj)
    have hr : acc is (fun j => a j i) = acc is (a i) :=
      acc_congr fun j hj => h j (List.mem_cons_of_mem _ hj) i (by simp)
    simp only [acc_cons, acc_xor, ih ht, hr, Nat.xor_assoc]
    rw [← Nat.xor_assoc (acc is (a i)), Nat.xor_self, Nat.zero_xor]

def entry (i j : ℕ) := cols.getD (i * 12 + j) 0

theorem symmetric : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, entry i j = entry j i := by
  have hh : (List.range 12).all (fun i => (List.range 12).all fun j =>
      entry i j == entry j i) = true := by decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using hh

def term (x u i j : ℕ) : ℕ := if x.testBit i then (if u.testBit j then entry i j else 0) else 0

theorem proj_terms (x u : ℕ) :
    proj x u = acc (List.range 12) fun i => acc (List.range 12) (term x u i) := by
  apply acc_congr
  intro i _
  unfold term
  cases x.testBit i <;> simp only [Bool.false_eq_true, if_true, if_false, acc_zero]
  rfl

theorem term_symm (x u i : ℕ) (hi : i ∈ List.range 12) (j : ℕ) (hj : j ∈ List.range 12) :
    term x u i j = term u x j i := by
  simp only [term, symmetric i hi j hj]
  split_ifs <;> rfl

theorem proj_symm (x u : ℕ) : proj x u = proj u x := by
  rw [proj_terms, proj_terms, acc_swap]
  exact acc_congr fun j hj => acc_congr fun i hi => term_symm x u i hi j hj

def square (x : ℕ) : ℕ := acc (List.range 12) fun i => if x.testBit i then entry i i else 0

theorem proj_diag (x : ℕ) : proj x x = square x := by
  rw [proj_terms, diag _ _ (term_symm x x)]
  apply acc_congr
  intro i _
  unfold term
  split_ifs <;> rfl

theorem proj_zero : proj 0 0 = 0 := by decide +kernel

def vec (x : ℕ) : List Bool := (List.range 12).map (Nat.testBit x)

theorem vec_len (x : ℕ) : (vec x).length = 12 := by simp [vec]

theorem vec_inj {x y : ℕ} (hx : x < 4096) (hy : y < 4096) (h : vec x = vec y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · exact List.map_inj_left.mp h i (List.mem_range.mpr hi)
  · have hp : 4096 ≤ 2 ^ i := Nat.pow_le_pow_of_le (by decide : 1 < 2) (show 12 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp), Nat.testBit_lt_two_pow (hy.trans_le hp)]

theorem lin_matrix (x u : ℕ) : lin (matrix x) (vec u) = proj x u := by
  rw [proj_symm]
  unfold matrix vec proj
  generalize List.range 12 = is
  suffices ∀ js : List ℕ, lin (js.map fun i => xorSum (is.map fun j =>
        if x.testBit j then cols.getD (i * 12 + j) 0 else 0)) (js.map (Nat.testBit u)) =
      xorSum (js.map fun i => if u.testBit i then xorSum (is.map fun j =>
        if x.testBit j then cols.getD (i * 12 + j) 0 else 0) else 0) from this is
  intro js
  induction js with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, lin, ih]; rfl

def admitted (x : ℕ) : Bool :=
  x == 0 || square x != 0 || special.contains x || bound 12 (matrix x) ≤ 2

/-- Grouping finite checks in blocks bounds the memory of each kernel reduction. -/
def checkBlock (k : ℕ) : Bool :=
  (List.range 256).all fun j => admitted (256 * k + j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem single_check (x : ℕ) (hx : x < 4096) : admitted x = true := by
  have blocks (k : ℕ) (hk : k < 16) : checkBlock k = true := by
    interval_cases k <;> decide +kernel
  have h := List.all_eq_true.mp (blocks (x / 256) (by omega)) (x % 256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [Nat.div_add_mod] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem special_check (x : ℕ) (hx : x ∈ special) :
    special.all (fun y => x == y || bound 24 (matrix x ++ matrix y) ≤ 1024) = true := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    decide +kernel

theorem matrix_len (x : ℕ) : (matrix x).length = 12 := by simp [matrix]

theorem proj_right_zero (x : ℕ) : proj x 0 = 0 := by
  rw [proj_symm, proj_terms]
  unfold term
  simp

/-- Three distinct inputs 0, x, y all map to zero. The 12-column map must have
more than two possible free-bit codes. -/
theorem mem_special (x y : ℕ) (hx : x < 4096) (hy : y < 4096)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hne : x ≠ y) (hd : proj x x = 0) (hm : proj x y = 0) :
    x ∈ special := by
  have h := single_check x hx
  simp [admitted, hx0, ← proj_diag, hd] at h
  rcases h with h | h
  · exact h
  obtain ⟨e, he, hi⟩ := compress 12 (matrix x) (matrix_len x)
  have hinj (u v : ℕ) (hu : u < 4096) (hv : v < 4096) (hne : u ≠ v)
      (h₁ : proj x u = 0) (h₂ : proj x v = 0) : e (vec u) ≠ e (vec v) := by
    intro hEq
    exact hne (vec_inj hu hv (hi (vec u) (vec v) (vec_len u) (vec_len v)
      (by rw [lin_matrix, lin_matrix, h₁, h₂]) hEq))
  have h₁ := hinj x 0 hx (by decide) hx0 hd (proj_right_zero x)
  have h₂ := hinj y 0 hy (by decide) hy0 hm (proj_right_zero x)
  have h₃ := hinj x y hx hy hne hd hm
  have ex := he (vec x)
  have ey := he (vec y)
  have ez := he (vec 0)
  omega

theorem lin_append (cs ds : List ℕ) (bs es : List Bool) (h : cs.length = bs.length) :
    lin (cs ++ ds) (bs ++ es) = lin cs bs ^^^ lin ds es := by
  induction cs generalizing bs with
  | nil => simp [List.length_eq_zero_iff.mp h.symm, lin]
  | cons c cs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp at h
      simp [lin, ih bs h, Nat.xor_assoc]

theorem vec_pair {a b c d : ℕ} (ha : a < 4096) (hb : b < 4096)
    (hc : c < 4096) (hd : d < 4096) (h : vec a ++ vec b = vec c ++ vec d) :
    a = c ∧ b = d := by
  have h₁ : vec a = vec c := by
    simpa [List.take_append_of_le_length, vec_len] using congrArg (List.take 12) h
  rw [h₁, List.append_cancel_left_eq] at h
  exact ⟨vec_inj ha hc h₁, vec_inj hb hd h⟩

end Obstruction

open Obstruction

theorem noInvariant {K : Type} [Group K] (encode : (K →* F) → ℕ)
    (inj : Function.Injective encode) (e1 : encode 1 = 0) (bd : ∀ c, encode c < 4096)
    (hl : ∀ x y u v, Lift x y u v →
      proj (encode x) (encode u) ^^^ proj (encode y) (encode v) = 0) :
    ¬ Invariant K := by
  rintro ⟨x, y, ⟨hx, hy, hxy, hxx, hyy, hxy'⟩, p, hp, hsol⟩
  have zero (a b : K →* F) (h : Lift a 1 b 1) : proj (encode a) (encode b) = 0 := by
    simpa [e1, proj_zero] using hl _ _ _ _ h
  have ex : encode x ≠ 0 := e1 ▸ inj.ne hx
  have ey : encode y ≠ 0 := e1 ▸ inj.ne hy
  have mx := mem_special _ _ (bd x) (bd y) ex ey (inj.ne hxy) (zero _ _ hxx) (zero _ _ hxy')
  have my := mem_special _ _ (bd y) (bd x) ey ex (inj.ne hxy.symm) (zero _ _ hyy)
    (by rw [proj_symm]; exact zero _ _ hxy')
  have hcheck := List.all_eq_true.mp (special_check (encode x) mx) (encode y) my
  simp [inj.ne hxy] at hcheck
  let cs := matrix (encode x) ++ matrix (encode y)
  obtain ⟨e, he, hi⟩ := compress 24 cs (by simp [cs, matrix_len])
  let bs := fun i => vec (encode (p i).1) ++ vec (encode (p i).2)
  have hlen (i) : (bs i).length = 24 := by simp [bs, vec_len]
  have Hz (i) : lin cs (bs i) = 0 := by
    unfold cs bs
    rw [lin_append _ _ _ _ (by rw [matrix_len, vec_len]), lin_matrix, lin_matrix]
    exact hl _ _ _ _ (hsol i)
  let code (i : Fin 2048) : Fin 1024 := ⟨e (bs i), (he (bs i)).trans_le hcheck⟩
  have hc : Function.Injective code := by
    intro i j eq
    have hbs := hi _ _ (hlen i) (hlen j) (by rw [Hz, Hz]) (congrArg Fin.val eq)
    have hab := vec_pair (bd _) (bd _) (bd _) (bd _) hbs
    exact hp (Prod.ext (inj hab.1) (inj hab.2))
  have hcard := Fintype.card_le_of_injective code hc
  simp at hcard

end Braid

namespace Braid
open Obstruction

def transRow (k : ℕ) := acc (List.range 12) fun i => acc (List.range 12) fun j =>
  if (entry i j).testBit k then 2^(12*i+j) else 0

lemma joint_sum (d : Lin) (k : ℕ) (l : List ℕ) (a b c : ℕ → ℕ)
    (h : ∀ i ∈ l, d.ev (a i) = (b i ^^^ c i).testBit k) :
    d.ev (acc l a) = (acc l b ^^^ acc l c).testBit k := by
  rw [← acc_xor]
  induction l with
  | nil => simp [d.zero]
  | cons i l ih =>
    rw [acc_cons,acc_cons,d.add,h i (by simp),ih (fun j hj => h j (by simp [hj])),
      Nat.testBit_xor]
    simp only [Nat.testBit_xor]

lemma trans_match {d : Lin} {x y u v : ℕ} (h : MatchBits d x y u v) (k : ℕ) :
    d.ev (transRow k) = (proj x u ^^^ proj y v).testBit k := by
  rw [proj_terms,proj_terms]
  apply joint_sum
  intro i hi
  apply joint_sum
  intro j hj
  simp only [term,Nat.testBit_xor,apply_ite d.ev,h i (List.mem_range.mp hi) j (List.mem_range.mp hj),
    d.zero]
  cases x.testBit i <;> cases y.testBit i <;> cases u.testBit j <;> cases v.testBit j <;>
    simp

lemma trans_high (k : ℕ) (hk : 44 ≤ k) : transRow k = 0 := by
  have chk : (List.range 12).all (fun i => (List.range 12).all fun j =>
      decide (entry i j < 2^44)) = true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at chk
  unfold transRow
  rw [← acc_zero (List.range 12)]
  apply acc_congr
  intro i hi
  rw [← acc_zero (List.range 12)]
  apply acc_congr
  intro j hj
  have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le (chk i hi j hj)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  simp [hz]

end Braid

namespace Braid
namespace Yes

/-- One row represents two characters, their three central corrections,
and eleven further triples of characters and central corrections in parallel. -/
structure Row where
  x : F
  y : F
  xx : F
  yy : F
  xy : F
  u : ℕ
  v : ℕ
  z : ℕ
  deriving DecidableEq

def maskX : ℕ := 0x402010080402010080402010080402010080402010080402010080402010080402010080
def maskY : ℕ := 0x110880c06321908040110880c06321908040110880c06321908040110880c06321908040
def maskXX : ℕ := 0x0
def maskYY : ℕ := 0x231184020000000000231184020000000000231184020000000000231184020000000000
def maskXY : ℕ := 0x7d7cb8ec758a55629508804201000000000058436708d5aad5229100a012200000000000
def maskU : ℕ := 0x28058240900000346005001a06401058112010000c00920640801b0d0380080041201c0080000161e0700000082243480000003c1c0640000342002003a000010310e00100684904004000006030040000040280000200000404400004008064000000200582a88001a0006805d01a00001041100050080c00800640a01b0ea3d0000141081f408000016184700100282003000001203c1086001a0002202903a000010210c0000048400400400000600205002000020024020000040040000000000000000028048260840280006a0540120640d841120034068d90a00000801f0d83c0000141001d00a00001618470014028224380000000181c07000003428020028000010310d203406849040040000060300000000400000002000004044000040080000000002004828899008040600590120000d841100000000c00800000a01f0e23800a0001321e40a0000161847000000020030000012018140790080242c820028000010210c0000000400400400000601000002000000000020000040040000000000000000
def maskV : ℕ := 0x8418c0e0020013364000209a0381081e0181040000001803c0102e038000014c19040080100005a07800000080030060010001b40f0400013364000009e000108120041042600c00000c0006103c008004c19840002080004204800041080038000010041882980009b2064104f09800010010000108010000000382182f0a610c004c298213c0180005804000002086000000000181b00800009b2066080c09c00010010000000060000000080006002010c20c8190403020000040040000000000000000008408c2e0400852066104201a038178100041342600e0040040106f0b8008004c39001082180005a04000043084030010010001840f00200133641000086000108120181342600c00000c0006103c000004c19000002080004204800041080000000010040880900e08320e4000e01800017010000000000000000002186e02400021c8191c0382100005804000000000000000000181800e00e0832364700008400010010000000000000000080006003800020c819000002000004004000000000000000000
def maskZ : ℕ := 0x1b2887642285b18c4182289c1ba178e18c30ba0000e0df10c16c684fd0000048095b0b21040d0d33c6000000013b630c2080208a2686215903a41801045000168820020b60706081c0b60002d182086164000192341640005a2000082c8001b20602c81e0390100c0c7002418430c50000100200003247c820001be00045c20000160809020080600008a2480002c8012080000c01c03f4100001c0042700c01c000004820180000748201800400000d000300080091a00800800001208060010012080600101b284674a21422024648c99b3ba2080000613831c628000b216c441b9286160a080610a4600d0c80400080c04118a0002c8020b62702085903c17c0c05900016c000db08a07cef8040b20002d88400016c0090600016c0005b0080002d8012000002d81e0340780d00603c070030c220036c000180000000001800000069d3a0301008000200c10400091040060000000000600001c0010700f00203e4080e000000000000000000000000000000000400000000000000000000000000000000000000000000

def block (n i : ℕ) : ℕ := (n >>> (11*i)) &&& 2047

def data (i : ℕ) : Row :=
  ⟨maskX.testBit i, maskY.testBit i, maskXX.testBit i, maskYY.testBit i,
    maskXY.testBit i, block maskU i, block maskV i, block maskZ i⟩

def row (q : Q false) (i : IX) : Row := data (index q i)

def gate (b : F) (n : ℕ) : ℕ := if (show Bool from b) then n else 0

def empty : Row := ⟨1,1,1,1,1,0,0,0⟩

def product (a b : Row) : Row :=
  ⟨a.x * b.x, a.y * b.y,
    a.xx * b.xx * F.bit a.x b.x, a.yy * b.yy * F.bit a.y b.y,
    a.xy * b.xy * F.bit a.x b.y, a.u ^^^ b.u, a.v ^^^ b.v,
    a.z ^^^ b.z ^^^ (gate a.x b.u ^^^ gate a.y b.v)⟩

def reverse (a : Row) : Row :=
  ⟨a.x, a.y, a.xx * F.bit a.x a.x, a.yy * F.bit a.y a.y, a.xy * F.bit a.x a.y,
    a.u, a.v, a.z ^^^ (gate a.x a.u ^^^ gate a.y a.v)⟩

def traverseRows : Edges → Row
  | [] => empty
  | (i,b)::es =>
    let a := readL row i
    product (if b then reverse a else a) (traverseRows es)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem checked : (loops false).all (fun es => decide (traverseRows es = empty)) = true := by
  decide +kernel


/-- A projection takes the parallel computation to an ordinary group word. -/
structure Projection where
  app : Row → U
  unit : app empty = 1
  mul : ∀ a b, app (product a b) = app a * app b
  inv : ∀ a, app (reverse a) = (app a)⁻¹

def xx : Projection where
  app r := ⟨r.x, 1, r.x, 1, r.xx⟩
  unit := rfl
  mul a b := by apply U.eq_of_coords <;> simp [product]
  inv a := by apply U.eq_of_coords <;> simp [reverse]

def yy : Projection where
  app r := ⟨r.y, 1, r.y, 1, r.yy⟩
  unit := rfl
  mul a b := by apply U.eq_of_coords <;> simp [product]
  inv a := by apply U.eq_of_coords <;> simp [reverse]

def xy : Projection where
  app r := ⟨r.x, 1, r.y, 1, r.xy⟩
  unit := rfl
  mul a b := by apply U.eq_of_coords <;> simp [product]
  inv a := by apply U.eq_of_coords <;> simp [reverse]

def bitDot (a n : ℕ) : F := dot a n

@[simp] theorem bitDot_xor (a b n : ℕ) :
    bitDot (a ^^^ b) n = bitDot a n * bitDot b n := dot_xor a b n

@[simp] theorem bitDot_gate (b : F) (a n : ℕ) :
    bitDot (gate b a) n = F.bit b (bitDot a n) := by
  cases b
  · change dot 0 n = (false && dot a n)
    simp
  · rfl

def batch (n : ℕ) : Projection where
  app r := ⟨r.x, r.y, bitDot r.u n, bitDot r.v n, bitDot r.z n⟩
  unit := rfl
  mul a b := by apply U.eq_of_coords <;> simp [product]
  inv a := by apply U.eq_of_coords <;> simp [reverse]

theorem Projection.traverse (p : Projection) (es : Edges) :
    walk (readL fun q i => p.app (row q i)) es = p.app (traverseRows es) := by
  induction es with
  | nil => exact p.unit.symm
  | cons a es ih =>
    obtain ⟨i,b⟩ := a
    cases b <;> simp only [walk, traverseRows, Bool.false_eq_true, ↓reduceIte, p.mul,
      p.inv, ih, readL]

variable (f : B →* Q false) (hf : ∀ i, f (PresentedGroup.of i) = img false i)

abbrev atEdge := edge f reprQ (repr_spec f hf)

theorem realize (p : Projection) :
    ∃ g : f.ker →* U, ∀ q i, g (atEdge f hf q i) = p.app (row q i) := by
  have hflat : Flat f reprQ (fun q i => p.app (row q i)) := by
    apply (flat_iff f hf _).mpr
    intro es hes
    have he : traverseRows es = empty := of_decide_eq_true (List.all_eq_true.mp checked es hes)
    rw [p.traverse, he, p.unit]
  obtain ⟨g, hg⟩ := exists_labels f reprQ (repr_spec f hf) repr_one _ hflat
  exact ⟨g, fun q i => congrFun (congrFun hg q) i⟩

theorem makeLift {x y u v : f.ker →* F} (g : f.ker →* U)
    (h : ∀ q i, let a := atEdge f hf q i
      (g a).x = x a ∧ (g a).y = y a ∧ (g a).u = u a ∧ (g a).v = v a) :
    Lift x y u v := by
  have inj := labels_injective f reprQ (repr_spec f hf) repr_one (G := F)
  have hx : U.X.comp g = x := inj (funext fun q => funext fun i => (h q i).1)
  have hy : U.Y.comp g = y := inj (funext fun q => funext fun i => (h q i).2.1)
  have hu : U.A.comp g = u := inj (funext fun q => funext fun i => (h q i).2.2.1)
  have hv : U.B.comp g = v := inj (funext fun q => funext fun i => (h q i).2.2.2)
  exact ⟨g, fun a => ⟨DFunLike.congr_fun hx a, DFunLike.congr_fun hy a,
    DFunLike.congr_fun hu a, DFunLike.congr_fun hv a⟩⟩

/-- Positions in the two output vectors giving the eleven unit vectors. -/
def probe (k : Fin 11) : ℕ :=
  ([6, 7, 9, 15, 18, 19, 20, 38, 294, 295, 297] : List ℕ).getD k.val 0

theorem probe_ok : ∀ k : Fin 11,
    (if probe k < 288 then (readL row (probe k)).u else (readL row (probe k - 288)).v)
      = 2 ^ k.val := by
  decide +kernel

theorem separate (a b : Fin 2048)
    (hu : ∀ q i, bitDot (row q i).u a.val = bitDot (row q i).u b.val)
    (hv : ∀ q i, bitDot (row q i).v a.val = bitDot (row q i).v b.val) :
    a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 11
  · have he := probe_ok ⟨k, hk⟩
    rw [← dot_bit k a.val, ← dot_bit k b.val]
    change _ = 2 ^ k at he
    rw [← he]
    split
    · exact hu _ _
    · exact hv _ _
  · have hl : 2048 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (i := 11) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hl),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hl)]

end Yes

open Yes in
theorem yesInvariant (f : B →* Q false) (hf : ∀ i, f (PresentedGroup.of i) = img false i) :
    Invariant f.ker := by
  choose g hg using realize f hf
  let x := U.X.comp (g xx)
  let y := U.X.comp (g yy)
  have hx (q i) : x (atEdge f hf q i) = (row q i).x := by
    change (g xx _).x = _
    rw [hg]
    rfl
  have hy (q i) : y (atEdge f hf q i) = (row q i).y := by
    change (g yy _).x = _
    rw [hg]
    rfl
  have good : Good x y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      have h := hx 1 7
      rw [e] at h
      exact (by decide : (1 : F) ≠ (row 1 7).x) h
    · intro e
      have h := hy 1 6
      rw [e] at h
      exact (by decide : (1 : F) ≠ (row 1 6).y) h
    · intro e
      have h := hx 1 7
      rw [e, hy] at h
      exact (by decide : (row 1 7).y ≠ (row 1 7).x) h
    · apply makeLift f hf (g xx)
      intro q i
      dsimp only
      rw [hg, hx]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · apply makeLift f hf (g yy)
      intro q i
      dsimp only
      rw [hg, hy]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · apply makeLift f hf (g xy)
      intro q i
      dsimp only
      rw [hg, hx, hy]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨x, y, good, fun i => (U.A.comp (g (batch i.val)), U.B.comp (g (batch i.val))), ?_, ?_⟩
  · intro a b e
    apply separate a b
    · intro q i
      have h := DFunLike.congr_fun (congrArg Prod.fst e) (atEdge f hf q i)
      change (g (batch a.val) _).u = (g (batch b.val) _).u at h
      rw [hg, hg] at h
      exact h
    · intro q i
      have h := DFunLike.congr_fun (congrArg Prod.snd e) (atEdge f hf q i)
      change (g (batch a.val) _).v = (g (batch b.val) _).v at h
      rw [hg, hg] at h
      exact h
  · intro j
    apply makeLift f hf (g (batch j.val))
    intro q i
    dsimp only
    refine ⟨?_, ?_, rfl, rfl⟩
    · rw [hg, hx]; rfl
    · rw [hg, hy]; rfl

end Braid

namespace Braid
namespace Tables

def free : List ℕ :=
  [6,7,9,12,13,15,17,18,19,20,23,38]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def mask : List ℕ :=
  [0,0,0,0,0,0,1,2,0,4,0,0,8,16,0,32,26,64,128,256,512,0,0,1024,257,2,0,132,256,673,41,16,1185,288,26,33,0,1024,2048,0,0,3072,769,35,0,132,1185,2176,8,144,3136,897,187,64,0,1280,2560,0,0,2048,513,163,0,61,1441,2624,136,16,2176,641,130,128,68,0,0,24,0,0,129,70,0,0,0,0,16,80,0,160,30,0,196,256,545,57,64,1057,385,70,0,225,256,640,49,80,1152,416,127,0,68,1152,2081,152,128,3072,769,103,0,128,1176,2048,144,80,3200,824,191,128,68,1408,2721,57,225,2176,513,231,161,249,1432,2712,8,200,2072,568,70,152,0,0,0,64,0,0,1,2,0,68,97,192,72,80,0,65,90,64,128,256,512,33,0,1024,257,2,0,165,353,704,8,49,1024,321,59,33,0,1024,2048,64,128,3072,769,35,0,68,1121,2273,72,208,3136,833,123,64,161,1280,2560,128,152,2048,513,2,0,37,1377,2688,8,49,2081,577,154,128,68,0,161,24,64,0,129,70,0,64,0,152,16,80,128,160,94,0,196,256,545,57,97,1152,385,70,0,192,256,512,49,80,1048,416,94,0,68,1057,2081,24,192,3072,928,103,0,64,1152,2176,16,208,3072,800,127,128,229,1313,2560,0,192,2081,672,70,161,225,1408,2560,49,80,2176,544,94,152]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def forms : List ℕ :=
  [2253036764299264,79228162514264337593543950592,2535301200751606708172759236608,154742514136308671817220104,9761001938828117409205637922497050158564864,340365565444360805129717976650087399680,43875245733858878907544687053572671232,179893773400096167601702002720682721414144,160951547920213269803682496640,37778936934867096682496,2379939725673789606273762721792,696898328993140726107981470182046072569924,412451110912,1393796658193125295199636947338930832801792,10386336272417454340470448587136,2383804688258891440149738460616998258176,1470790495065244816751198216,43600018212251038040472775086751171123191,94447348797692662775808,33256044932340565806441830857318325584981,37227477217811311373104763728087634003,10636425981288396577673724622276546814,9230694715811282952,387012178807560321521156164,2596785871768233983062960878817459,3045377838347682435162032504290692199976952,154874228344283169236604285509567636619628,370720494898844433295995933290449193637631,11503277128097453411813699250958887125581,6443140013112614468319644374324385045959,199393952144307168732769761043327762901,2707145675768718570380986359463514271,109060952560929844217306891123704201245,6498615601128278117287371189813280,1111902283241941650601787494491,5399020974027873107535413086276195199,558853269601492629002686796123,1025410229784402812658405623,288156617608926381244496,9986618999568895270908398587975,5067374449475584,28402233935800977248307,116075824657290082206171173,32293346245856985116]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def linCert0 : List (List ℕ) :=
  [[8],
  [2],
  [6],
  [1],
  [9],
  [4],
  [768],
  [769],
  [16],
  [770],
  [1,3],
  [1,7],
  [771],
  [772],
  [1,5],
  [773],
  [1,9,32,52,53,54,55,74,76,77,145,168,216,239,769,771,772],
  [774],
  [775],
  [776],
  [777],
  [2,19],
  [2,27],
  [778],
  [2,45,768,776],
  [2,8,10,47,769],
  [2,18],
  [1,2,3,9,10,11,35,40,43,44,46,47,48,49,53,54,58,63,66,67,69,70,71,72,76,77,79,82,86,92,93,96,99,100,102,105,109,115,116,119,122,123,124,132,135,140,146,147,155,158,163,169,170,178,191,193,201,214,219,223,242,246,262,266,285,289,770,775]]

def linCert1 : List (List ℕ) :=
  [[1,2,3,35,37,40,44,45,47,49,63,68,73,77,83,89,109,119,123,135,155,170,178,201,219,231,776],
  [1,2,4,5,10,32,35,40,45,47,50,54,63,67,68,69,86,89,93,94,95,96,102,115,117,118,132,136,158,159,170,186,188,191,193,209,219,223,262,269,768,773,775,777],
  [2,18,40,44,45,48,63,66,71,72,73,76,77,78,89,95,112,117,118,122,132,135,137,147,163,168,186,193,201,209,214,239,285,768,771,773],
  [1,3,8,26,36,37,40,43,46,47,49,51,53,58,59,60,62,66,68,71,72,73,74,76,77,79,82,89,93,94,96,99,100,101,102,105,109,112,115,122,124,132,137,140,146,147,155,163,169,191,214,216,221,223,230,233,235,242,243,244,246,258,262,285,289,772],
  [1,2,6,7,10,32,35,43,46,47,48,50,54,55,63,67,72,73,76,78,79,82,90,93,94,96,99,101,105,109,113,115,117,123,124,125,127,132,136,137,142,146,148,150,158,159,160,163,165,173,178,184,187,192,193,196,207,210,214,215,218,219,222,241,245,246,264,266,268,269,285,287,289,291,768,773,775,778],
  [2,35,37,40,44,45,47,49,63,73,77,83,89,109,119,123,135,155,170,178,201,219,231,773,776],
  [3,11,32,52,53,54,55,70,74,76,77,145,168,216,239,769,771,772],
  [1,2,19,40,43,48,49,50,53,54,63,67,68,71,89,94,95,99,101,112,118,124,140,145,155,158,160,170,178,186,191,209,216,262,768,773],
  [4,12],
  [2,4,44,48,78,86,89,132,135,170,778],
  [779],
  [4,5,37,39,42,45,46,48,51,53,54,55,58,59,60,64,66,67,68,71,76,77,80,83,84,86,87,89,94,97,98,99,100,101,104,105,107,109,110,111,115,117,118,119,122,124,127,132,134,137,142,144,145,146,147,149,152,155,160,166,172,173,175,177,184,185,188,191,192,193,195,196,198,199,200,202,207,208,212,218,220,221,225,227,228,239,241,242,244,245,253,256,257,262,266,268,269,271,272,273,274,276,283,285,291],
  [4,13]]

def linCert2 : List (List ℕ) :=
  [[2,6,16,18,32,43,48,49,124,140,778,779],
  [2,6,45,86,768,776,777],
  [1,2,3,4,8,12,35,37,39,40,42,43,44,45,48,50,51,55,58,59,60,64,79,80,82,84,87,90,93,94,95,97,98,101,104,107,109,111,112,113,122,125,127,132,134,135,136,137,142,144,148,149,150,152,155,158,159,165,166,170,172,177,178,186,187,188,192,193,195,198,199,200,201,202,207,208,209,210,212,214,215,216,219,220,221,222,225,227,228,239,242,244,246,253,256,257,268,271,273,276,283,287,289,768,769,773],
  [4,20],
  [1,2,5,9,10,13,32,34,35,36,40,42,45,48,49,50,51,52,53,55,57,60,63,64,66,67,68,71,73,74,76,77,79,81,82,83,85,87,88,89,93,94,95,97,98,100,101,102,103,105,106,110,111,117,120,122,124,128,134,137,142,144,146,147,149,151,152,160,165,166,169,173,176,178,184,186,191,192,193,196,198,201,202,208,209,212,214,215,218,220,221,222,223,224,225,227,228,230,231,233,234,235,239,241,242,243,244,246,247,253,256,257,262,264,267,270,271,273,276,281,282,283,285,289,291,293,770,775],
  [1,2,3,5,6,7,10,32,35,43,46,47,48,50,54,55,63,71,72,73,76,78,79,82,90,93,94,96,99,105,112,113,115,117,123,124,125,127,132,136,137,142,146,148,150,155,159,160,163,165,173,178,184,187,192,196,207,210,214,215,218,219,222,241,245,246,264,266,268,269,285,287,289,291,768,773,775,778],
  [2,4,5,10,18,19,35,37,39,40,43,48,49,52,55,58,62,69,72,73,74,78,79,82,87,88,89,90,92,94,97,98,100,106,110,111,113,116,117,119,120,122,124,125,127,132,136,137,142,144,145,146,148,150,155,159,160,163,165,166,173,184,187,191,192,196,201,207,210,215,218,219,220,222,230,231,233,234,235,239,241,242,243,245,246,253,256,257,258,262,264,268,282,285,287,289,291,775,779],
  [1,4,5,33,34,36,38,41,42,43,44,45,46,47,49,51,52,56,57,61,62,63,69,71,72,73,74,77,81,83,84,85,86,87,90,95,97,98,99,102,103,105,106,107,110,111,112,113,116,117,119,121,122,124,125,126,130,131,132,133,134,136,138,140,143,144,145,146,147,148,150,152,153,154,155,156,159,160,161,163,165,166,169,172,175,177,178,182,185,187,188,191,193,195,198,199,200,201,202,205,208,210,212,215,216,218,221,222,223,226,227,228,232,235,238,241,243,244,248,249,253,255,256,257,263,264,266,267,270,271,273,274,276,280,281,283,287,293,295,771]]

def linCert3 : List (List ℕ) :=
  [[1,2,5,8,10,12,32,37,39,42,43,44,49,52,54,55,58,59,62,64,79,80,82,83,84,85,86,87,88,89,90,92,94,97,98,100,101,102,104,105,106,107,109,110,111,113,115,116,117,118,120,122,125,127,132,134,135,142,144,148,149,150,152,155,158,165,166,172,177,187,191,192,193,195,198,199,200,202,207,208,210,212,214,215,219,220,222,223,225,227,228,230,231,233,234,239,243,246,253,256,257,258,262,267,268,271,273,276,281,282,283,285,287,289,772,775],
  [1,2,4,5,6,18,32,37,39,43,46,47,48,52,53,55,58,62,66,68,69,72,74,76,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,124,140,144,147,160,163,166,170,186,193,201,209,214,216,220,230,231,233,234,235,239,242,243,253,256,257,258,266,269,282,774,778,779],
  [4,5,7,10,32,37,44,49,50,54,67,68,69,73,77,83,86,93,94,95,96,102,115,117,118,119,123,132,135,136,155,158,159,178,186,188,191,193,201,209,223,231,262,269,768,775,776,777],
  [1,3,5,10,13,35,40,45,48,49,50,51,52,55,60,62,77,83,85,86,88,89,92,93,95,100,102,105,106,110,112,115,116,117,118,120,136,137,144,145,159,166,168,170,178,186,188,191,201,209,221,223,230,231,233,234,239,242,243,244,258,262,267,281,282,285,768,769,771,772,773,775],
  [1,5,17,21,35,37,44,47,49,50,54,55,63,66,73,77,83,86,89,96,100,112,117,118,119,123,132,135,147,170,193,201,209,219,231,774],
  [6,14],
  [4,40,44,45,48,78,89,132,135,137,170,776,778],
  [2,6,16,18,35,37,40,44,47,49,78,83,86,89,132,135,170,178,219,231,777,779],
  [6,23],
  [6,31],
  [4,6,35,37,40,44,47,49,83,86,94,95,132,135,178,186,219,231,779],
  [6,40,768,777],
  [1,3,6,8,10,14,35,39,43,46,47,48,49,51,53,55,57,58,59,60,63,69,72,73,76,78,80,81,83,84,85,86,87,92,93,94,95,97,102,103,104,107,108,109,111,112,116,118,123,128,129,130,134,136,137,142,144,146,150,152,159,160,163,166,170,172,173,175,177,178,180,184,186,191,192,193,195,198,199,200,201,208,216,218,219,220,221,222,223,227,230,231,239,244,247,253,256,257,262,266,267,268,269,270,273,276,281,282,285,287,290,291,293,768,769,773,775]]

def linCert4 : List (List ℕ) :=
  [[6,22],
  [2,3,7,8,9,15,33,36,45,46,47,49,51,52,55,58,60,63,64,65,69,71,76,79,81,82,89,93,94,95,96,102,104,106,109,112,113,115,116,119,122,123,125,142,146,150,152,160,165,182,186,191,192,193,208,209,210,212,215,221,223,231,238,242,243,246,249,251,258,266,269,280,282,285,287,291,768,770,771,772,773],
  [1,3,5,6,7,10,32,37,40,43,44,45,46,48,49,50,54,55,63,71,72,76,77,78,79,82,83,89,90,93,94,96,99,105,112,113,115,117,119,124,125,127,132,135,136,137,142,146,148,150,159,163,165,170,173,184,187,192,196,201,207,210,214,215,218,222,231,241,245,246,264,266,268,269,285,287,289,291,768,773,775,776,778],
  [1,2,7,18,32,35,39,40,44,45,49,50,52,53,54,55,58,62,63,71,72,74,77,78,79,82,83,87,88,90,92,93,94,97,98,99,102,106,110,111,112,113,115,116,120,122,123,125,127,132,135,137,140,142,144,146,148,150,163,165,166,170,173,178,184,187,188,191,192,193,196,207,210,215,216,218,219,220,222,223,230,233,234,235,239,241,242,243,245,246,253,256,257,258,262,264,268,269,282,285,287,289,291,774,777,779],
  [1,2,7,10,22,33,35,40,44,46,47,55,63,66,68,69,72,77,79,82,86,92,93,100,102,105,109,115,117,118,119,122,123,135,142,146,147,155,160,163,168,169,170,178,182,191,192,214,219,223,239,246,262,266,285,289,771,775],
  [1,7,8,30,32,35,39,40,42,43,45,46,47,50,52,56,57,62,64,66,69,71,73,77,78,80,81,84,87,88,90,95,96,97,103,104,106,107,108,109,110,111,119,120,122,123,127,128,130,134,144,145,147,148,150,152,160,165,166,172,173,175,177,180,184,187,188,195,198,199,200,201,205,207,208,209,215,216,218,220,221,222,226,227,228,233,234,239,247,253,256,257,258,262,264,266,270,273,276,287,289,290,291,293,772],
  [2,4,7,10,18,19,39,40,43,44,47,48,50,52,54,55,58,62,63,69,72,74,77,78,79,82,83,86,87,88,90,92,94,96,97,98,106,110,111,112,113,116,118,120,122,123,124,125,127,135,136,137,142,144,145,146,148,150,155,159,160,163,165,166,170,173,184,187,191,192,193,196,207,209,210,215,218,220,222,230,233,234,235,239,241,242,243,245,246,253,256,257,258,262,264,268,282,285,287,289,291,775,779]]

def linCert5 : List (List ℕ) :=
  [[2,4,5,7,10,32,35,40,45,47,50,54,67,68,69,86,89,93,94,95,96,102,115,117,118,132,136,158,159,170,186,188,191,193,209,219,223,262,269,768,775,777],
  [2,7,8,10,15,32,37,42,43,44,50,51,52,53,54,55,56,57,58,60,62,64,67,68,72,74,77,78,80,81,83,84,85,88,90,94,95,96,98,100,102,103,104,106,107,108,109,110,112,117,120,122,123,127,128,130,134,135,136,144,148,150,152,158,159,160,163,165,166,170,172,173,175,177,180,187,191,195,198,199,200,205,207,209,212,214,215,218,222,223,226,227,228,233,234,235,244,247,258,264,267,269,270,273,276,281,285,287,289,290,291,293,769,775],
  [2,7,10,23,32,35,44,45,47,48,53,56,66,71,72,76,77,93,94,95,119,122,135,137,145,147,155,163,165,170,178,205,215,216,219,775],
  [8,9,16,17,35,36,50,54,58,73,77,96,100,105,119,123,219,242,269,289,770,774],
  [8,10],
  [8,30],
  [9,37,39,46,47,49,52,53,58,62,66,68,69,72,77,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,144,147,160,163,166,168,170,186,193,201,209,214,216,220,230,231,233,234,235,242,243,253,256,257,258,266,269,282,771,772],
  [8,17],
  [8,28],
  [8,35,768,775],
  [9,16,17,35,36,37,50,54,58,73,77,96,100,105,119,123,219,242,269,289,769,770,774],
  [8,24],
  [9,17,36],
  [9,11],
  [9,31,37,41,42,44,46,47,49,51,52,55,56,57,58,60,63,67,68,69,71,72,74,77,78,79,80,82,84,86,90,94,95,96,98,99,102,103,106,107,108,117,123,124,127,128,130,134,135,137,140,145,146,148,150,152,158,163,165,169,170,172,173,175,177,180,184,187,188,191,193,195,198,199,200,201,205,207,208,209,214,215,218,219,220,222,223,226,227,228,230,235,238,242,244,246,247,258,262,264,266,269,270,273,276,280,287,290,291,293],
  [1,9,32,37,39,46,47,49,51,52,54,55,58,62,66,68,69,72,74,76,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,144,145,147,160,163,166,170,186,193,201,209,214,220,230,231,233,234,235,239,242,243,253,256,257,258,266,269,282,772]]

def linCert6 : List (List ℕ) :=
  [[8,9,16,17,35,36,50,54,58,59,73,77,96,100,105,119,123,219,242,269,289,772,774],
  [9,29],
  [1,2,3,9,10,11,35,40,43,44,46,47,48,49,53,54,63,66,67,69,70,71,72,76,77,79,82,86,92,93,96,99,100,102,105,109,115,116,119,122,123,124,132,135,140,146,147,155,158,163,169,170,178,191,193,201,214,219,223,242,246,262,266,285,289,773,775],
  [1,17,32,36,52,53,54,55,60,74,76,77,145,168,216,239,769,770,771,772],
  [9,25],
  [2,9,17,18,35,36,37,44,47,49,50,54,58,73,77,78,83,86,89,96,100,105,119,123,132,135,170,219,231,242,269,289,770,774,775],
  [2,8,10,47,93,776],
  [1,3,4,10,28,33,34,36,40,41,42,43,48,49,52,53,56,57,58,60,61,63,66,68,73,76,78,79,81,82,84,85,86,87,88,90,92,95,96,97,99,101,102,103,104,105,106,107,108,109,111,112,113,118,119,120,121,122,123,124,125,126,127,129,132,133,134,135,138,142,143,145,148,149,151,152,153,154,156,160,161,168,172,177,178,182,184,187,191,192,195,199,200,202,205,207,209,210,212,214,218,219,222,223,226,227,228,231,232,233,234,235,238,239,241,246,248,249,253,255,256,257,258,262,263,267,268,270,273,274,276,280,283,290,291,293,294,768,773,777],
  [1,2,3,8,10,27,35,36,37,39,43,45,47,48,49,50,51,53,54,59,60,63,67,68,69,73,74,77,79,82,83,85,86,89,93,94,95,99,102,112,115,117,118,119,123,124,132,140,146,158,168,169,170,186,191,201,209,219,220,221,223,235,244,246,253,256,258,262,267,269,281,768,771,772,773],
  [1,3,10,17,35,36,40,43,46,47,49,50,53,66,67,68,69,71,72,76,77,79,82,89,93,94,99,102,115,119,122,123,124,132,137,140,146,147,158,163,169,191,193,214,219,223,246,262,269,285,774],
  [1,3,6,10,30,35,39,42,44,47,49,52,54,57,59,62,64,72,73,77,78,79,80,82,84,85,86,87,88,92,94,97,98,99,101,102,103,106,107,109,110,111,112,113,115,116,119,120,122,123,124,125,127,128,129,134,135,137,140,142,144,149,155,160,163,165,166,170,172,173,175,177,184,185,188,191,192,195,199,200,201,202,207,209,210,212,214,215,218,220,222,223,227,228,230,233,234,239,243,246,247,253,256,257,258,262,266,267,268,269,271,273,276,281,282,283,285,291,293,768,773,778]]

def linCert7 : List (List ℕ) :=
  [[2,8,45,81,768,775,776],
  [8,9,10,17,18,35,36,37,44,49,50,54,58,73,77,78,86,89,96,100,105,119,123,132,135,170,219,231,242,269,289,769,770,774],
  [10,26],
  [3,10,11,17,19,36,37,46,49,54,66,68,69,70,72,73,76,79,82,83,92,93,94,95,102,105,109,112,115,116,118,122,145,146,147,160,163,169,170,186,193,201,209,214,216,223,231,246,266,285,289,768,773,774,775],
  [2,9,11,35,37,40,44,45,47,49,63,68,70,73,77,83,89,109,116,119,123,135,155,170,178,201,219,231,776],
  [4,10,11,29,32,37,39,40,42,43,45,46,50,52,55,58,59,61,62,64,66,67,68,69,72,78,80,81,83,84,86,87,88,92,93,94,96,97,99,100,104,106,107,108,109,111,116,120,122,123,126,128,132,134,137,140,144,146,147,149,150,153,154,155,160,163,165,166,170,172,173,177,178,188,193,195,196,199,200,202,209,212,214,215,218,219,220,225,227,228,230,231,233,234,239,241,243,245,256,257,258,262,264,273,274,276,281,283,285,287,290,294,775,777],
  [2,3,8,11,26,32,35,39,40,45,46,47,48,50,52,54,55,58,62,63,66,67,69,70,71,72,74,76,83,85,86,87,88,95,96,97,98,100,101,105,109,110,111,117,118,119,120,121,122,123,137,144,145,147,155,158,163,166,170,186,201,209,214,219,220,230,233,234,235,239,242,243,253,256,257,258,267,269,281,285,289,768,772,773],
  [2,8,11,17,35,36,43,44,45,46,48,49,50,53,63,66,69,70,72,76,77,79,82,92,99,102,105,112,116,117,119,122,123,124,135,140,146,147,155,160,163,169,170,191,214,219,223,246,262,266,285,772,774],
  [6,10,11,31,35,36,40,41,43,44,45,46,50,53,55,56,63,64,67,70,72,84,85,86,87,88,92,93,95,96,97,100,101,102,107,108,109,110,111,112,116,117,120,124,127,129,130,132,136,144,145,146,149,152,155,159,160,163,165,166,170,172,173,176,177,178,180,184,185,191,193,195,196,198,199,200,202,205,207,208,212,215,218,221,222,223,225,226,233,234,238,239,241,242,243,245,248,253,256,257,258,262,266,267,269,270,271,280,281,282,283,285,289,290,291,775,778]]

def linCert8 : List (List ℕ) :=
  [[1,3,9,10,11,37,43,45,46,48,53,54,58,66,67,69,70,71,72,73,76,79,82,83,86,89,92,93,96,99,100,102,104,105,115,116,122,124,132,140,146,147,158,163,169,191,193,214,223,231,242,246,262,266,285,289,773,775,776],
  [1,2,3,9,11,17,19,32,35,36,37,40,43,44,47,48,52,54,55,58,63,67,68,70,71,73,74,76,83,86,94,95,96,99,100,106,112,118,119,123,124,132,135,140,155,158,160,168,178,186,191,209,219,231,239,242,262,768,769,770,771,772,773,774],
  [11,27,35,36,37,39,43,45,48,49,50,51,53,54,59,60,63,66,69,70,72,74,76,78,79,82,86,89,92,99,102,105,112,116,117,119,122,123,124,132,140,146,147,155,160,163,169,191,214,219,220,221,223,235,239,244,246,253,256,258,262,266,285],
  [9,12,17,20,35,36,39,42,43,44,46,48,49,50,52,53,54,55,59,62,64,66,68,69,71,76,77,80,84,85,86,87,88,89,92,93,94,95,97,98,101,104,105,106,107,110,111,112,116,119,120,122,127,129,134,135,140,142,144,146,147,149,152,158,160,166,172,173,175,177,178,184,185,186,188,192,193,195,196,198,199,200,202,207,208,209,212,218,220,225,227,228,230,233,234,239,241,242,243,245,253,256,257,258,266,267,268,269,271,273,276,281,282,283,289,291,770,774],
  [6,10,12,14,37,40,42,45,46,47,48,49,50,53,57,63,64,69,72,73,76,79,81,82,83,85,89,90,92,98,101,102,103,108,113,116,118,122,123,125,127,128,129,130,139,146,148,149,155,158,160,163,165,170,173,175,180,184,187,188,191,202,207,209,210,212,214,215,218,223,225,228,230,231,242,246,247,262,266,267,269,270,271,281,282,283,285,289,290,291,293,775,778],
  [1,2,3,4,10,12,18,33,34,36,39,41,42,44,45,46,47,48,52,54,55,56,57,58,60,61,62,63,66,67,68,69,72,73,74,78,79,82,83,84,85,88,89,90,95,96,99,103,106,107,112,116,120,121,123,126,129,130,132,133,134,136,137,138,140,142,143,144,145,147,148,150,151,153,154,158,159,160,163,165,166,168,169,170,172,173,177,178,180,182,184,185,187,188,192,195,198,199,200,201,205,208,215,216,218,219,220,222,224,226,227,228,231,233,234,238,241,242,243,246,248,249,255,262,263,266,267,268,271,273,274,276,280,282,285,287,291,293,294,768,773,779]]

def linCert9 : List (List ℕ) :=
  [[2,8,10,12,13,32,42,43,44,46,47,53,54,55,59,64,66,68,69,72,74,76,77,79,80,82,83,84,85,86,89,90,93,95,96,101,102,104,107,112,113,117,119,123,125,127,132,134,135,142,147,148,149,150,152,155,158,160,163,165,166,168,170,172,177,186,187,191,192,195,198,199,200,201,202,207,208,209,210,212,215,216,219,222,223,225,227,228,235,239,242,246,262,266,267,268,269,271,273,276,281,283,285,287,289,771,772,775],
  [2,10,12,21,32,35,36,43,44,45,47,48,53,54,55,63,66,71,72,73,76,90,93,94,95,96,100,112,113,115,117,124,125,127,128,135,137,142,147,148,152,155,163,169,173,186,187,188,192,196,198,207,208,210,218,219,222,241,245,264,268,775],
  [2,4,6,8,12,18,32,43,44,48,49,78,86,89,124,130,132,135,140,170,778,779],
  [2,4,12,14,45,86,127,768,776,777],
  [1,2,3,8,9,12,17,20,36,37,40,45,46,49,51,52,53,54,58,60,62,66,68,69,71,76,77,79,82,85,86,88,89,90,92,105,106,109,110,113,116,119,120,125,132,136,137,140,146,147,148,150,155,159,160,165,170,173,175,184,185,187,196,201,210,214,215,216,218,219,221,222,230,233,234,241,243,244,245,246,258,266,267,269,281,282,287,291,768,769,770,773,774],
  [12,28,32,33,34,36,40,41,42,45,46,50,54,56,57,60,61,63,66,68,71,73,74,81,83,84,87,88,90,92,93,95,97,98,100,102,103,105,107,109,111,113,115,117,118,119,120,121,122,123,125,126,127,129,130,133,134,135,136,138,140,142,143,145,146,148,151,152,153,154,155,156,159,161,168,169,172,177,182,184,187,188,191,192,193,195,199,200,202,205,207,209,210,212,214,218,219,222,223,226,227,228,230,231,232,233,234,235,238,239,241,242,248,249,253,255,256,257,258,263,268,270,271,273,274,276,280,281,283,289,291,293,294],
  [2,10,13,21,32,35,36,43,44,45,47,48,53,54,55,63,66,71,72,73,76,90,93,94,95,96,100,112,113,115,117,124,125,127,135,137,142,147,148,152,155,163,169,173,186,187,188,192,196,198,207,208,210,218,219,222,241,245,264,268,775]]

def linCert10 : List (List ℕ) :=
  [[6,8,10,13,15,37,40,42,44,45,46,47,49,50,53,55,56,57,58,63,64,67,68,71,73,74,76,79,80,81,82,84,86,89,92,98,99,103,104,107,108,109,112,113,116,117,118,122,124,125,128,130,132,134,135,136,142,145,146,152,155,158,159,162,168,172,175,177,180,184,186,188,192,195,196,198,199,200,201,205,210,212,219,221,226,227,228,230,231,235,239,241,242,243,245,246,247,262,266,268,270,273,276,282,285,290,293,771,772,775,778],
  [4,11,13,18,32,33,34,36,41,44,48,49,50,54,56,57,58,59,60,61,63,64,67,73,74,76,77,78,79,80,82,83,85,86,87,92,95,97,98,103,104,106,110,111,113,115,118,119,124,125,126,127,129,130,132,133,136,138,145,146,149,151,152,153,154,155,159,168,173,180,182,184,185,188,193,202,205,207,210,212,216,218,224,225,226,230,231,238,239,241,246,248,249,253,255,256,257,258,262,266,267,274,280,282,283,289,291,293,294,779],
  [1,2,8,10,12,13,42,43,44,46,47,53,59,64,66,68,69,72,74,76,79,80,82,83,84,85,86,89,90,93,95,96,101,102,104,107,112,113,117,119,123,125,127,132,134,135,142,143,145,147,148,149,150,152,155,158,160,163,165,170,172,177,186,187,191,192,195,198,199,200,201,202,207,208,209,210,212,215,219,222,223,225,227,228,235,242,246,262,266,267,268,269,271,273,276,281,283,285,287,289,772,775],
  [8,13,17,20,34,37,40,42,45,46,49,51,52,55,57,58,60,63,64,67,69,73,74,81,85,87,88,89,90,94,97,98,101,103,105,106,109,110,111,112,113,115,118,119,120,122,124,125,128,129,132,134,137,140,142,144,148,149,150,152,155,166,169,175,176,185,187,188,192,193,198,201,202,208,210,212,219,220,221,224,225,227,228,230,233,234,235,239,243,244,245,247,253,256,257,264,266,267,269,270,271,273,276,281,282,283,287,289,293,772,774],
  [4,6,9,10,13,18,34,35,36,37,39,40,42,43,45,46,47,49,50,51,57,58,60,62,63,64,69,71,72,73,77,79,81,82,83,85,89,92,96,102,103,115,116,117,118,119,123,128,134,137,140,142,146,149,151,152,153,155,158,163,165,169,170,173,176,178,184,191,192,193,196,198,202,208,212,215,216,218,221,222,223,224,225,227,228,241,244,246,247,258,262,264,266,267,269,270,271,273,276,281,283,285,289,291,293,775,778,779]]

def linCert11 : List (List ℕ) :=
  [[1,3,4,8,13,15,33,34,35,37,40,42,44,46,47,48,49,53,54,57,58,65,66,74,85,86,87,88,93,94,95,97,98,100,101,102,103,104,105,109,110,111,112,113,116,118,120,124,125,128,132,134,135,136,137,144,147,149,151,155,158,159,166,169,173,176,182,184,186,188,191,193,196,198,202,209,210,214,218,220,222,223,224,225,227,228,230,231,233,234,235,238,239,241,244,247,249,251,253,256,257,258,264,266,267,270,271,273,276,280,281,283,287,289,293,771,772,773,776,777],
  [3,9,10,13,21,34,35,42,43,44,45,47,48,54,55,57,62,64,67,68,72,74,79,81,82,86,87,90,92,93,95,96,97,98,100,101,103,111,113,116,117,118,122,125,127,128,134,135,136,137,145,146,148,149,151,152,155,159,160,163,165,168,170,176,184,186,187,193,202,207,210,212,214,215,219,220,224,225,227,228,235,245,246,247,253,256,257,258,268,270,271,273,276,283,289,291,293,768,769,770,771,772,773,775],
  [2,10,13,29,32,34,36,37,40,43,44,45,47,49,51,54,55,57,59,60,61,66,73,74,79,80,81,82,84,85,86,87,88,92,96,97,99,102,103,104,107,108,109,111,112,116,118,120,122,124,135,137,140,142,144,147,150,151,152,154,155,166,169,170,172,176,177,184,188,191,192,193,195,198,199,200,208,209,214,216,220,221,222,223,224,230,233,234,239,243,244,245,246,247,253,256,257,267,269,270,271,274,281,282,287,290,291,293,775],
  [9,14,17,22,35,36,39,40,44,47,52,53,55,57,59,62,66,67,69,71,72,73,77,78,79,80,81,82,84,87,88,96,97,103,104,105,106,107,108,110,111,112,113,115,117,119,120,123,124,125,128,130,132,134,135,136,142,144,146,147,152,155,158,159,163,165,166,170,172,177,180,188,192,195,196,198,199,200,208,209,210,214,215,220,227,233,234,239,241,243,245,246,247,253,256,257,258,268,269,270,273,276,285,290,293,770,774],
  [2,6,10,12,14,37,42,46,47,48,49,50,53,57,63,64,69,72,73,76,79,81,82,83,85,86,89,90,92,98,101,102,103,108,113,116,118,122,123,125,127,128,129,130,137,146,148,149,155,158,160,163,165,170,173,175,180,184,185,187,188,191,202,207,209,210,212,214,215,218,223,225,228,230,231,242,246,247,262,266,267,269,270,271,281,282,283,285,289,290,291,293,775,776,778]]

def linCert12 : List (List ℕ) :=
  [[1,2,3,8,10,14,18,34,35,40,41,43,45,49,55,56,57,58,60,62,63,64,66,67,69,70,71,72,74,77,78,83,84,85,86,93,96,99,100,102,105,106,115,116,117,118,119,122,126,127,128,130,132,134,135,136,137,140,142,145,149,150,151,153,155,157,158,159,163,170,172,173,175,176,177,186,188,189,191,192,193,196,201,203,205,209,212,216,217,218,219,220,221,222,223,224,226,227,230,238,241,243,244,245,247,248,250,253,258,261,262,264,266,267,268,271,276,280,283,285,287,290,294,302,768,773,775,777,779],
  [1,2,3,8,14,31,32,33,40,41,44,45,49,50,51,52,54,57,58,59,62,65,67,69,70,71,74,80,83,84,85,86,88,89,90,92,93,94,98,100,101,103,105,107,108,109,110,112,117,118,120,123,124,126,127,128,129,130,132,134,135,142,146,148,153,155,158,160,172,175,177,178,179,180,182,187,190,192,193,195,196,198,199,200,203,207,209,214,221,227,231,233,234,235,241,243,244,245,247,249,251,253,258,264,266,267,269,270,273,276,282,287,289,290,291,294,768,771,772,773],
  [3,7,10,14,17,35,36,37,39,45,50,52,53,54,55,58,62,68,69,72,74,77,79,82,86,87,88,89,90,94,97,98,99,100,105,106,109,110,111,112,113,117,120,122,123,125,127,136,137,140,142,144,146,148,150,159,160,163,165,166,173,176,178,184,187,192,195,196,201,207,210,215,216,218,219,220,222,230,231,233,234,235,239,241,243,245,246,253,256,257,258,264,266,268,269,282,285,287,291,768,773,774,775],
  [2,4,14,18,35,37,45,47,48,49,78,83,86,89,95,137,170,176,178,186,219,231,775,779],
  [4,12,14,40,173,768,777],
  [1,3,8,9,10,14,17,22,36,40,43,44,46,48,49,51,52,58,60,62,63,66,67,71,76,77,79,82,83,85,86,88,92,93,94,95,96,102,105,106,109,110,113,115,116,117,118,119,120,124,125,129,132,135,137,147,150,155,158,160,165,173,178,184,186,188,191,193,196,201,209,210,214,215,216,218,219,221,222,223,230,231,233,234,241,243,244,245,246,258,262,266,267,281,282,287,291,768,769,770,773,774,775]]

def linCert13 : List (List ℕ) :=
  [[1,3,10,14,30,32,35,36,37,39,40,43,46,50,51,52,54,55,59,60,66,68,69,71,73,76,78,81,83,86,87,88,89,92,93,96,97,98,99,105,106,109,110,111,113,115,116,117,120,123,124,125,127,129,130,132,144,146,147,150,155,160,165,166,169,170,173,175,184,185,188,193,196,202,207,210,214,215,218,219,220,221,222,233,234,239,241,244,245,253,256,257,268,269,270,273,282,287,291,768,773,775],
  [3,8,10,15,17,23,36,37,42,44,47,48,49,50,53,54,55,57,58,64,69,71,74,76,77,78,80,81,84,92,95,96,98,100,102,103,104,105,107,108,109,112,115,116,117,118,119,123,124,128,130,132,134,135,136,137,142,150,159,160,168,172,175,177,180,186,188,191,192,193,195,196,199,200,201,212,214,216,219,221,223,226,227,228,230,231,235,239,241,242,243,245,247,268,270,273,276,282,287,289,290,291,293,768,771,772,773,774,775],
  [2,6,8,10,13,15,35,42,46,50,53,55,56,57,58,63,64,67,68,71,74,76,77,79,80,81,82,83,84,86,92,98,99,103,104,107,108,109,112,113,116,117,118,119,122,123,124,125,128,130,132,134,136,142,145,146,152,158,159,160,168,170,172,175,177,178,180,184,186,188,192,195,196,198,199,200,205,208,210,212,221,226,227,228,230,235,239,241,242,243,245,246,247,262,266,268,270,273,276,282,285,290,293,771,772,775,776,778],
  [8,9,10,15,18,35,47,48,49,50,52,57,58,59,63,66,68,71,76,78,80,84,85,89,92,94,98,100,101,103,105,106,107,108,115,116,117,119,122,123,124,127,128,129,132,134,140,142,146,147,149,150,152,155,160,168,170,172,173,175,177,178,180,184,185,186,188,192,195,198,199,200,202,207,208,214,216,218,222,227,238,239,240,242,243,247,262,268,269,271,273,279,281,285,287,290,291,293,771,772,775,777,779],
  [1,15,30,32,35,39,42,45,46,47,48,49,50,51,52,53,54,56,60,63,64,72,77,78,81,87,93,97,100,101,104,105,106,108,111,113,117,118,119,123,125,127,129,130,132,140,146,149,150,155,160,163,168,169,170,173,178,180,185,186,188,193,196,201,202,205,207,208,209,210,212,213,218,220,221,222,226,228,230,235,241,242,244,245,253,256,257,269,270,271,287,290,291,771]]

def linCert14 : List (List ℕ) :=
  [[2,6,10,15,17,33,37,39,40,44,45,46,47,48,49,50,51,53,54,58,60,62,64,65,67,72,74,76,77,81,86,87,88,89,90,92,94,95,96,97,98,99,100,102,104,110,111,112,119,120,127,132,135,136,140,144,148,152,155,158,159,160,163,166,170,172,173,178,182,184,186,187,191,196,199,201,207,208,209,212,216,218,219,220,221,222,223,230,233,234,235,238,239,241,242,245,249,251,253,256,257,264,266,268,269,280,771,774,775],
  [4,8,11,15,18,33,35,36,39,40,43,45,47,48,49,51,54,58,60,62,63,64,65,66,67,69,70,74,78,79,81,82,83,87,88,90,94,96,97,98,100,104,105,110,111,116,117,120,122,123,124,127,132,136,137,144,146,147,148,152,158,159,166,169,170,173,182,184,187,196,199,201,207,208,209,212,214,216,218,219,220,221,222,230,231,233,234,235,238,239,241,242,245,246,249,251,253,256,257,262,264,268,269,280,285,771,772,779],
  [1,2,3,4,8,13,15,33,34,42,45,46,48,53,54,57,58,65,66,73,74,77,83,85,86,87,88,89,93,94,95,97,98,100,101,102,103,104,105,109,110,111,112,113,116,118,119,120,123,124,125,128,132,134,136,137,144,147,149,150,151,158,159,166,169,170,173,176,178,182,184,186,188,191,193,198,201,202,209,210,214,218,219,220,222,223,224,225,227,228,230,233,234,235,238,239,241,244,247,249,251,253,256,257,258,264,266,267,270,271,273,276,280,281,283,287,289,293,771,772,773,777],
  [8,9,15,17,23,32,33,43,45,46,48,55,56,58,62,63,64,65,67,68,72,79,81,82,83,85,88,89,90,92,93,95,96,102,104,105,109,110,112,113,118,120,123,124,125,127,132,137,144,146,148,150,158,160,163,166,168,170,173,182,187,188,191,196,201,205,207,208,210,212,216,218,219,222,223,230,233,234,238,239,241,244,245,246,249,251,264,266,267,268,280,281,287,291,769,770,774],
  [2,8,10,15,31,33,35,36,37,40,41,44,45,46,49,51,52,53,54,56,60,63,65,66,72,74,84,85,86,87,88,92,93,94,96,97,100,101,102,104,105,106,108,110,111,120,122,123,132,136,142,144,145,147,149,155,159,160,163,165,166,172,175,177,180,182,186,188,191,192,198,199,201,205,209,214,215,216,221,223,226,230,231,233,234,235,239,243,248,249,251,253,256,257,266,267,268,271,273,281,283,285,290,291,771,772,775]]

def linCert15 : List (List ℕ) :=
  [[16,24,35,36,37,50,54,58,59,73,74,96,100,105,119,123,219,221,235,242,269,289],
  [16,18,44,49,78,86,89,132,135,170],
  [16,22,35,37,40,47,49,78,83,89,135,170,178,219,231],
  [1,16,32,37,39,46,47,49,52,55,58,62,66,68,69,72,74,76,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,144,145,147,160,163,166,170,186,193,201,209,214,220,230,231,233,234,235,239,242,243,253,256,257,258,266,269,282,774],
  [16,25,51,54,59,60,220,244,258],
  [16,20,32,35,37,40,43,44,47,49,83,86,94,95,124,132,135,178,186,219,231],
  [2,16,18,35,37,44,47,49,78,83,86,89,132,135,170,219,231,768],
  [8,16,24,35,36,50,54,58,59,73,74,96,100,105,119,123,219,235,242,269,289,769],
  [16,32],
  [9,25,35,36,50,51,58,59,60,73,77,96,100,105,119,123,219,242,244,258,269,289,770,774],
  [2,3,19,40,43,48,49,50,53,54,63,68,71,72,89,94,95,99,109,118,124,140,145,160,170,178,186,191,193,209,216,262,768,773,774],
  [1,2,10,23,32,37,45,48,49,50,53,54,56,63,66,67,71,72,73,76,83,86,89,93,94,95,96,100,101,109,122,123,132,137,145,147,163,165,178,201,205,215,216,231,774,775],
  [16,37,39,46,47,49,52,53,58,62,66,68,69,72,74,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,144,147,160,163,166,168,170,186,193,201,209,214,216,220,230,231,233,234,235,242,243,253,256,257,258,266,269,282,771,774],
  [8,24,36,37,74,77,221,235,243,772,774],
  [17,21],
  [1,2,19,35,37,40,43,44,47,48,53,63,67,68,71,73,77,83,86,94,95,96,99,100,112,118,119,123,124,132,135,140,145,155,158,160,178,186,191,209,216,219,231,262,768,774],
  [1,25,32,35,36,50,51,52,53,54,55,58,59,73,74,76,96,100,105,119,123,145,168,216,219,239,242,258,269,289,769,771,772,774]]

def linCert16 : List (List ℕ) :=
  [[55,774],
  [2,10,18,26,40,44,45,48,52,54,63,67,68,71,74,77,78,83,85,89,92,93,94,96,100,106,112,115,116,117,119,132,135,137,155,158,160,170,193,266,281,282,285,289,775],
  [2,16,18,40,44,45,48,78,89,94,95,132,135,137,170,776],
  [2,4,18,20,35,37,44,47,49,78,83,86,89,90,132,135,170,219,231,777],
  [1,2,18,32,35,39,44,46,50,52,54,55,58,62,66,68,69,72,74,76,78,83,86,87,88,89,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,132,135,144,145,147,160,163,166,186,193,201,209,214,219,220,230,233,234,235,239,242,243,253,256,257,258,266,269,282,768,773],
  [11,18,35,37,47,48,49,63,68,70,73,77,78,83,92,94,109,116,119,123,132,137,155,178,201,219,231],
  [2,6,18,22,32,35,37,40,43,44,47,48,83,86,124,132,135,140,178,219,231,778],
  [16,18,35,37,40,44,45,47,49,78,83,89,135,170,178,219,231,768,776],
  [8,18,26,40,44,45,47,48,52,54,63,67,68,71,74,77,78,85,89,92,93,94,96,100,106,112,115,116,117,119,132,135,137,155,158,160,170,193,266,267,281,282,285,289,769],
  [2,18,78],
  [3,9,10,19,27,35,36,37,43,45,47,48,49,50,51,54,59,60,62,63,67,68,69,73,74,76,77,78,85,86,87,88,89,93,94,95,97,99,100,110,111,112,115,117,118,119,120,123,124,132,140,144,145,158,166,170,186,191,201,209,219,221,230,233,234,243,244,257,262,267,281,282,285,289,290,768,770,773,775],
  [3,19,35,37,43,44,45,47,48,50,53,54,63,68,73,77,83,94,95,99,109,117,119,123,124,135,140,145,155,186,191,193,201,209,216,219,231,262,768,773,774,776],
  [1,4,10,17,19,21,32,35,43,45,47,48,49,53,55,63,66,69,71,86,93,96,99,102,113,115,118,124,132,136,140,145,147,155,159,160,178,188,201,209,216,219,223,269,774,775,777],
  [1,2,19,35,39,40,43,44,46,48,49,52,58,62,63,66,67,69,71,72,74,83,86,87,88,92,93,97,98,99,105,106,109,110,111,115,116,120,122,124,132,135,140,144,145,147,155,158,163,166,168,170,178,191,193,201,214,219,220,230,233,234,235,242,243,253,256,257,258,262,266,269,282,771]]

def linCert17 : List (List ℕ) :=
  [[2,3,8,10,19,35,37,43,44,45,48,50,53,54,63,68,73,77,83,93,94,95,99,109,115,117,118,119,123,124,135,140,145,155,186,191,193,201,209,216,219,231,262,768,772,773],
  [2,6,19,23,35,37,40,45,46,47,48,50,54,56,63,68,71,72,78,79,82,83,86,90,94,100,105,109,113,115,117,118,122,125,127,136,140,142,146,148,150,159,163,170,173,178,184,186,187,191,192,196,201,205,207,209,210,214,218,219,222,231,241,245,246,262,264,266,268,269,285,287,289,291,778],
  [1,19,43,45,48,49,53,63,67,68,71,86,89,94,95,96,99,100,112,118,124,132,140,145,155,158,160,170,186,191,209,216,262,768,774,776],
  [1,2,3,19,27,32,36,37,40,44,45,46,50,51,52,54,55,58,59,60,62,66,68,71,72,73,76,77,78,79,82,85,87,88,89,92,94,95,96,97,102,105,106,109,110,111,112,116,117,118,120,122,135,144,146,147,155,163,166,168,169,178,186,193,209,214,216,221,223,230,233,234,239,242,243,244,246,257,266,267,281,282,768,769,771,772,773],
  [1,2,19,40,43,48,49,50,53,54,63,67,68,71,89,94,95,99,112,118,124,140,145,155,158,160,170,178,186,191,209,216,262,768,773],
  [20,28,35,37,38,40,43,44,47,49,83,86,94,95,124,132,135,178,186,219,231],
  [2,6,20,22,32,35,37,40,43,47,48,49,78,83,89,94,95,124,141,170,178,186,219,231,778],
  [2,4,18,20,35,37,40,45,46,47,49,63,66,67,71,73,76,78,79,82,83,86,89,95,105,109,112,113,123,125,147,150,155,158,159,160,165,170,178,184,186,193,196,210,214,215,219,231,241,245,246,266,269,285,287,289,291,779],
  [1,17,20,21,32,35,39,44,46,50,52,53,58,62,63,68,69,72,73,74,76,77,83,86,87,88,89,92,93,94,95,97,98,105,106,109,110,111,115,116,117,120,122,132,135,144,145,146,160,163,166,186,214,219,220,230,233,234,235,239,242,243,253,256,257,258,266,269,282,774]]

def linCert18 : List (List ℕ) :=
  [[2,10,20,29,32,35,39,41,43,47,55,56,64,66,67,69,74,76,78,79,82,83,84,85,86,87,88,89,93,94,96,97,99,100,101,105,107,108,109,110,111,119,120,122,123,124,127,129,130,132,135,136,138,140,144,145,147,149,152,159,165,166,169,170,172,173,176,177,180,184,185,186,193,195,196,198,199,200,202,205,207,208,212,214,215,218,222,225,226,231,233,234,235,238,241,242,243,245,246,248,255,256,257,258,267,269,270,271,280,281,282,283,289,290,291,775],
  [2,4,6,18,20,32,43,44,48,49,78,86,89,132,135,140,170,778,779],
  [2,4,20,22,35,37,43,44,46,47,48,49,53,54,66,68,69,71,73,76,79,82,83,86,90,95,96,102,105,109,112,113,118,123,124,125,127,135,137,146,147,148,150,155,160,165,173,184,186,187,188,191,196,207,209,210,214,215,218,219,222,223,231,241,245,246,262,264,266,268,285,287,289,291,768,776,777],
  [1,2,3,8,20,28,32,33,34,36,39,41,44,46,48,49,51,52,53,54,56,57,61,64,68,72,73,77,78,79,80,82,83,85,86,89,90,98,100,101,103,104,106,108,110,116,119,121,122,126,127,129,132,133,134,136,137,138,140,143,144,145,147,148,149,150,151,153,154,156,158,159,161,163,165,166,168,169,170,176,182,184,186,187,188,193,198,201,202,205,207,208,214,215,216,218,220,221,222,225,226,227,230,232,238,241,244,246,248,249,255,258,262,263,267,268,273,274,276,280,285,287,290,291,293,294,768,769,773],
  [4,20,124],
  [9,17,21,29,55,61,770,774],
  [3,6,17,21,23,43,44,45,46,50,53,54,55,56,63,66,73,77,78,79,82,90,95,96,99,105,112,113,115,117,119,122,123,124,125,127,132,135,136,142,145,146,147,148,150,159,160,164,170,173,184,187,192,196,205,207,210,214,216,218,222,241,245,246,264,266,268,269,285,287,289,291,768,773,774,778],
  [4,10,17,18,21,35,37,39,40,43,44,48,52,54,58,62,63,66,71,72,73,74,78,79,82,86,87,88,89,92,95,97,98,99,102,106,110,111,113,116,118,119,120,122,124,125,135,140,144,146,147,150,155,159,163,165,166,178,184,186,191,193,196,201,209,210,215,216,219,220,223,230,231,233,234,235,239,241,242,243,245,246,253,256,257,258,262,269,282,285,287,289,291,768,773,774,775,779]]

def linCert19 : List (List ℕ) :=
  [[17,20,21,35,39,44,46,50,52,53,54,55,58,62,63,68,69,72,73,74,76,83,86,87,88,89,92,93,94,95,97,98,105,106,109,110,111,115,116,117,120,122,132,135,144,160,163,166,168,169,186,214,216,219,220,230,233,234,235,242,243,253,256,257,258,266,269,282,771,774],
  [2,8,10,17,21,28,35,43,44,45,46,48,51,53,55,56,58,60,62,63,67,68,71,72,78,79,81,82,85,86,89,92,94,95,96,98,99,100,101,104,108,115,116,117,122,123,124,127,129,130,135,136,137,145,149,152,158,159,160,161,163,165,169,170,173,178,180,184,185,193,196,198,202,205,207,208,212,214,215,218,219,221,222,226,232,241,242,243,244,245,246,258,262,266,267,270,271,281,282,283,285,289,290,291,772,774,775],
  [2,4,6,17,18,21,32,35,39,43,44,46,48,49,50,52,53,54,58,62,63,67,68,69,72,73,74,76,77,83,86,87,88,89,92,93,94,95,97,98,101,105,106,110,111,112,115,116,117,120,122,124,132,135,140,144,147,155,158,160,163,166,186,193,214,216,219,220,230,233,234,235,239,242,243,253,256,257,258,266,269,282,774,778,779],
  [1,2,4,17,21,23,32,35,37,40,46,47,48,50,53,54,56,67,71,76,77,79,82,83,90,95,96,99,105,109,112,113,115,118,119,125,127,136,140,142,145,146,148,150,155,158,159,160,165,173,178,184,187,192,196,201,205,207,209,210,214,215,216,218,219,222,231,241,245,246,264,266,268,269,285,287,289,291,768,774,776,777],
  [2,3,17,21,29,32,33,35,42,44,46,49,52,53,54,56,58,59,60,61,62,65,66,67,69,74,78,79,80,82,84,85,86,90,93,95,99,102,103,104,105,107,110,112,115,116,124,128,129,130,132,134,135,146,147,148,154,155,158,165,169,170,172,173,177,178,179,180,182,185,187,188,191,193,195,196,198,199,200,201,203,205,215,216,218,220,223,226,227,228,230,231,235,238,241,245,246,249,251,266,267,268,270,271,273,274,276,280,281,287,291,768,769,771,772,773,774]]

def linCert20 : List (List ℕ) :=
  [[1,5,17,21,35,37,44,47,49,50,54,55,63,66,73,77,83,86,89,96,100,112,117,118,119,123,132,135,170,193,201,209,219,231,774],
  [1,3,10,22,30,32,37,39,40,42,43,48,49,52,54,57,59,62,64,72,73,77,79,80,82,83,85,87,88,92,94,97,98,99,101,102,103,106,107,109,110,111,112,113,115,116,119,120,122,123,125,127,128,129,132,134,137,142,144,149,155,160,163,165,166,170,172,173,175,177,178,184,185,188,191,192,195,199,200,201,202,207,209,210,212,214,215,218,219,220,222,223,227,228,230,231,233,234,239,243,246,247,253,256,257,258,262,266,267,268,269,271,273,276,281,282,283,285,291,293,768,773,775],
  [6,20,22,32,35,37,43,45,47,78,83,86,89,124,137,140,170,178,187,219,231,776,778],
  [2,18,22,32,40,43,45,46,48,53,54,66,68,69,71,73,76,78,79,82,86,89,90,95,96,102,105,109,112,113,118,123,124,125,127,132,137,146,147,148,150,155,160,165,170,173,178,182,184,186,187,188,191,196,207,209,210,214,215,218,222,223,241,245,246,262,264,266,268,285,287,289,291,777,779],
  [2,7,10,22,35,37,39,43,48,49,50,52,54,55,58,62,67,68,69,71,72,74,77,79,82,87,88,90,92,95,96,97,98,100,106,110,111,113,116,117,118,120,122,123,124,125,127,132,136,137,142,144,145,146,148,150,158,159,163,165,166,170,173,178,184,186,187,196,207,209,210,215,218,219,220,222,230,231,233,234,235,239,241,242,243,245,246,253,256,257,258,264,268,282,285,287,289,291,775],
  [2,8,10,15,22,32,37,42,43,45,46,47,50,53,55,56,57,58,63,64,67,68,71,74,76,77,78,79,80,81,82,84,89,92,98,99,103,104,107,108,109,112,113,116,117,118,119,122,123,125,128,130,132,134,136,137,140,142,145,146,152,158,159,160,168,172,175,177,180,186,188,192,195,196,198,199,200,205,208,210,212,219,221,226,227,228,230,231,235,239,241,242,243,245,246,247,262,266,268,270,273,276,282,285,290,293,771,772,775]]

def linCert21 : List (List ℕ) :=
  [[2,4,18,22,35,37,45,47,48,49,78,83,86,89,95,137,178,186,219,231,779],
  [4,20,22,35,37,45,46,47,49,63,66,67,71,73,76,79,82,83,86,89,95,105,109,112,113,123,125,136,147,150,155,158,159,160,165,170,178,184,186,193,196,210,214,215,219,231,241,245,246,266,269,285,287,289,291,768,777],
  [8,22,30,40,43,44,45,46,47,48,49,52,53,57,66,69,73,76,79,80,82,83,84,85,89,92,93,94,99,101,102,103,105,106,107,109,116,117,119,122,127,128,129,134,135,137,142,147,149,150,152,155,169,172,173,175,177,178,184,185,188,191,192,193,195,198,199,200,202,207,208,209,214,216,218,219,221,222,223,227,231,235,243,246,247,267,268,271,273,276,281,282,287,291,293,769],
  [6,22,170],
  [2,3,9,23,31,35,36,37,41,43,46,48,50,53,54,55,58,64,66,67,69,71,72,76,77,78,83,84,85,86,87,88,89,90,97,100,101,108,109,110,111,113,119,120,123,124,125,129,130,135,140,142,144,146,147,148,149,150,152,155,163,165,166,169,172,176,177,180,185,187,192,195,198,199,200,202,208,210,212,215,216,221,225,226,231,233,234,238,239,243,248,253,256,257,258,264,266,267,268,270,271,280,281,282,283,285,287,289,290,768,770,773],
  [2,3,6,17,21,23,35,37,40,43,46,47,49,50,53,54,55,56,63,66,71,72,78,79,82,83,89,90,95,96,99,105,112,113,115,118,122,124,125,127,132,136,142,145,146,147,148,150,155,159,163,173,178,184,187,192,196,201,205,207,209,214,216,218,219,222,231,241,245,246,264,266,268,269,285,287,289,291,768,773,774,776,778],
  [1,10,18,23,32,35,37,39,44,45,46,48,49,52,55,56,58,62,66,68,69,72,74,76,78,87,88,89,92,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,132,135,137,144,145,147,160,163,166,178,186,193,201,209,214,219,220,230,231,233,234,235,239,242,243,253,256,257,258,266,269,282,775,777,779]]

def linCert22 : List (List ℕ) :=
  [[1,6,23,32,37,39,40,44,45,47,48,52,55,56,58,62,63,67,68,69,71,72,73,74,77,79,82,87,88,89,90,92,93,94,96,97,98,99,106,110,111,112,113,116,117,118,119,120,122,125,127,132,135,136,140,142,144,145,146,148,150,155,158,159,163,166,168,173,178,184,186,187,192,196,201,205,207,209,210,215,218,220,222,230,231,233,234,235,241,242,243,245,246,253,256,257,258,264,268,282,285,287,289,291,771],
  [2,3,8,14,23,32,39,40,47,48,50,52,54,55,56,57,58,59,62,63,69,71,76,77,78,79,80,81,82,84,86,87,88,90,94,95,97,99,103,104,106,107,108,109,110,111,113,119,120,122,124,125,127,128,129,130,132,134,136,137,144,145,148,152,155,159,160,166,172,175,177,178,180,185,187,188,195,196,198,199,200,205,208,209,210,214,216,219,220,227,233,234,239,241,242,243,245,246,247,253,256,257,258,264,270,273,276,285,289,290,293,768,772,773],
  [1,2,4,18,23,32,35,39,45,48,49,52,55,56,58,62,63,66,69,71,74,76,78,79,82,83,86,87,88,89,90,92,93,94,96,97,98,99,106,110,111,112,113,116,117,119,120,123,125,127,136,140,142,144,145,146,147,148,150,159,160,166,170,173,184,186,187,192,193,196,205,207,210,218,219,220,222,230,233,234,235,239,241,242,243,245,246,253,256,257,258,264,268,282,285,287,289,291,768,773,779],
  [1,4,17,21,23,43,54,55,56,71,72,76,77,90,96,100,112,115,118,119,122,124,127,142,145,148,163,165,170,173,178,186,187,188,192,205,207,209,215,216,218,222,264,268,768,774,777],
  [2,10,23,31,33,35,37,40,41,46,48,49,56,58,60,63,65,66,68,69,70,71,72,73,78,79,81,82,89,92,93,94,95,96,101,102,104,105,106,113,118,119,123,125,126,137,142,146,147,152,153,163,170,179,182,191,192,193,201,203,205,208,210,214,219,223,231,242,246,249,251,253,262,281,282,287,291,293,294,769,771,772,775],
  [2,7,10,23,32,35,44,45,47,48,53,56,66,71,72,76,77,93,94,95,119,122,135,137,145,147,155,163,165,170,178,193,205,215,216,219,775]]

def linCert23 : List (List ℕ) :=
  [[9,17,24,32,35,37,50,54,58,73,74,96,100,105,119,123,219,221,223,235,242,243,269,289,770,774],
  [24,26,40,43,46,47,49,51,53,58,59,60,62,66,67,68,69,71,72,73,76,79,82,89,93,94,96,99,100,102,105,115,122,124,132,137,140,146,147,158,163,169,191,193,214,216,223,230,233,242,244,246,258,262,285,289],
  [1,3,10,14,24,32,36,39,42,43,46,47,48,49,50,51,53,54,55,57,60,63,69,72,74,76,78,80,81,83,84,85,86,87,92,93,94,95,96,97,100,102,103,104,105,107,108,109,111,112,116,118,119,128,129,130,134,136,137,142,144,146,150,152,159,160,163,166,170,172,173,175,177,178,180,184,186,191,192,193,195,198,199,200,201,208,216,218,220,221,222,223,227,230,231,235,239,242,244,247,253,256,257,262,266,267,268,270,273,276,281,282,285,287,289,290,291,293,768,773,775],
  [8,24,25,35,36,37,39,46,47,49,50,52,53,54,59,62,66,68,69,72,73,74,77,87,88,92,93,94,95,97,98,106,109,110,111,112,115,116,118,120,122,144,147,160,163,166,168,170,186,193,201,209,214,216,219,220,230,231,233,234,238,243,253,256,257,258,266,282,289,771,772],
  [17,24,35,36,50,51,58,59,60,62,73,77,96,100,105,119,123,216,219,242,244,258,269,289,774],
  [12,24,32,35,37,39,40,42,46,47,48,52,53,55,58,59,62,64,66,68,69,71,73,76,80,83,84,85,87,88,89,92,93,96,97,98,100,101,104,106,107,110,111,112,116,120,122,123,124,127,129,132,134,140,142,144,146,147,149,152,158,160,166,172,173,175,177,184,185,188,192,193,195,196,198,199,200,202,207,208,209,212,216,218,220,222,225,227,228,230,231,233,234,239,241,243,245,253,256,257,258,266,267,268,271,273,276,281,282,283,291],
  [10,24,26,37,51,54,60,62,67,69,73,74,105,109,112,120,123,155,158,193,216,221,230,233,234,242,243,244,258,266,269,289,768,775],
  [8,9,17,24,32,35,36,39,46,47,49,50,52,55,62,66,68,69,72,73,74,76,77,87,88,92,93,94,95,97,98,106,109,110,111,112,115,116,118,120,122,144,145,147,160,163,166,170,186,193,201,209,214,216,219,220,230,231,233,234,235,239,243,253,256,257,258,266,282,289,769,770,774]]

def linCert24 : List (List ℕ) :=
  [[8,24,216],
  [17,25,36,51,54,55,59,60,220,244,246,258,774],
  [25,27,44,46,51,54,59,60,78,86,89,132,135,170,220,244,258],
  [2,8,10,15,25,35,36,37,42,43,44,55,56,57,59,60,62,64,65,67,68,72,73,76,77,78,80,81,83,84,85,88,90,94,95,98,102,103,104,105,106,107,108,109,110,112,117,119,120,122,127,128,130,134,135,136,144,145,148,150,152,158,159,160,163,165,166,168,170,172,173,175,177,180,187,191,195,198,199,200,205,207,209,212,214,215,216,218,219,222,223,226,227,228,233,234,235,239,242,244,247,264,267,270,273,276,281,285,287,290,291,293,771,772,775],
  [1,8,24,25,32,35,36,37,39,46,47,49,50,52,54,55,59,62,66,68,69,72,73,74,76,77,87,88,92,93,94,95,97,98,106,109,110,111,112,115,116,118,120,122,144,145,147,160,163,166,170,186,193,201,209,214,219,220,230,231,233,234,235,239,243,253,256,257,261,266,282,289,772],
  [8,17,25,37,39,74,77,221,235,239,772,774],
  [2,10,13,25,32,35,43,44,45,47,48,53,54,55,63,66,71,72,73,76,90,93,94,95,96,100,112,113,115,117,124,125,127,135,137,142,147,148,152,155,163,169,173,186,187,188,192,196,198,207,208,210,218,219,222,239,241,264,268,775],
  [1,2,3,10,25,27,36,40,45,47,58,59,67,71,78,86,93,96,97,105,109,112,115,117,132,158,160,178,193,201,219,242,257,258,269,289,773,775],
  [1,9,17,25,32,36,37,39,46,47,49,54,55,58,60,62,66,68,69,72,76,87,88,92,93,94,95,96,97,98,100,105,106,109,110,111,112,115,116,118,119,120,122,123,144,145,147,160,163,166,170,186,193,201,209,214,220,230,231,233,234,235,242,243,253,256,257,258,266,269,282,769,770,771,772,774],
  [9,25,239],
  [9,10,17,26,37,43,45,46,49,50,51,53,54,59,60,62,66,67,68,72,73,74,76,77,79,82,86,89,94,99,101,102,117,122,124,137,140,146,147,155,158,160,163,169,178,191,193,201,214,216,221,223,230,233,235,243,244,246,258,262,285,770,774,775]]

def linCert25 : List (List ℕ) :=
  [[2,24,26,35,36,37,39,43,45,58,62,66,67,68,72,79,82,83,85,86,87,88,89,93,94,96,97,99,102,108,110,111,115,117,118,119,120,122,123,124,137,140,144,146,147,155,158,160,163,166,169,178,191,193,201,214,216,219,220,223,230,231,233,234,235,239,242,243,246,253,256,257,258,262,267,269,276,279,281,282,290,776],
  [1,3,4,12,26,35,37,39,42,43,47,50,51,52,54,55,58,59,60,63,64,67,68,71,74,77,79,80,82,84,85,87,88,89,90,92,95,96,97,98,100,101,104,106,107,109,111,113,115,116,117,119,122,125,127,134,136,142,144,148,149,150,152,159,160,165,166,172,177,178,186,187,188,192,195,198,199,200,201,202,207,208,209,210,212,214,215,216,219,220,221,222,225,227,228,239,242,244,246,253,256,257,266,267,268,271,273,276,281,282,283,285,287,768,773,777],
  [1,2,3,8,11,26,36,39,40,43,44,48,50,51,52,54,59,60,63,68,69,70,71,76,79,82,86,87,88,94,95,96,97,98,99,100,102,106,109,110,111,118,119,124,132,135,140,144,146,160,166,168,169,178,186,191,193,209,220,221,223,231,234,244,246,253,256,257,262,266,269,282,285,289,768,771,772,773],
  [2,3,17,19,26,36,39,44,47,48,50,53,54,58,62,63,66,67,72,73,77,79,82,85,86,87,88,89,93,95,96,97,102,108,109,110,111,115,118,120,122,135,137,144,145,146,147,158,160,163,166,169,178,186,209,214,220,223,230,233,234,235,239,242,243,246,253,256,257,258,267,269,281,282,290,768,773,774],
  [6,10,14,26,32,35,39,43,44,47,48,49,50,52,53,54,55,57,58,59,62,66,67,69,71,72,79,80,81,82,84,87,88,89,97,100,103,104,106,107,108,110,111,112,113,115,117,120,125,128,130,132,134,135,136,140,142,144,146,147,152,155,158,159,163,165,166,172,177,178,180,188,192,195,196,198,199,200,208,209,210,214,215,220,227,233,234,239,241,242,243,245,246,247,253,256,257,258,262,270,273,276,285,289,290,293,775,778]]

def linCert26 : List (List ℕ) :=
  [[2,10,24,26,32,35,36,37,39,40,42,43,46,47,50,52,55,56,57,62,66,69,71,73,74,78,80,84,87,88,90,95,96,97,103,104,106,107,108,109,110,111,119,120,122,123,127,128,130,134,144,145,147,148,150,152,160,165,166,172,173,175,177,180,184,187,188,195,198,199,200,201,205,207,208,209,215,216,218,220,222,226,227,228,233,234,235,239,243,247,253,256,257,258,264,266,270,273,276,287,289,290,291,293,768,775,776],
  [2,8,9,17,26,32,36,37,39,40,43,46,48,50,52,53,54,55,62,63,66,67,69,71,72,73,74,76,77,83,87,88,89,92,93,97,98,99,100,106,109,110,111,115,116,120,122,124,140,144,147,155,158,163,166,178,191,193,201,214,216,220,230,231,233,234,235,239,243,253,256,257,258,266,282,289,769,770,774],
  [10,26,262],
  [1,2,3,10,17,27,35,36,40,43,46,47,49,50,53,66,67,68,69,71,72,76,77,79,89,93,94,99,102,115,119,122,123,124,132,137,140,146,147,158,163,169,191,193,214,219,223,246,262,269,285,774,775],
  [2,25,27,33,34,35,37,48,51,52,53,54,56,58,59,64,65,66,67,68,71,72,78,80,83,86,87,88,90,93,96,97,98,99,100,101,102,103,107,108,109,110,111,112,118,119,120,122,123,129,132,135,136,137,144,145,146,148,149,150,151,155,157,158,159,163,166,168,173,176,178,179,180,182,185,186,187,188,191,193,195,198,199,200,201,203,205,212,214,216,218,220,222,223,224,226,230,233,234,235,238,239,244,248,249,250,251,257,262,268,269,270,271,273,280,282,283,285,289,290,291,302,776],
  [2,4,13,27,36,37,43,44,45,46,47,53,54,58,59,66,68,69,72,73,76,78,79,82,83,87,94,97,99,100,102,109,112,117,122,124,132,135,137,140,146,147,160,163,169,170,178,191,201,214,219,223,231,246,257,258,262,266,269,285,777],
  [2,3,8,10,27,32,37,39,40,45,46,49,50,52,54,55,58,62,66,67,68,69,71,72,73,74,76,77,78,86,87,88,92,94,95,96,98,105,106,110,111,116,117,118,120,122,132,144,145,147,158,163,166,170,178,186,209,214,220,230,231,233,234,235,239,242,243,253,256,257,258,266,269,282,768,772,773]]

def linCert27 : List (List ℕ) :=
  [[8,17,18,27,37,39,40,45,46,48,51,52,59,60,63,67,68,71,83,86,92,93,94,96,100,106,112,115,116,117,119,137,155,158,160,193,220,221,235,239,244,253,256,258,266,281,282,285,289,772,774],
  [2,6,8,15,27,36,39,40,42,43,44,48,49,50,51,55,56,57,58,59,60,64,69,72,73,76,77,78,79,80,81,82,84,89,90,92,93,96,98,99,102,103,104,107,108,109,112,113,115,116,117,118,122,125,127,128,130,134,135,137,145,146,148,155,160,163,168,172,173,175,177,178,180,184,186,187,188,191,195,199,200,201,205,207,210,212,218,219,220,222,223,226,227,228,230,231,242,243,244,246,247,253,256,258,264,266,269,270,273,276,282,289,290,291,293,771,772,778],
  [1,3,10,25,27,32,35,36,37,39,42,44,47,50,51,52,54,55,56,57,60,68,69,72,73,77,79,80,82,83,84,86,90,93,94,95,98,99,100,102,103,104,106,107,108,112,115,119,124,127,128,130,134,135,137,140,145,146,148,150,152,155,160,163,165,169,170,172,173,175,177,180,184,187,188,191,195,198,199,200,201,205,207,208,209,214,215,218,220,221,222,223,226,227,228,230,231,238,239,244,246,247,253,256,258,262,264,266,269,270,273,276,280,285,287,289,290,291,293,773,775,776],
  [3,9,17,27,32,35,40,43,44,46,47,50,51,53,55,59,60,62,66,68,71,72,74,76,77,78,79,82,86,87,88,93,94,96,97,98,99,100,102,109,110,111,112,115,120,122,123,124,135,137,140,144,145,146,147,155,163,166,168,169,170,191,214,219,221,223,230,231,233,234,239,243,244,246,257,262,269,282,285,769,770,771,772,774],
  [11,27,35,36,37,39,43,45,48,49,50,51,53,54,59,60,63,66,69,70,72,74,76,78,79,82,86,89,92,99,102,105,112,116,117,119,122,123,124,132,140,146,147,155,160,163,169,191,214,219,220,221,223,235,239,244,246,253,256,258,262,266],
  [4,9,17,28,35,36,37,39,40,48,51,52,53,55,58,60,63,66,68,69,73,74,78,79,81,82,85,86,87,88,93,94,97,99,101,104,105,106,108,109,110,111,112,115,119,120,122,123,127,129,130,132,136,137,140,144,147,149,152,155,159,166,169,172,173,180,184,185,194,196,197,198,199,201,202,207,208,212,218,220,221,222,226,230,231,232,233,234,235,239,241,242,244,245,246,253,256,257,262,267,269,270,271,281,283,285,290,291,770,774]]

def linCert28 : List (List ℕ) :=
  [[1,3,6,28,30,35,39,40,42,43,44,46,51,52,53,54,57,58,60,64,66,67,68,69,71,76,77,78,80,84,85,86,87,88,89,92,93,96,97,98,100,101,103,105,106,107,109,110,111,112,113,116,119,120,123,125,127,128,129,132,134,135,142,144,146,147,149,155,158,160,165,166,169,170,172,173,175,177,184,185,188,192,193,195,199,200,201,202,207,209,210,212,215,216,218,220,222,227,228,232,233,234,239,242,243,244,247,253,256,257,266,267,268,269,271,273,276,281,282,283,289,291,293,768,773,778],
  [1,2,3,4,18,26,28,32,33,34,36,39,40,41,45,46,47,49,51,53,56,57,61,63,64,67,71,72,73,74,79,80,82,83,86,90,92,93,94,96,98,101,103,104,108,110,112,115,117,121,122,124,126,127,129,133,135,136,138,140,143,144,145,147,148,149,150,151,153,154,155,156,159,160,161,163,165,166,168,169,176,182,184,186,187,188,198,201,202,205,207,208,214,215,216,218,220,221,222,225,226,227,230,232,238,241,244,246,248,249,255,258,262,263,266,268,273,274,276,280,281,282,287,289,290,291,293,294,768,773,779],
  [8,28,29,32,36,42,43,45,48,49,50,53,58,59,64,71,74,76,77,80,81,83,84,85,88,92,99,102,107,109,113,116,117,119,120,122,125,132,136,140,142,150,152,158,159,160,165,168,169,170,172,176,177,178,188,191,192,195,198,199,200,208,210,212,214,215,216,223,225,228,230,233,234,235,237,239,242,266,267,269,270,274,281,283,287,289,771,772],
  [1,2,5,10,17,28,32,33,34,37,39,40,41,42,45,47,48,49,52,53,55,56,57,60,61,62,67,68,69,71,72,73,76,78,81,83,84,90,92,100,101,102,103,104,105,106,107,110,113,117,121,125,126,127,129,132,133,134,135,136,137,138,140,142,143,144,145,146,147,148,149,151,152,153,154,155,156,158,159,160,161,163,166,168,169,170,172,177,178,182,184,186,187,188,191,192,193,195,199,200,202,205,207,210,212,216,218,219,220,222,223,226,227,228,230,232,238,241,242,243,248,249,255,263,268,270,271,273,274,276,280,281,282,283,291,293,294,774,775]]

def linCert29 : List (List ℕ) :=
  [[2,4,6,18,24,28,33,34,36,41,42,44,45,47,48,50,51,53,54,56,57,58,59,61,62,63,67,69,72,74,76,78,79,81,82,83,84,86,87,88,90,92,94,95,96,97,98,99,103,107,109,111,113,117,118,119,120,121,123,125,126,127,129,133,134,136,137,138,140,142,143,145,147,148,151,152,153,154,155,156,158,159,161,163,168,170,172,177,182,184,187,188,192,195,199,200,202,205,207,209,210,212,216,218,219,222,226,227,228,231,232,233,234,235,238,239,241,244,246,248,249,253,255,256,257,262,263,268,270,271,273,274,276,280,281,283,285,291,293,294,778,779],
  [1,2,3,4,10,28,30,33,34,36,40,41,42,43,45,48,49,52,53,56,57,58,60,61,63,66,68,73,76,78,79,82,84,85,86,87,88,90,92,95,96,97,99,101,102,103,104,105,106,107,108,109,111,112,113,118,119,120,121,122,123,124,125,126,127,129,132,133,134,135,138,142,143,145,148,149,151,152,153,154,156,160,161,168,172,177,178,182,184,187,191,192,195,199,200,202,205,207,209,210,212,214,218,219,222,223,226,227,228,231,232,233,234,235,238,239,241,246,248,249,253,255,256,257,258,262,263,267,268,273,274,276,280,283,290,291,293,294,773,775,776,777],
  [1,2,3,4,8,9,17,28,32,33,34,37,39,41,42,46,49,50,54,55,56,57,58,60,61,62,67,68,69,71,72,74,77,78,79,81,82,83,84,85,86,89,90,93,95,96,98,100,101,102,103,104,105,107,108,110,112,113,115,116,118,119,121,123,125,126,127,129,132,133,134,135,138,140,142,143,144,145,147,148,149,151,152,153,154,155,156,158,160,161,163,166,168,172,177,182,184,187,192,193,195,199,200,201,202,205,207,209,210,212,216,218,219,220,222,223,226,227,228,230,232,238,241,243,246,248,249,255,263,266,267,268,270,272,273,274,276,280,282,283,289,290,291,293,294,768,769,770,773,774],
  [12,28,33,34,36,39,40,41,47,48,49,50,53,55,56,57,59,60,61,62,64,66,69,71,76,77,78,80,81,86,89,98,99,100,102,103,108,109,115,116,117,118,121,124,126,129,132,133,135,136,138,143,144,145,150,151,153,154,155,156,158,159,161,165,166,168,182,184,186,188,191,193,198,201,205,208,215,218,220,223,225,226,230,231,232,235,238,241,243,248,249,255,262,263,269,270,271,280,281,282,285,287,289,290,291,293,294]]

def linCert30 : List (List ℕ) :=
  [[1,5,17,29,32,33,35,36,41,43,44,45,49,52,53,56,58,62,64,67,69,71,72,73,78,84,85,86,89,92,93,95,98,99,100,101,102,106,107,108,109,117,118,122,124,127,129,130,136,142,145,146,149,152,159,160,163,165,168,170,171,172,173,174,177,180,182,184,185,191,192,193,196,198,199,200,201,202,205,207,208,212,214,215,216,218,220,222,223,225,226,230,231,238,241,242,245,248,253,255,262,266,267,269,270,271,280,281,283,285,289,290,291,774],
  [6,10,29,31,37,39,40,41,48,49,55,56,64,66,67,69,74,76,79,82,84,85,86,87,88,93,95,96,97,99,100,101,105,107,108,109,110,111,119,120,122,123,127,129,130,132,135,136,140,144,145,147,149,152,159,165,166,169,172,173,176,177,178,180,184,185,193,195,196,198,199,200,202,205,207,208,212,214,215,218,219,222,225,226,233,234,235,238,241,242,243,245,246,248,255,256,257,258,267,269,270,271,280,281,282,283,289,290,291,775,778],
  [2,4,10,18,27,29,33,35,36,37,39,42,43,44,45,47,48,49,51,52,53,54,55,56,58,61,62,63,65,66,67,68,71,73,76,78,79,80,82,83,84,89,93,98,99,103,104,107,109,110,112,113,115,116,117,123,125,127,128,129,130,132,134,135,136,137,142,145,146,150,154,155,157,158,159,160,168,172,177,179,180,182,184,185,186,188,192,193,195,198,199,200,201,203,205,207,210,214,221,222,226,227,228,230,231,238,244,246,249,251,253,256,258,262,264,270,271,273,274,276,280,285,289,775,779],
  [1,8,28,29,32,35,36,38,41,43,48,54,55,58,59,61,63,65,69,70,72,74,77,81,83,84,85,88,89,90,94,95,96,98,99,100,101,103,105,106,107,108,112,117,118,119,120,121,122,127,128,129,131,132,133,135,138,143,145,148,151,154,156,161,163,172,175,176,177,179,180,184,186,187,188,193,195,199,200,201,202,203,207,208,209,212,216,218,222,224,232,233,234,239,241,245,247,248,251,253,255,258,260,262,263,266,267,269,270,271,274,283,285,287,290,294,772]]

def linCert31 : List (List ℕ) :=
  [[2,4,8,10,17,29,36,39,42,44,45,47,53,54,55,58,59,61,62,64,70,71,74,76,78,79,80,81,82,83,84,87,88,92,97,102,104,105,107,108,109,111,115,116,120,124,126,128,132,134,135,144,149,150,153,154,155,158,160,165,166,169,172,173,177,178,188,191,195,196,199,200,202,209,212,215,218,219,220,223,225,227,228,230,233,234,239,241,243,245,246,256,257,258,264,273,274,276,282,283,287,289,290,772,774,775],
  [2,4,6,18,25,29,32,36,37,42,43,45,48,49,53,54,55,58,59,61,62,64,70,71,76,77,79,80,82,83,84,86,87,88,89,92,97,102,104,105,107,108,109,111,115,116,120,128,134,140,144,149,150,153,154,155,158,160,165,166,169,170,172,173,177,178,188,191,195,196,199,200,202,209,212,215,218,219,220,221,223,225,227,228,230,233,234,235,241,243,245,246,256,257,258,264,273,274,276,282,283,287,289,290,778,779],
  [1,3,4,29,31,32,37,39,40,41,44,46,47,48,49,50,51,53,54,56,57,58,59,60,61,62,63,64,67,69,70,72,73,74,76,77,81,86,87,88,89,90,95,96,97,98,99,103,105,109,111,115,117,120,126,127,130,135,140,144,145,146,148,149,152,153,154,155,160,163,166,175,178,180,184,187,193,196,198,201,202,205,207,208,212,214,222,225,226,233,234,235,238,239,241,243,244,245,247,256,257,262,269,270,274,280,281,283,289,291,294,773,776,777],
  [1,2,3,5,9,17,29,32,35,36,40,42,43,44,45,48,49,52,58,59,61,64,66,68,69,70,71,72,77,78,80,81,83,84,93,94,95,96,98,99,102,104,105,106,107,108,110,118,119,122,123,126,128,132,134,135,136,140,145,146,147,149,150,153,154,155,158,159,163,165,168,170,172,173,177,178,186,191,195,196,199,200,202,212,214,215,218,223,225,227,228,235,239,241,245,253,264,266,273,274,276,281,282,283,287,290,294,295,768,769,770,771,772,773,774],
  [2,10,13,29,32,33,35,38,39,40,41,42,43,45,50,51,52,53,56,59,62,66,67,68,69,70,74,76,78,79,80,81,82,83,85,86,87,88,89,93,97,100,101,104,105,106,108,109,110,111,112,115,116,117,120,121,123,124,127,130,131,132,133,134,135,136,137,138,143,145,146,151,155,156,158,159,160,161,165,168,169,173,175,176,182,184,185,186,188,196,198,201,202,205,207,208,212,214,215,221,222,224,226,227,228,230,232,233,234,238,239,242,244,246,247,248,249,255,256,257,263,266,267,268,269,273,276,280,283,289,290,291,294,775]]

def linCert32 : List (List ℕ) :=
  [[1,3,6,9,10,17,30,32,35,36,37,42,43,44,45,46,47,48,53,54,55,56,57,63,64,66,67,72,73,74,78,79,80,81,82,84,86,92,93,95,96,98,99,100,103,104,107,108,113,115,116,119,125,128,130,132,134,135,136,140,142,145,146,147,152,155,158,159,160,163,170,175,177,178,180,188,192,193,195,196,197,198,200,205,208,209,210,219,221,226,227,228,230,231,235,241,243,245,246,247,262,266,268,270,273,276,282,285,289,290,293,768,770,773,774,775],
  [1,2,3,6,28,30,36,37,42,43,44,45,47,49,52,54,57,58,59,64,66,67,68,73,77,78,80,83,84,89,92,93,96,98,101,103,106,107,108,109,112,113,116,117,118,125,127,128,129,134,135,142,146,147,149,158,165,169,170,172,173,175,177,178,184,185,188,192,193,195,199,200,202,207,209,210,212,215,216,218,219,222,227,228,231,235,242,247,266,268,271,273,278,283,285,290,291,293,768,773,776,778],
  [2,18,24,30,36,37,43,45,46,48,50,52,53,54,57,58,59,66,69,74,76,78,79,80,82,84,85,86,92,93,94,96,99,100,101,102,103,106,107,109,116,117,122,123,127,128,129,132,134,137,142,147,149,150,152,155,169,172,173,175,177,180,184,185,188,191,192,193,195,198,199,200,202,207,208,209,214,216,218,219,221,222,223,227,242,243,246,247,267,268,269,271,273,276,281,282,287,289,291,293,777,779],
  [15,30],
  [1,2,10,17,23,30,32,36,44,45,47,48,50,51,53,56,58,59,60,62,66,67,71,72,73,76,93,94,95,96,100,105,122,123,135,137,145,147,155,163,165,170,178,205,215,216,225,242,244,258,269,289,774,775],
  [1,2,3,4,18,26,30,32,35,37,40,46,48,49,50,51,52,54,55,58,59,60,62,67,69,71,72,73,76,79,81,82,83,85,86,89,92,93,94,95,98,102,105,106,108,109,113,116,118,119,122,125,127,129,130,132,140,150,158,163,165,173,175,176,184,185,186,188,191,196,201,202,207,210,215,216,218,219,221,222,223,230,235,241,242,243,244,245,246,258,262,267,268,270,273,276,281,287,290,291,768,773,779]]

def linCert33 : List (List ℕ) :=
  [[1,3,4,10,28,30,33,34,35,36,40,41,42,43,48,49,52,53,56,57,58,60,61,63,66,68,73,76,78,79,81,82,84,85,86,87,88,90,92,95,96,97,99,101,102,103,104,105,106,107,108,109,111,112,113,118,119,120,121,122,123,124,125,126,127,129,132,133,134,135,138,142,143,145,148,149,151,152,153,154,156,160,161,168,172,177,178,182,184,187,191,192,195,199,200,202,205,207,209,210,212,214,218,219,222,223,224,226,227,228,231,232,233,234,235,238,239,241,246,248,249,253,255,256,257,258,262,263,267,268,270,273,274,276,280,283,290,291,293,294,773,775,777],
  [6,8,9,17,30,32,35,36,39,46,47,49,50,52,55,62,66,68,69,72,73,74,76,77,87,88,92,93,94,95,97,98,106,109,110,111,112,115,116,118,120,122,144,145,147,160,163,166,170,186,193,201,209,214,219,220,226,230,231,233,234,235,239,243,253,256,257,258,266,282,289,769,770,774],
  [1,3,10,14,30,35,37,40,45,48,49,51,52,53,54,56,60,62,63,66,71,72,73,76,83,85,86,88,90,92,93,94,100,102,105,106,110,112,116,118,120,122,123,127,129,136,137,142,145,146,147,148,159,163,165,170,178,186,187,188,191,192,193,205,207,209,215,221,223,226,230,231,233,234,242,243,244,258,262,264,267,268,281,282,285,768,773,775],
  [3,7,10,17,31,35,36,37,39,45,50,52,53,54,55,58,62,68,69,72,74,77,79,82,86,87,88,89,90,94,97,98,99,100,105,106,109,110,111,112,113,117,120,122,123,125,127,136,137,140,142,144,146,148,150,159,160,163,165,166,173,174,176,178,184,187,192,195,196,201,207,210,215,216,218,219,220,222,230,231,233,234,235,239,241,243,245,246,253,256,257,258,264,266,268,269,282,285,287,291,768,773,774,775],
  [2,6,10,29,31,33,34,35,39,40,41,44,46,49,52,53,55,58,60,65,68,69,71,72,74,76,79,80,82,83,84,85,86,89,90,95,98,102,103,105,112,118,127,130,132,135,137,140,146,147,148,150,151,152,155,157,158,163,165,168,169,170,172,177,179,182,184,186,187,188,191,196,201,202,203,207,208,215,216,219,223,224,225,230,239,241,242,243,245,246,249,250,251,262,267,268,273,281,285,301,775,776,778]]

def linCert34 : List (List ℕ) :=
  [[2,18,25,31,32,33,36,37,39,41,46,47,51,53,58,59,60,62,65,68,69,70,71,72,81,83,87,88,89,90,93,94,97,98,99,100,101,104,110,111,112,115,116,118,119,120,123,126,127,132,137,140,144,148,150,152,153,155,163,166,168,170,173,179,182,184,187,188,193,196,201,207,208,214,216,218,220,222,230,231,233,234,235,241,242,243,245,249,251,256,257,264,268,281,285,293,294,777,779],
  [2,3,8,14,31,37,40,43,44,45,48,49,53,57,59,63,66,67,68,71,74,77,78,80,81,84,86,92,93,95,96,98,99,100,103,104,107,108,109,116,117,118,122,123,128,129,130,134,135,137,142,145,146,147,150,152,158,160,172,173,175,177,178,180,184,185,186,188,189,192,193,195,198,199,200,207,208,214,218,219,222,227,230,231,235,247,268,270,273,276,282,287,290,291,293,768,772,773],
  [8,17,22,31,39,41,42,46,47,49,51,52,55,56,57,58,60,63,67,68,69,71,72,78,79,80,82,84,86,90,94,95,96,98,99,102,103,106,107,108,117,123,124,127,128,130,134,135,137,140,145,146,148,150,152,158,163,165,169,170,172,173,175,177,180,184,187,188,191,193,195,198,199,200,201,205,207,208,209,214,215,218,219,220,221,222,223,226,227,228,230,238,242,244,246,247,248,258,262,264,266,269,270,273,276,280,287,290,291,293,772,774],
  [2,4,10,18,27,31,33,34,37,39,40,41,43,45,46,49,51,54,59,62,63,65,66,69,71,73,77,79,80,81,82,83,84,85,87,88,89,92,96,97,99,100,103,106,107,110,111,112,117,118,120,122,124,127,129,132,136,142,144,150,151,152,155,157,159,160,165,166,168,169,172,175,176,177,179,182,184,185,192,193,195,196,199,200,203,207,208,214,215,216,224,230,231,233,234,235,239,241,242,243,244,245,246,249,250,251,257,264,266,267,268,270,281,282,285,289,775,779],
  [1,2,3,4,29,31,32,35,39,41,45,46,48,50,51,53,54,56,57,59,60,61,62,64,67,69,70,72,74,76,81,83,86,87,88,90,95,96,97,98,99,103,104,105,111,115,117,119,120,123,126,127,130,140,144,145,146,148,149,152,153,154,160,163,166,170,175,180,184,187,193,196,198,202,205,207,208,212,214,219,222,225,226,231,233,234,235,238,239,241,243,244,245,256,257,262,269,270,274,280,281,283,289,291,293,294,773,777]]

def linCert35 : List (List ℕ) :=
  [[7,9,17,31,32,36,39,41,42,44,51,52,54,56,57,62,63,66,67,71,74,76,77,78,79,80,82,84,86,87,88,90,92,93,97,99,100,102,103,105,107,108,109,110,111,112,115,116,117,118,119,120,122,124,127,128,130,134,135,137,140,144,146,147,148,150,152,158,160,165,166,169,172,173,175,177,180,184,186,187,188,191,195,198,199,200,205,207,208,215,218,219,222,223,226,227,228,231,233,234,238,239,243,244,246,247,249,253,256,257,262,264,270,273,276,280,282,287,290,291,293,769,770,771,772,774],
  [2,8,10,15,31,32,35,36,37,41,42,43,44,51,54,55,56,57,62,64,65,67,68,72,73,76,77,78,80,81,83,84,85,88,90,94,95,98,102,103,104,105,106,107,108,109,110,112,117,119,120,122,127,128,130,134,135,136,144,145,148,150,152,158,159,160,163,165,166,168,170,172,173,175,177,180,187,191,195,198,199,200,205,207,209,212,214,215,216,218,219,220,222,223,226,227,228,233,234,235,239,242,247,251,258,264,267,270,273,276,281,287,290,291,293,771,772,775]]

def linCert : List (List ℕ) :=
  [linCert0, linCert1, linCert2, linCert3, linCert4, linCert5, linCert6, linCert7, linCert8, linCert9, linCert10, linCert11, linCert12, linCert13, linCert14, linCert15, linCert16, linCert17, linCert18, linCert19, linCert20, linCert21, linCert22, linCert23, linCert24, linCert25, linCert26, linCert27, linCert28, linCert29, linCert30, linCert31, linCert32, linCert33, linCert34, linCert35].flatten

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def liftCert0 : List (List ℕ) :=
  [[51,52,74,75],
  [45,91],
  [68,114],
  [143,144,166,167],
  [32,43,44,45,48,78,89,90,94,124,132,135,137,170,178,181],
  [137,183],
  [32,43,44,45,48,55,66,67,68,71,78,89,90,94,101,112,113,117,124,132,135,137,147,155,158,160,170,178,181,193,201,204],
  [32,40,43,48,49,50,53,55,63,66,71,72,73,76,89,99,100,112,122,123,124,140,146,147,163,169,170,178,188,193,201,211],
  [35,45,47,81,93,229],
  [36,37,52,54,59,60,74,77,235,236],
  [58,68,70,104,116,252],
  [35,37,44,47,49,50,54,58,60,67,70,72,73,77,83,86,89,96,100,106,109,112,119,123,132,135,155,158,170,193,219,231,242,254],
  [235,236,258,259],
  [35,40,81,86,132,178,219,265],
  [35,45,47,81,93,275],
  [40,45,47,48,49,86,93,94,95,137,231,277],
  [36,39,40,43,44,47,49,51,53,59,60,63,66,67,69,74,76,78,79,82,83,86,87,88,89,90,97,98,100,101,102,105,109,110,111,112,113,123,124,132,135,144,147,155,158,166,178,181,188,191,201,204,211,214,220,221,223,231,234,239,244,246,253,256,257,262,266,284],
  [32,35,37,39,40,45,48,49,50,52,55,58,60,62,63,68,71,72,73,74,78,79,82,83,86,87,88,94,96,97,98,101,102,105,106,109,110,111,117,119,120,121,137,143,144,160,170,188,191,193,211,214,216,219,220,223,230,231,233,234,235,239,242,243,246,253,254,256,257,258,262,263,285,286],
  [82,105,266,269,289,292],
  [32,36,39,42,43,45,46,47,48,50,52,53,54,55,57,58,59,60,64,67,68,70,72,73,74,80,85,87,88,89,92,97,98,99,101,102,103,104,106,107,110,111,113,115,116,117,119,120,121,122,123,125,128,130,132,134,135,136,140,142,143,144,149,150,152,153,158,159,165,169,170,178,179,188,191,192,195,196,198,200,208,209,210,212,214,215,216,221,223,227,228,231,233,234,235,241,242,245,247,248,254,256,257,258,262,263,265,266,267,269,270,271,276,281,283,286,296],
  [33,38,39,41,43,45,46,47,51,52,53,54,55,56,58,61,62,64,66,68,70,72,73,76,83,84,85,86,88,89,90,93,94,95,96,97,98,99,100,101,102,107,109,111,112,113,115,116,117,119,120,122,126,127,128,130,131,132,133,135,136,138,140,145,149,150,151,153,154,155,156,158,159,161,163,166,168,169,172,175,176,177,178,181,182,184,185,186,188,191,195,198,199,200,201,204,205,207,208,209,211,214,216,218,221,222,223,224,225,226,230,231,232,233,234,235,238,239,241,242,244,245,247,248,249,253,255,256,257,264,266,267,268,269,274,277,280,281,286,287,289,291,297]]

def liftCert1 : List (List ℕ) :=
  [[34,35,38,41,42,45,46,47,48,51,52,53,54,55,57,61,64,65,68,70,71,72,73,76,78,79,81,82,83,84,87,93,99,100,104,107,108,110,115,116,118,119,122,125,126,127,129,131,133,134,135,136,138,142,144,146,148,149,150,152,154,156,157,158,159,161,165,172,173,175,177,180,181,184,187,192,195,196,198,200,203,204,207,210,215,220,221,225,227,228,230,232,235,242,243,244,246,248,250,251,253,254,255,258,262,264,266,273,274,276,277,281,285,286,287,290,296,297,299],
  [36,37,52,54,59,60,74,77,96,98,119,121,143,144,166,167,236,238,258,261,280,303],
  [35,40,43,44,46,47,50,54,58,63,66,67,69,70,73,77,79,82,83,85,86,89,90,92,93,96,100,102,105,106,108,109,112,113,115,116,119,123,124,132,135,143,146,147,155,158,166,169,170,178,181,193,201,204,219,223,242,246,263,266,267,281,286,289,290,304],
  [32,39,47,52,53,55,62,70,74,76,78,79,82,87,88,96,97,100,101,102,105,110,111,119,120,123,143,144,146,169,216,220,223,230,233,234,235,239,243,246,253,256,257,258,262,263,282,285,286,305],
  [39,42,43,44,46,47,49,53,54,55,59,62,63,64,68,69,73,74,76,77,80,83,84,86,87,88,92,93,94,95,97,99,105,107,108,111,113,116,119,120,122,123,125,127,130,134,135,137,140,142,144,146,148,150,152,158,165,166,169,170,172,177,178,181,186,187,192,195,198,199,200,201,202,207,208,209,210,212,214,215,219,220,222,225,227,228,233,234,239,242,243,253,256,257,258,262,268,269,273,274,276,282,283,285,287,290,308],
  [32,36,38,42,44,45,47,49,50,51,55,57,59,60,64,69,71,72,74,77,78,79,80,81,82,83,85,87,92,96,97,98,100,103,105,106,108,109,111,115,118,119,120,121,122,123,124,127,129,130,131,134,136,137,140,149,150,151,154,157,159,163,175,185,195,196,199,200,207,210,211,212,214,216,220,227,228,233,234,239,241,244,246,247,248,250,253,256,257,258,260,262,264,267,268,269,270,274,276,283,285,287,290,293,294,301,309]]

def liftCert2 : List (List ℕ) :=
  [[32,35,37,42,47,49,50,51,52,54,56,57,58,59,60,62,66,71,73,76,78,80,81,83,84,85,89,90,92,93,96,99,101,103,106,107,109,110,115,116,117,118,119,122,123,124,127,128,130,132,134,137,140,147,148,149,150,152,160,165,170,172,173,175,177,180,184,186,187,188,191,193,195,198,199,200,201,205,207,208,215,216,218,221,222,226,227,228,230,235,242,243,244,247,258,262,264,265,267,270,271,273,274,276,281,282,285,287,289,291,293,310],
  [32,35,38,40,42,48,50,54,56,60,66,69,70,74,76,79,82,86,87,89,90,92,93,94,95,97,98,101,104,105,106,107,108,109,111,117,118,120,123,128,130,131,132,136,137,143,146,147,148,150,151,152,153,154,157,159,160,163,165,166,169,173,175,179,184,187,191,193,196,198,199,201,205,207,208,209,210,214,215,216,218,219,222,226,228,233,234,241,246,250,254,256,257,260,262,263,264,265,266,268,269,271,274,281,282,285,286,289,290,291,293,294,296,301,308,309,310,311],
  [35,41,42,43,45,46,49,50,52,56,59,61,62,63,66,67,68,72,73,74,76,77,78,79,80,82,83,90,92,93,94,98,99,104,106,108,109,113,115,116,117,123,125,127,128,130,132,134,135,136,137,138,145,146,147,148,152,155,158,159,160,163,165,170,173,175,176,178,180,186,187,196,198,205,207,208,209,210,214,215,218,219,220,226,227,228,230,231,235,238,239,241,245,246,248,253,255,264,266,270,273,276,280,290,312],
  [33,34,37,39,40,41,43,44,47,49,51,52,56,57,58,59,61,62,64,67,69,71,73,77,79,81,82,83,85,86,87,88,92,93,94,95,96,97,100,101,102,103,105,109,110,111,112,116,117,119,123,126,127,128,130,131,133,135,137,138,140,143,144,145,146,147,150,153,155,156,157,158,161,165,166,168,169,176,178,180,182,183,184,191,195,198,199,200,205,208,209,210,215,216,218,219,223,226,232,238,239,241,242,243,244,245,246,249,250,253,255,256,257,258,260,263,265,267,268,273,274,280,281,285,287,289,291,293,301,308,309,311,313]]

def liftCert3 : List (List ℕ) :=
  [[33,34,35,38,39,42,43,44,45,47,48,49,51,52,53,54,55,58,62,63,64,65,66,68,71,74,76,78,80,81,85,86,88,89,90,94,98,100,101,103,108,109,112,113,116,119,122,123,125,128,130,131,132,137,143,144,145,148,150,152,153,154,155,160,168,170,173,176,180,182,186,187,188,191,193,195,200,203,207,208,209,211,212,216,218,222,223,224,228,230,231,235,238,243,244,245,248,249,251,253,260,263,264,266,267,270,271,273,280,281,282,283,285,286,287,289,290,291,293,294,296,299,301,308,309,310,311,314],
  [32,33,34,35,36,40,42,49,51,52,53,55,56,57,59,63,64,66,67,70,71,72,78,85,86,90,92,94,98,102,103,107,112,113,116,118,120,125,126,127,131,133,136,140,142,143,145,148,156,157,159,163,165,168,172,175,179,180,182,187,191,192,194,197,198,202,205,207,208,211,214,215,216,218,219,220,221,223,225,228,232,233,234,241,242,243,244,245,249,250,260,263,267,269,270,274,277,281,285,287,296,301,308,309,312,313,315],
  [34,35,37,40,42,45,46,50,57,61,63,65,66,67,68,83,84,85,87,89,90,93,94,95,97,98,103,105,106,107,108,109,111,118,119,121,124,133,134,135,137,138,142,143,147,148,149,151,152,154,158,161,163,170,175,177,178,179,180,183,187,188,189,192,193,194,195,196,197,198,200,207,209,216,217,219,224,226,227,228,235,238,244,245,248,251,254,255,256,257,261,263,266,267,268,269,273,276,280,287,291,299,302,308,311,315,316],
  [32,33,35,40,42,44,46,48,49,50,51,52,53,54,57,58,59,60,61,65,69,70,74,77,78,79,82,83,84,86,90,96,98,99,101,102,103,104,105,106,107,108,109,110,115,116,121,126,129,130,137,138,146,148,150,152,153,155,159,160,161,165,168,170,176,177,179,182,184,185,187,188,189,194,195,196,197,200,208,211,214,215,216,217,219,220,221,222,226,228,230,231,235,238,241,242,243,245,246,247,248,249,251,255,261,264,265,268,271,274,277,280,289,294,299,302,305,308,312,314,315,316,317]]

def liftCert4 : List (List ℕ) :=
  [[32,36,38,40,41,42,44,45,48,49,51,56,58,61,62,63,64,67,68,70,72,80,83,84,85,86,89,92,98,99,101,104,108,110,112,116,117,118,119,121,123,124,128,130,132,135,137,138,140,142,143,147,149,153,156,158,166,169,175,177,178,179,180,183,192,194,196,197,205,209,211,214,218,219,222,224,228,232,235,238,241,242,244,245,254,255,258,262,263,265,267,268,270,271,272,273,274,277,280,281,286,287,290,293,296,308,310,312,313,315,318],
  [32,37,39,41,43,44,45,46,47,48,49,51,52,53,55,56,59,60,61,63,68,69,70,71,72,73,74,78,80,81,84,85,87,88,89,93,94,95,96,97,98,100,105,106,111,114,120,125,128,130,134,135,138,144,148,150,153,155,159,160,161,163,165,166,176,177,178,179,180,181,183,184,187,188,191,194,197,202,204,205,207,209,210,211,215,219,220,221,222,223,227,231,233,234,238,239,244,253,255,256,257,262,267,269,271,274,275,276,280,281,282,291,293,296,308,310,311,312,314,315,317,319],
  [32,33,34,35,41,44,45,46,48,55,56,58,60,62,63,64,65,69,70,72,78,79,80,81,82,83,84,86,87,92,94,95,96,98,99,100,106,108,112,113,119,120,123,124,126,127,128,130,135,136,137,143,144,147,148,149,150,151,152,154,155,156,157,158,159,160,161,168,169,170,172,173,175,177,178,181,182,184,185,186,187,188,189,193,195,200,201,204,205,208,209,210,214,216,217,218,220,223,224,225,226,227,230,232,233,234,235,244,246,249,250,251,252,254,260,261,263,264,265,268,270,272,274,276,285,286,287,294,296,297,299,301,302,308,309,310,311,314,316,318,320],
  [32,33,34,35,38,40,43,46,47,49,51,53,55,56,61,62,63,64,65,66,68,69,71,72,73,74,78,79,82,84,86,87,89,91,94,96,98,101,104,106,108,109,113,115,119,120,122,126,127,130,135,136,138,139,145,147,148,151,152,154,155,157,158,160,165,166,167,168,172,177,181,182,184,186,187,188,189,191,193,195,196,200,204,205,208,209,210,211,212,214,215,216,217,219,221,222,223,225,226,227,229,231,233,234,235,238,239,241,243,245,246,248,249,250,251,253,254,255,258,260,261,263,264,265,268,272,274,275,276,277,280,283,285,286,294,296,297,299,301,302,308,309,312,313,314,316,317,318,320,321]]

def liftCert5 : List (List ℕ) :=
  [[32,34,35,38,40,41,42,43,45,47,49,50,54,57,58,59,60,62,64,65,66,67,69,70,74,76,79,81,82,83,85,87,88,89,90,94,96,97,98,100,101,103,104,108,110,111,112,117,118,120,121,122,125,127,128,129,130,133,136,137,139,143,146,147,149,151,152,154,155,159,160,169,176,178,179,181,184,185,188,189,193,195,196,198,201,204,207,210,211,212,214,216,217,219,220,224,225,228,231,233,234,239,244,245,246,251,253,256,257,261,263,265,267,271,275,277,283,285,287,299,302,308,312,313,316,322],
  [33,39,40,41,42,44,45,46,50,51,53,55,57,58,59,62,63,67,68,70,72,80,82,83,84,85,87,89,90,92,94,95,97,100,101,104,108,111,112,114,115,116,122,123,125,127,131,132,133,135,139,140,141,143,147,149,150,151,152,159,160,161,163,165,166,167,168,170,177,178,180,181,182,184,189,193,194,196,197,200,201,202,203,204,207,211,215,217,218,222,225,226,228,229,231,234,236,243,249,252,253,256,257,258,260,262,264,266,267,268,271,274,275,277,284,285,286,287,289,291,292,294,301,302,303,308,309,311,312,313,315,316,317,319,321,322,323],
  [32,33,36,37,38,39,40,41,43,50,51,53,57,59,60,62,64,65,66,68,69,70,71,74,76,78,79,80,81,82,83,85,86,87,88,91,95,96,97,98,102,103,106,107,109,110,111,112,113,115,117,118,119,123,126,127,128,129,135,143,144,145,148,150,152,156,163,168,170,172,173,175,176,178,180,181,182,183,184,185,187,189,194,195,197,199,200,202,204,207,208,209,211,216,217,218,219,222,223,224,226,229,234,235,236,239,242,243,246,247,248,249,251,252,253,254,256,257,258,261,262,263,264,265,267,268,269,272,281,284,285,286,287,290,293,294,296,299,302,305,308,310,311,313,315,316,318,319,321,325],
  [32,33,38,39,42,43,45,46,48,49,50,51,52,54,55,56,57,58,64,68,69,70,71,73,74,80,84,86,88,90,91,93,95,97,99,100,105,106,108,110,111,112,113,117,120,121,122,123,125,126,127,129,130,132,133,134,140,142,143,145,146,147,148,150,152,153,155,158,159,163,167,168,172,173,175,177,178,179,180,182,184,187,191,192,195,196,199,200,201,203,205,207,211,212,218,222,223,225,226,227,228,229,233,243,249,252,254,256,257,258,260,264,265,266,269,271,272,273,274,275,276,277,284,286,287,290,291,293,294,297,299,301,304,305,308,309,312,313,314,317,318,319,326]]

def liftCert6 : List (List ℕ) :=
  [[34,35,38,43,44,49,53,54,55,58,59,60,62,65,69,78,79,82,83,84,87,92,95,96,97,98,100,102,103,105,107,108,109,110,111,112,116,118,119,122,124,125,126,127,129,130,131,133,137,139,140,144,145,146,147,148,151,155,158,159,165,166,170,172,175,176,177,180,181,183,186,187,188,191,196,199,201,202,203,204,207,208,211,214,215,216,218,220,221,222,225,227,229,232,234,235,236,238,243,245,246,247,248,251,253,256,257,260,262,266,270,271,275,276,277,280,281,282,284,285,286,290,291,293,296,299,301,304,309,310,312,314,317,319,320,325,327]]

def liftCert : List (List ℕ) :=
  [liftCert0, liftCert1, liftCert2, liftCert3, liftCert4, liftCert5, liftCert6].flatten

def linTarget := (List.range 288).map fun e => 2^(12+e) ^^^ mask.getD e 0
def liftSrc := (loops true).map (liftedRow mask)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem c1 : linCert.map (comb (linearSrc free)) = linTarget := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem c2 : liftCert.map (comb liftSrc) = forms := by
  decide +kernel

end Tables
end Braid

namespace Braid

theorem rejectCore (f : B →* Q true) (hf : ∀ i, f (PresentedGroup.of i) = img true i)
    (free mask : List ℕ)
    (cert : ∀ d : Lin, (∀ a ∈ linearSrc free, d.ev a = false) →
      ∀ e < 288, d.ev (2^(12+e) ^^^ mask.getD e 0) = false)
    (bd : ∀ e < 288, mask.getD e 0 < 4096)
    (cert2 : ∀ d : Lin, (∀ w ∈ loops true, d.ev (liftedRow mask w) = false) →
      ∀ k < 44, d.ev (transRow k) = false) : ¬ Invariant f.ker := by
  obtain ⟨en,inj,e1,bd',hl⟩ := decode f hf free mask cert bd
  apply noInvariant en inj e1 bd'
  intro x y u v H
  obtain ⟨g,hg⟩ := H
  let l := labels f reprQ (repr_spec f hf) g
  have loop := (flat_iff f hf l).mp (labels_flat f reprQ (repr_spec f hf) repr_one g)
  have he : ∀ e < 288, (readL l e).x = dot (mask.getD e 0) (en x) ∧
      (readL l e).y = dot (mask.getD e 0) (en y) ∧
      (readL l e).u = dot (mask.getD e 0) (en u) ∧
      (readL l e).v = dot (mask.getD e 0) (en v) := by
    intro e he
    obtain ⟨a,b,c,t⟩ := hg (edge f reprQ (repr_spec f hf) (point true (e/9))
      ⟨e%9,Nat.mod_lt _ (by decide)⟩)
    exact ⟨a.trans (hl x e he),b.trans (hl y e he),c.trans (hl u e he),t.trans (hl v e he)⟩
  let toBit : F → Bool := fun b => b
  obtain ⟨d,hd⟩ := extend (fun a => if a < 144 then
    (((en x).testBit (a/12) && (en u).testBit (a%12)) ^^
     ((en y).testBit (a/12) && (en v).testBit (a%12))) else toBit (readL l (a-144)).z)
  have hm : MatchBits d (en x) (en y) (en u) (en v) := by
    intro i hi j hj
    rw [hd, if_pos (show 12*i+j < 144 by omega), show (12*i+j)/12=i by omega,show (12*i+j)%12=j by omega]
  have hz (e : ℕ) : (readL l e).z = d.ev (2^(144+e)) := by
    rw [hd,if_neg (show ¬ 144+e < 144 by omega),show 144+e-144=e by omega]
  have hs (w : Edges) (hw : w ∈ loops true) : d.ev (liftedRow mask w) = false := by
    rw [← (lifted_eval bd (readL l) d hm he hz w (bound_loop _ _ hw)).2.2,loop w hw]
    rfl
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← trans_match hm]
  simp only [Nat.zero_testBit]
  by_cases hk : k < 44
  · exact cert2 d hs k hk
  · rw [trans_high k (by omega), d.zero]

end Braid

namespace Braid
open OMA.S_mo_366771

theorem kerQ (m : Bool) (f : B →* PresentedGroup (targetRelations m)) :
    ((qEquiv m).toMonoidHom.comp f).ker = f.ker := by
  ext a
  change qEquiv m (f a) = 1 ↔ f a = 1
  exact map_eq_one_iff _ (qEquiv m).injective

theorem classified (m : Bool) (f : B →* PresentedGroup (targetRelations m))
    (hf : ∀ i, f (PresentedGroup.of i) = generatorImages m i) :
    ∀ i, ((qEquiv m).toMonoidHom.comp f) (PresentedGroup.of i) = img m i := by
  intro i
  change qEquiv m (f _) = _
  rw [hf, q_img]

end Braid

namespace Braid
open Tables

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem form_rows : (List.range 44).map transRow = forms := by decide +kernel

theorem reject (f : B →* Q true) (hf : ∀ i, f (PresentedGroup.of i) = img true i) :
    ¬ Invariant f.ker := by
  apply rejectCore f hf free mask
  · intro d hs e he
    have h : 2^(12+e) ^^^ mask.getD e 0 ∈ linTarget :=
      List.mem_map.mpr ⟨e,List.mem_range.mpr he,rfl⟩
    rw [← c1] at h
    obtain ⟨idx,_,eq⟩ := List.mem_map.mp h
    rw [←eq]
    exact comb_valid d _ hs idx
  · have chk : (List.range 288).all (fun e => decide (mask.getD e 0 < 4096)) = true := by
      decide +kernel
    simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq] using chk
  · intro d hs k hk
    have h : transRow k ∈ (List.range 44).map transRow :=
      List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
    rw [form_rows,← c2] at h
    obtain ⟨idx,_,eq⟩ := List.mem_map.mp h
    rw [←eq]
    apply comb_valid
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact hs w hw

end Braid

open Braid
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366771.main) := by
  rintro ⟨f,g,_,_,hf,hg,⟨e⟩⟩
  have a := yesInvariant _ (classified false f hf)
  have b := reject _ (classified true g hg)
  rw [kerQ] at a b
  exact b (Invariant.transfer e a)
