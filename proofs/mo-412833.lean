import OMAStatements.S_mo_412833

open CategoryTheory OMA.S_mo_412833

noncomputable section

namespace OMA.Aux

/-- Two morphisms of dg-algebras agree when their underlying algebra maps agree. -/
theorem CDGA.Hom.ext {A B : CDGA} {f g : CDGA.Hom A B} (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-! ### Based dg-algebras spanned by `1, y, z, w` in degrees `0, 2, 3, 4` -/

/-- The algebra `ℚ⟨1, y, z, w⟩` with `y² = κ w`, all other products of `y, z, w` being zero. -/
structure E (κ : ℚ) where
  a : ℚ
  y : ℚ
  z : ℚ
  w : ℚ

namespace E

variable {κ : ℚ}

/-- Two elements agree when their four coefficients agree. -/
theorem ext {u v : E κ} (ha : u.a = v.a) (hy : u.y = v.y) (hz : u.z = v.z) (hw : u.w = v.w) :
    u = v := by
  cases u
  cases v
  cases ha
  cases hy
  cases hz
  cases hw
  rfl

instance : Zero (E κ) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (E κ) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (E κ) := ⟨fun u v => ⟨u.a + v.a, u.y + v.y, u.z + v.z, u.w + v.w⟩⟩
instance : Neg (E κ) := ⟨fun u => ⟨-u.a, -u.y, -u.z, -u.w⟩⟩
instance : SMul ℚ (E κ) := ⟨fun q u => ⟨q * u.a, q * u.y, q * u.z, q * u.w⟩⟩
instance : Mul (E κ) := ⟨fun u v => ⟨u.a * v.a, u.a * v.y + u.y * v.a, u.a * v.z + u.z * v.a,
  u.a * v.w + u.w * v.a + κ * (u.y * v.y)⟩⟩

@[simp] theorem zero_a : (0 : E κ).a = 0 := rfl
@[simp] theorem zero_y : (0 : E κ).y = 0 := rfl
@[simp] theorem zero_z : (0 : E κ).z = 0 := rfl
@[simp] theorem zero_w : (0 : E κ).w = 0 := rfl
@[simp] theorem one_a : (1 : E κ).a = 1 := rfl
@[simp] theorem one_y : (1 : E κ).y = 0 := rfl
@[simp] theorem one_z : (1 : E κ).z = 0 := rfl
@[simp] theorem one_w : (1 : E κ).w = 0 := rfl
@[simp] theorem add_a (u v : E κ) : (u + v).a = u.a + v.a := rfl
@[simp] theorem add_y (u v : E κ) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z (u v : E κ) : (u + v).z = u.z + v.z := rfl
@[simp] theorem add_w (u v : E κ) : (u + v).w = u.w + v.w := rfl
@[simp] theorem neg_a (u : E κ) : (-u).a = -u.a := rfl
@[simp] theorem neg_y (u : E κ) : (-u).y = -u.y := rfl
@[simp] theorem neg_z (u : E κ) : (-u).z = -u.z := rfl
@[simp] theorem neg_w (u : E κ) : (-u).w = -u.w := rfl
@[simp] theorem smul_a (q : ℚ) (u : E κ) : (q • u).a = q * u.a := rfl
@[simp] theorem smul_y (q : ℚ) (u : E κ) : (q • u).y = q * u.y := rfl
@[simp] theorem smul_z (q : ℚ) (u : E κ) : (q • u).z = q * u.z := rfl
@[simp] theorem smul_w (q : ℚ) (u : E κ) : (q • u).w = q * u.w := rfl
@[simp] theorem mul_a (u v : E κ) : (u * v).a = u.a * v.a := rfl
@[simp] theorem mul_y (u v : E κ) : (u * v).y = u.a * v.y + u.y * v.a := rfl
@[simp] theorem mul_z (u v : E κ) : (u * v).z = u.a * v.z + u.z * v.a := rfl
@[simp] theorem mul_w (u v : E κ) :
    (u * v).w = u.a * v.w + u.w * v.a + κ * (u.y * v.y) := rfl

instance : AddCommGroup (E κ) where
  add_assoc u v t := by apply E.ext <;> simp <;> ring
  zero_add u := by apply E.ext <;> simp
  add_zero u := by apply E.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply E.ext <;> simp
  add_comm u v := by apply E.ext <;> simp <;> ring

instance : Ring (E κ) :=
  { (inferInstance : AddCommGroup (E κ)) with
    mul := (· * ·)
    one := 1
    left_distrib := fun u v t => by apply E.ext <;> simp <;> ring
    right_distrib := fun u v t => by apply E.ext <;> simp <;> ring
    zero_mul := fun u => by apply E.ext <;> simp
    mul_zero := fun u => by apply E.ext <;> simp
    mul_assoc := fun u v t => by apply E.ext <;> simp <;> ring
    one_mul := fun u => by apply E.ext <;> simp
    mul_one := fun u => by apply E.ext <;> simp }

instance : Module ℚ (E κ) where
  one_smul u := by apply E.ext <;> simp
  mul_smul p q u := by apply E.ext <;> simp <;> ring
  smul_zero q := by apply E.ext <;> simp
  smul_add q u v := by apply E.ext <;> simp <;> ring
  add_smul p q u := by apply E.ext <;> simp <;> ring
  zero_smul u := by apply E.ext <;> simp

instance : Algebra ℚ (E κ) :=
  Algebra.ofModule (fun q u v => by apply E.ext <;> simp <;> ring)
    (fun q u v => by apply E.ext <;> simp <;> ring)

theorem algebraMap_eq (q : ℚ) : algebraMap ℚ (E κ) q = ⟨q, 0, 0, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]
  apply E.ext <;> simp

/-- Projection to the degree `n` part. -/
def pr (n : ℕ) : E κ →ₗ[ℚ] E κ where
  toFun u := ⟨if n = 0 then u.a else 0, if n = 2 then u.y else 0, if n = 3 then u.z else 0,
    if n = 4 then u.w else 0⟩
  map_add' u v := by apply E.ext <;> simp <;> split_ifs <;> simp
  map_smul' q u := by apply E.ext <;> simp

@[simp] theorem pr_a (n : ℕ) (u : E κ) : (pr n u).a = if n = 0 then u.a else 0 := rfl
@[simp] theorem pr_y (n : ℕ) (u : E κ) : (pr n u).y = if n = 2 then u.y else 0 := rfl
@[simp] theorem pr_z (n : ℕ) (u : E κ) : (pr n u).z = if n = 3 then u.z else 0 := rfl
@[simp] theorem pr_w (n : ℕ) (u : E κ) : (pr n u).w = if n = 4 then u.w else 0 := rfl

theorem pr_pr_same (n : ℕ) (u : E κ) : pr n (pr n u) = pr n u := by
  apply E.ext <;> simp <;> intros <;> contradiction

theorem pr_pr_ne {m n : ℕ} (h : m ≠ n) (u : E κ) : pr m (pr n u) = 0 := by
  apply E.ext <;> simp <;> omega

/-- The homogeneous elements. -/
theorem hom_cases {n : ℕ} {u : E κ} (h : pr n u = u) :
    (n = 0 ∧ u = ⟨u.a, 0, 0, 0⟩) ∨ (n = 2 ∧ u = ⟨0, u.y, 0, 0⟩) ∨ (n = 3 ∧ u = ⟨0, 0, u.z, 0⟩) ∨
      (n = 4 ∧ u = ⟨0, 0, 0, u.w⟩) ∨ u = 0 := by
  have h1 : (if n = 0 then u.a else 0) = u.a := congrArg E.a h
  have h2 : (if n = 2 then u.y else 0) = u.y := congrArg E.y h
  have h3 : (if n = 3 then u.z else 0) = u.z := congrArg E.z h
  have h4 : (if n = 4 then u.w else 0) = u.w := congrArg E.w h
  by_cases n0 : n = 0
  · subst n0
    exact Or.inl ⟨rfl, E.ext rfl h2.symm h3.symm h4.symm⟩
  by_cases n2 : n = 2
  · subst n2
    exact Or.inr (Or.inl ⟨rfl, E.ext h1.symm rfl h3.symm h4.symm⟩)
  by_cases n3 : n = 3
  · subst n3
    exact Or.inr (Or.inr (Or.inl ⟨rfl, E.ext h1.symm h2.symm rfl h4.symm⟩))
  by_cases n4 : n = 4
  · subst n4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, E.ext h1.symm h2.symm h3.symm rfl⟩)))
  rw [if_neg n0] at h1
  rw [if_neg n2] at h2
  rw [if_neg n3] at h3
  rw [if_neg n4] at h4
  exact Or.inr (Or.inr (Or.inr (Or.inr (E.ext h1.symm h2.symm h3.symm h4.symm))))

theorem pr_mul {m n : ℕ} {u v : E κ} (hu : pr m u = u) (hv : pr n v = v) :
    pr (m + n) (u * v) = u * v := by
  rcases hom_cases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;>
  rcases hom_cases hv with ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ | k <;>
  rw [h, k] <;> apply E.ext <;> simp

theorem mul_comm_sign {m n : ℕ} {u v : E κ} (hu : pr m u = u) (hv : pr n v = v) :
    u * v = (-1 : ℚ) ^ (m * n) • (v * u) := by
  rcases hom_cases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;>
  rcases hom_cases hv with ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ | ⟨rfl, k⟩ | k <;>
  rw [h, k] <;> apply E.ext <;> simp <;> ring

/-- The differential `z ↦ l w`. -/
def dl (l : ℚ) : E κ →ₗ[ℚ] E κ where
  toFun u := ⟨0, 0, 0, l * u.z⟩
  map_add' u v := by apply E.ext <;> simp <;> ring
  map_smul' q u := by apply E.ext <;> simp <;> ring

@[simp] theorem dl_a (l : ℚ) (u : E κ) : (dl l u).a = 0 := rfl
@[simp] theorem dl_y (l : ℚ) (u : E κ) : (dl l u).y = 0 := rfl
@[simp] theorem dl_z (l : ℚ) (u : E κ) : (dl l u).z = 0 := rfl
@[simp] theorem dl_w (l : ℚ) (u : E κ) : (dl l u).w = l * u.z := rfl

theorem dl_pr (l : ℚ) {n : ℕ} {u : E κ} (hu : pr n u = u) : pr (n + 1) (dl l u) = dl l u := by
  rcases hom_cases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;>
  rw [h] <;> apply E.ext <;> simp

theorem dl_mul (l : ℚ) {n : ℕ} {u : E κ} (v : E κ) (hu : pr n u = u) :
    dl l (u * v) = dl l u * v + (-1 : ℚ) ^ n • (u * dl l v) := by
  rcases hom_cases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;>
  rw [h] <;> apply E.ext <;> simp <;> ring

end E

/-- Structure constants `y² = κ w`, `d z = l w`, and conditions `P`, `Q`, `R` under which the
generators `y`, `z`, `w` are present. -/
structure Dat where
  κ : ℚ
  l : ℚ
  P : Prop
  Q : Prop
  R : Prop
  h1 : ¬R → κ = 0 ∨ ¬P
  h2 : ¬R → l = 0 ∨ ¬Q

namespace Dat

variable (A : Dat)

/-- The span of `1` and of the generators which are present. -/
def sub : Subalgebra ℚ (E A.κ) where
  carrier := {u | (¬A.P → u.y = 0) ∧ (¬A.Q → u.z = 0) ∧ (¬A.R → u.w = 0)}
  mul_mem' {u v} hu hv := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [E.mul_y, hu.1 h, hv.1 h]; ring
    · rw [E.mul_z, hu.2.1 h, hv.2.1 h]; ring
    · have h0 : A.κ * (u.y * v.y) = 0 := by
        rcases A.h1 h with h' | h'
        · exact mul_eq_zero_of_left h' _
        · rw [hu.1 h', zero_mul, mul_zero]
      rw [E.mul_w, hu.2.2 h, hv.2.2 h, h0]; ring
  add_mem' {u v} hu hv := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [E.add_y, hu.1 h, hv.1 h, add_zero]
    · rw [E.add_z, hu.2.1 h, hv.2.1 h, add_zero]
    · rw [E.add_w, hu.2.2 h, hv.2.2 h, add_zero]
  algebraMap_mem' q := by
    rw [E.algebraMap_eq]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {A}

/-- Restrict an operator preserving the span. -/
def lift (T : E A.κ →ₗ[ℚ] E A.κ) (hT : ∀ u ∈ A.sub, T u ∈ A.sub) : A.sub →ₗ[ℚ] A.sub where
  toFun u := ⟨T u.1, hT _ u.2⟩
  map_add' u v := Subtype.ext (map_add T _ _)
  map_smul' q u := Subtype.ext (map_smul T _ _)

theorem pr_ok (n : ℕ) (u : E A.κ) (hu : u ∈ A.sub) : E.pr n u ∈ A.sub :=
  ⟨fun h => by rw [E.pr_y, hu.1 h, ite_self], fun h => by rw [E.pr_z, hu.2.1 h, ite_self],
    fun h => by rw [E.pr_w, hu.2.2 h, ite_self]⟩

theorem dl_ok (u : E A.κ) (hu : u ∈ A.sub) : E.dl A.l u ∈ A.sub :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => by
    rw [E.dl_w]
    rcases A.h2 h with h' | h'
    · rw [h', zero_mul]
    · rw [hu.2.1 h', mul_zero]⟩

def Pr (n : ℕ) : A.sub →ₗ[ℚ] A.sub := lift (E.pr n) (pr_ok n)

variable (A)

def gr (n : ℕ) : Submodule ℚ A.sub := LinearMap.eqLocus (Pr n) LinearMap.id

variable {A}

theorem mem_gr {n : ℕ} {u : A.sub} : u ∈ A.gr n ↔ E.pr n u.1 = u.1 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem Pr_mem (n : ℕ) (u : A.sub) : Pr n u ∈ A.gr n := mem_gr.mpr (E.pr_pr_same n _)

instance dsAdd : AddCommMonoid (DirectSum ℕ fun n => A.gr n) :=
  DirectSum.instAddCommMonoid ℕ _

instance dsZC : AddZeroClass (DirectSum ℕ fun n => A.gr n) :=
  (DirectSum.instAddCommMonoid ℕ fun n => A.gr n).toAddMonoid.toAddZeroClass

instance dsZ : AddZero (DirectSum ℕ fun n => A.gr n) :=
  (DirectSum.instAddCommMonoid ℕ fun n => A.gr n).toAddMonoid.toAddZeroClass.toAddZero

instance dsZero : Zero (DirectSum ℕ fun n => A.gr n) := (dsZ (A := A)).toZero

def dec : A.sub →+ DirectSum ℕ (fun n => A.gr n) :=
  ∑ n ∈ Finset.range 5, (DirectSum.of (fun n => A.gr n) n).comp
    ((Pr n).codRestrict (A.gr n) (Pr_mem n)).toAddMonoidHom

theorem dec_apply (u : A.sub) : dec u = ∑ n ∈ Finset.range 5,
    DirectSum.of (fun n => A.gr n) n ⟨Pr n u, Pr_mem n u⟩ := by
  simp only [dec, AddMonoidHom.finsetSum_apply]
  rfl

instance : GradedAlgebra A.gr where
  one_mem := mem_gr.mpr (by apply E.ext <;> simp)
  mul_mem i j u v hu hv := mem_gr.mpr (E.pr_mul (mem_gr.mp hu) (mem_gr.mp hv))
  decompose' := dec
  left_inv u := by
    rw [dec_apply, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    apply Subtype.ext
    change E.pr 0 u.1 + E.pr 1 u.1 + E.pr 2 u.1 + E.pr 3 u.1 + E.pr 4 u.1 = u.1
    apply E.ext <;> simp
  right_inv u := by
    induction u using DirectSum.induction_on with
    | zero => exact (congrArg dec (AddMonoidHom.map_zero _)).trans (AddMonoidHom.map_zero _)
    | add u v hu hv =>
      refine (congrArg dec (AddMonoidHom.map_add _ u v)).trans
        ((AddMonoidHom.map_add _ _ _).trans ?_)
      rw [hu, hv]
    | of i v =>
      rw [DirectSum.coeAddMonoidHom_of, dec_apply]
      have hv := mem_gr.mp v.2
      have key : ∀ n, n ≠ i →
          DirectSum.of (fun n => A.gr n) n ⟨Pr n v.1, Pr_mem n v.1⟩ = 0 := by
        intro n hn
        have : (⟨Pr n v.1, Pr_mem n v.1⟩ : A.gr n) = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          change E.pr n v.1.1 = 0
          rw [← hv]
          exact E.pr_pr_ne hn _
        rw [this, map_zero]
      have same : (⟨Pr i v.1, Pr_mem i v.1⟩ : A.gr i) = v :=
        Subtype.ext (Subtype.ext hv)
      by_cases hi : i < 5
      · rw [Finset.sum_eq_single i (fun n _ hn => key n hn)
          (fun h => absurd (Finset.mem_range.mpr hi) h), same]
      · rw [Finset.sum_eq_zero fun n hn => key n (by
          have := Finset.mem_range.mp hn; omega)]
        have : v = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          rcases E.hom_cases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h
          · omega
          · omega
          · omega
          · omega
          · exact h
        rw [this]
        exact (AddMonoidHom.map_zero _).symm

variable (A)

/-- The based dg-algebra of the data `A`. -/
def obj : CDGA where
  carrier := A.sub
  grading := A.gr
  d := lift (E.dl A.l) dl_ok
  d_mem n u hu := mem_gr.mpr (E.dl_pr _ (mem_gr.mp hu))
  d_d u := Subtype.ext (by
    change E.dl A.l (E.dl A.l u.1) = 0
    apply E.ext <;> simp)
  leibniz n u v hu := Subtype.ext (E.dl_mul _ _ (mem_gr.mp hu))
  comm m n u v hu hv := Subtype.ext (E.mul_comm_sign (mem_gr.mp hu) (mem_gr.mp hv))
  connected u hu := by
    have h := mem_gr.mp hu
    refine ⟨u.1.a, Subtype.ext ?_⟩
    change algebraMap ℚ (E A.κ) u.1.a = u.1
    rw [E.algebraMap_eq]
    exact E.ext rfl (congrArg E.y h) (congrArg E.z h) (congrArg E.w h)
  nontrivial := ⟨0, 1, fun h => zero_ne_one (α := ℚ) (congrArg (fun u : A.sub => u.1.a) h)⟩

end Dat

/-- Data for a morphism `y ↦ ε y`, `z ↦ δ z`, `w ↦ ω w`. -/
structure DatHom (A B : Dat) where
  ε : ℚ
  δ : ℚ
  ω : ℚ
  hκ : ω * A.κ = B.κ * ε ^ 2
  hl : ω * A.l = B.l * δ
  hP : ¬B.P → ε = 0 ∨ ¬A.P
  hQ : ¬B.Q → δ = 0 ∨ ¬A.Q
  hR : ¬B.R → ω = 0 ∨ ¬A.R

namespace DatHom

variable {A B : Dat} (F : DatHom A B)

def lam : E A.κ →ₐ[ℚ] E B.κ :=
  AlgHom.ofLinearMap
    { toFun := fun u => ⟨u.a, F.ε * u.y, F.δ * u.z, F.ω * u.w⟩
      map_add' := fun u v => by apply E.ext <;> simp <;> ring
      map_smul' := fun q u => by apply E.ext <;> simp <;> ring }
    (by apply E.ext <;> simp)
    (fun u v => by
      apply E.ext
      · simp
      · simp; ring
      · simp; ring
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, E.mul_w]
        linear_combination (u.y * v.y) * F.hκ)

theorem lam_ok (u : E A.κ) (hu : u ∈ A.sub) : F.lam u ∈ B.sub := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · change F.ε * u.y = 0
    rcases F.hP h with h' | h'
    · rw [h', zero_mul]
    · rw [hu.1 h', mul_zero]
  · change F.δ * u.z = 0
    rcases F.hQ h with h' | h'
    · rw [h', zero_mul]
    · rw [hu.2.1 h', mul_zero]
  · change F.ω * u.w = 0
    rcases F.hR h with h' | h'
    · rw [h', zero_mul]
    · rw [hu.2.2 h', mul_zero]

/-- The induced morphism of dg-algebras. -/
def hom : A.obj ⟶ B.obj := CDGA.Hom.mk
  { toFun := fun u => ⟨F.lam u.1, F.lam_ok _ u.2⟩
    map_one' := Subtype.ext (map_one F.lam)
    map_mul' := fun u v => Subtype.ext (map_mul F.lam _ _)
    map_zero' := Subtype.ext (map_zero F.lam)
    map_add' := fun u v => Subtype.ext (map_add F.lam _ _)
    commutes' := fun q => Subtype.ext (F.lam.commutes q) }
  (fun n u hu => Dat.mem_gr.mpr (by
    have h := Dat.mem_gr.mp hu
    change E.pr n (F.lam u.1) = F.lam u.1
    conv_rhs => rw [← h]
    apply E.ext
    · rfl
    · change (if n = 2 then F.ε * u.1.y else 0) = F.ε * (if n = 2 then u.1.y else 0)
      rw [mul_ite, mul_zero]
    · change (if n = 3 then F.δ * u.1.z else 0) = F.δ * (if n = 3 then u.1.z else 0)
      rw [mul_ite, mul_zero]
    · change (if n = 4 then F.ω * u.1.w else 0) = F.ω * (if n = 4 then u.1.w else 0)
      rw [mul_ite, mul_zero]))
  (fun u => Subtype.ext (by
    change F.lam (E.dl A.l u.1) = E.dl B.l (F.lam u.1)
    apply E.ext
    · rfl
    · exact mul_zero _
    · exact mul_zero _
    · change F.ω * (A.l * u.1.z) = B.l * (F.δ * u.1.z)
      linear_combination u.1.z * F.hl))

end DatHom

/-- Two morphisms out of `A.obj` into `B.obj` agree when they agree on coefficients. -/
theorem obj_ext {A B : Dat} {f g : A.obj ⟶ B.obj}
    (h : ∀ u : A.sub, (CDGA.Hom.alg f u : B.sub).1 = (CDGA.Hom.alg g u : B.sub).1) : f = g :=
  CDGA.Hom.ext (AlgHom.ext fun u => Subtype.ext (h u))

/-- The sign `±1` as a rational number. -/
def sg (e : ℤˣ) : ℚ := ((e : ℤ) : ℚ)

theorem sg_mul (a b : ℤˣ) : sg (a * b) = sg a * sg b := by simp [sg]
theorem sg_one : sg 1 = 1 := by simp [sg]
theorem sg_sq (a : ℤˣ) : sg a ^ 2 = 1 := by rw [pow_two, ← sg_mul, Int.units_mul_self, sg_one]

open Classical in
/-- The indicator of a proposition. -/
def ind (P : Prop) : ℚ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬P) : ind P = 0 := if_neg h

/-- `M = ℚ⟨1, y, z, w⟩`, `y² = w = d z`, the generators being present when `P` holds. -/
abbrev dM (P : Prop) : Dat := ⟨1, 1, P, P, P, Or.inr, Or.inr⟩

/-- `N = ℚ⟨1, y⟩`, `y² = 0`, the generator being present when `P` holds. -/
abbrev dN (P : Prop) : Dat := ⟨0, 0, P, False, False, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

/-- `ℚ⟨1, z⟩` with zero differential. -/
abbrev dC : Dat := ⟨0, 0, False, True, False, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

/-- The action `y ↦ e y`, followed by the augmentation when `P'` fails. -/
def sM (e : ℤˣ) (P P' : Prop) : DatHom (dM P) (dM P') where
  ε := sg e * ind P'
  δ := ind P'
  ω := ind P'
  hκ := by
    rw [mul_pow, sg_sq]
    by_cases h : P'
    · rw [ind_pos h]; norm_num
    · rw [ind_neg h]; norm_num
  hl := mul_comm _ _
  hP h := Or.inl (by rw [ind_neg h, mul_zero])
  hQ h := Or.inl (ind_neg h)
  hR h := Or.inl (ind_neg h)

/-- The action `y ↦ e y`, followed by the augmentation when `P'` fails. -/
def sN (e : ℤˣ) (P P' : Prop) : DatHom (dN P) (dN P') where
  ε := sg e * ind P'
  δ := 0
  ω := 0
  hκ := by simp
  hl := by simp
  hP h := Or.inl (by rw [ind_neg h, mul_zero])
  hQ _ := Or.inl rfl
  hR _ := Or.inl rfl

/-- The projection `M → N` with kernel `⟨z, w⟩`. -/
def tH (P : Prop) : DatHom (dM P) (dN P) where
  ε := 1
  δ := 0
  ω := 0
  hκ := by simp
  hl := by simp
  hP h := Or.inr h
  hQ _ := Or.inl rfl
  hR _ := Or.inl rfl

/-- The invariant map `y ↦ 0`, `z ↦ z`, `w ↦ 0`. -/
def aH (P : Prop) : DatHom (dM P) dC where
  ε := 0
  δ := 1
  ω := 0
  hκ := by simp
  hl := by simp
  hP _ := Or.inl rfl
  hQ h := absurd trivial h
  hR _ := Or.inl rfl

/-! ### The projection is a surjective quasi-isomorphism -/

/-- An elementwise criterion for quasi-isomorphisms. -/
theorem quasiIso_of {A B : CDGA} (f : A ⟶ B)
    (inj : ∀ x, A.d x = 0 → (∃ y, B.d y = CDGA.Hom.alg f x) → ∃ z, A.d z = x)
    (surj : ∀ y, B.d y = 0 → ∃ x, A.d x = 0 ∧ ∃ z, B.d z = CDGA.Hom.alg f x - y) :
    CDGA.IsQuasiIso f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h1 : (Submodule.Quotient.mk (CDGA.cocyclesMap f ⟨x, hx⟩) : CDGA.Cohomology B) = 0 := hc
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨z, hz⟩ := inj x hx ⟨y, hy⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨z, hz⟩
  · intro c
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, hx, z, hz⟩ := surj y hy
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
    change (Submodule.Quotient.mk (CDGA.cocyclesMap f ⟨x, hx⟩) : CDGA.Cohomology B) = _
    rw [Submodule.Quotient.eq]
    exact ⟨z, hz⟩

/-- Every element of `N` lifts to a cocycle of `M`. -/
theorem tH_lift (P : Prop) (y : (dN P).sub) :
    ∃ x : (dM P).sub, E.dl 1 x.1 = 0 ∧ (tH P).lam x.1 = y.1 := by
  refine ⟨⟨⟨y.1.a, y.1.y, 0, 0⟩, y.2.1, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · exact E.ext rfl rfl rfl (mul_zero _)
  · exact E.ext rfl (one_mul _) ((mul_zero _).trans (y.2.2.1 not_false).symm)
      ((mul_zero _).trans (y.2.2.2 not_false).symm)

theorem tH_qis (P : Prop) : CDGA.IsQuasiIso (tH P).hom := by
  apply quasiIso_of
  · rintro x hx ⟨y, hy⟩
    have hx' : E.dl 1 x.1 = 0 := congrArg Subtype.val hx
    have hy' : E.dl 0 y.1 = (tH P).lam x.1 := congrArg Subtype.val hy
    have hz : x.1.z = 0 := (one_mul _).symm.trans (congrArg E.w hx')
    have ha : x.1.a = 0 := (congrArg E.a hy').symm
    have hY : x.1.y = 0 := (one_mul _).symm.trans (congrArg E.y hy').symm
    refine ⟨(⟨⟨0, 0, x.1.w, 0⟩, fun _ => rfl, x.2.2.2, fun _ => rfl⟩ : (dM P).sub), ?_⟩
    exact Subtype.ext (E.ext ha.symm hY.symm hz.symm (one_mul _))
  · intro y _
    obtain ⟨x, h1, h2⟩ := tH_lift P y
    refine ⟨x, Subtype.ext h1, 0, ?_⟩
    rw [map_zero]
    exact (sub_eq_zero.mpr (Subtype.ext h2)).symm

theorem tH_surj (P : Prop) : Function.Surjective (CDGA.Hom.alg (tH P).hom) := fun y => by
  obtain ⟨x, _, h⟩ := tH_lift P y
  exact ⟨x, Subtype.ext h⟩

/-! ### Functors on the orbit category of `{1, -1}` -/

theorem mk_inj {K : Subgroup ℤˣ} (hK : K = ⊥) {a b : ℤˣ}
    (h : (a : ℤˣ ⧸ K) = (b : ℤˣ ⧸ K)) : a = b := by
  have h' := QuotientGroup.eq.mp h
  rw [hK, Subgroup.mem_bot] at h'
  exact inv_mul_eq_one.mp h'

/-- The image of the base point. -/
def pt {H K : Orb ℤˣ} (σ : H ⟶ K) : ℤˣ ⧸ K.subgroup :=
  Orb.toMap σ ((1 : ℤˣ) : ℤˣ ⧸ H.subgroup)

theorem toMap_mk {H K : Orb ℤˣ} (σ : H ⟶ K) (a : ℤˣ) :
    Orb.toMap σ (a : ℤˣ ⧸ H.subgroup) = a • pt σ := by
  rw [pt, ← map_smul]
  congr 1
  change _ = ((a * 1 : ℤˣ) : ℤˣ ⧸ H.subgroup)
  rw [mul_one]

theorem orb_ext {H K : Orb ℤˣ} {σ τ : H ⟶ K} (h : pt σ = pt τ) : σ = τ := by
  refine MulActionHom.ext fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H a => exact (toMap_mk σ a).trans ((congrArg _ h).trans (toMap_mk τ a).symm)

/-- The sign of a morphism (meaningful when the target is the free orbit). -/
def sgn {H K : Orb ℤˣ} (σ : H ⟶ K) : ℤˣ := Quotient.out (pt σ)

theorem mk_sgn {H K : Orb ℤˣ} (σ : H ⟶ K) : ((sgn σ : ℤˣ) : ℤˣ ⧸ K.subgroup) = pt σ :=
  Quotient.out_eq _

theorem hbot {H K : Orb ℤˣ} (σ : H ⟶ K) (hK : K.subgroup = ⊥) : H.subgroup = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  have h1 : ((h : ℤˣ) : ℤˣ ⧸ H.subgroup) = ((1 : ℤˣ) : ℤˣ ⧸ H.subgroup) :=
    QuotientGroup.eq.mpr (by simpa using H.subgroup.inv_mem hh)
  have h2 : h • pt σ = pt σ := by
    rw [← toMap_mk, h1]
    rfl
  rw [← mk_sgn] at h2
  have h3 : h * sgn σ = sgn σ := mk_inj hK h2
  exact mul_eq_right.mp h3

theorem sgn_id {H : Orb ℤˣ} (hH : H.subgroup = ⊥) : sgn (𝟙 H) = 1 :=
  mk_inj hH (mk_sgn _)

theorem sgn_comp {H K L : Orb ℤˣ} (σ : H ⟶ K) (τ : K ⟶ L) (hL : L.subgroup = ⊥) :
    sgn (σ ≫ τ) = sgn σ * sgn τ := by
  apply mk_inj hL
  rw [mk_sgn]
  change Orb.toMap τ (pt σ) = _
  rw [← mk_sgn σ, toMap_mk, ← mk_sgn τ]
  rfl

/-- `M` with the sign action, extended by `ℚ` off the free orbit. -/
def FM : Orb ℤˣ ⥤ CDGA where
  obj H := (dM (H.subgroup = ⊥)).obj
  map {H K} σ := (sM (sgn σ) (H.subgroup = ⊥) (K.subgroup = ⊥)).hom
  map_id H := obj_ext fun u => by
    by_cases h : H.subgroup = ⊥
    · refine E.ext rfl ?_ ?_ ?_
      · change sg (sgn (𝟙 H)) * ind _ * u.1.y = u.1.y
        rw [sgn_id h, sg_one, ind_pos h, one_mul, one_mul]
      · change ind _ * u.1.z = u.1.z
        rw [ind_pos h, one_mul]
      · change ind _ * u.1.w = u.1.w
        rw [ind_pos h, one_mul]
    · refine E.ext rfl ?_ ?_ ?_
      · change _ * u.1.y = u.1.y
        rw [u.2.1 h, mul_zero]
      · change _ * u.1.z = u.1.z
        rw [u.2.2.1 h, mul_zero]
      · change _ * u.1.w = u.1.w
        rw [u.2.2.2 h, mul_zero]
  map_comp {H K L} σ τ := obj_ext fun u => by
    have e : ind (L.subgroup = ⊥) = ind (L.subgroup = ⊥) * ind (K.subgroup = ⊥) := by
      by_cases h : L.subgroup = ⊥
      · rw [ind_pos h, ind_pos (hbot τ h), one_mul]
      · rw [ind_neg h, zero_mul]
    refine E.ext rfl ?_ ?_ ?_
    · change sg (sgn (σ ≫ τ)) * ind (L.subgroup = ⊥) * u.1.y =
        sg (sgn τ) * ind (L.subgroup = ⊥) * (sg (sgn σ) * ind (K.subgroup = ⊥) * u.1.y)
      by_cases h : L.subgroup = ⊥
      · rw [sgn_comp σ τ h, sg_mul, ind_pos h, ind_pos (hbot τ h)]
        ring
      · rw [ind_neg h]
        ring
    · change ind (L.subgroup = ⊥) * u.1.z =
        ind (L.subgroup = ⊥) * (ind (K.subgroup = ⊥) * u.1.z)
      rw [← mul_assoc, ← e]
    · change ind (L.subgroup = ⊥) * u.1.w =
        ind (L.subgroup = ⊥) * (ind (K.subgroup = ⊥) * u.1.w)
      rw [← mul_assoc, ← e]

/-- `N` with the sign action, extended by `ℚ` off the free orbit. -/
def FN : Orb ℤˣ ⥤ CDGA where
  obj H := (dN (H.subgroup = ⊥)).obj
  map {H K} σ := (sN (sgn σ) (H.subgroup = ⊥) (K.subgroup = ⊥)).hom
  map_id H := obj_ext fun u => by
    refine E.ext rfl ?_ ?_ ?_
    · change sg (sgn (𝟙 H)) * ind _ * u.1.y = u.1.y
      by_cases h : H.subgroup = ⊥
      · rw [sgn_id h, sg_one, ind_pos h, one_mul, one_mul]
      · rw [u.2.1 h, mul_zero]
    · change _ * u.1.z = u.1.z
      rw [u.2.2.1 not_false, mul_zero]
    · change _ * u.1.w = u.1.w
      rw [u.2.2.2 not_false, mul_zero]
  map_comp {H K L} σ τ := obj_ext fun u => by
    refine E.ext rfl ?_ ?_ ?_
    · change sg (sgn (σ ≫ τ)) * ind (L.subgroup = ⊥) * u.1.y =
        sg (sgn τ) * ind (L.subgroup = ⊥) * (sg (sgn σ) * ind (K.subgroup = ⊥) * u.1.y)
      by_cases h : L.subgroup = ⊥
      · rw [sgn_comp σ τ h, sg_mul, ind_pos h, ind_pos (hbot τ h)]
        ring
      · rw [ind_neg h]
        ring
    · change (0 : ℚ) * u.1.z = 0 * (0 * u.1.z)
      ring
    · change (0 : ℚ) * u.1.w = 0 * (0 * u.1.w)
      ring

/-- The trivial fibration `FM ⟶ FN`. -/
def Ft : FM ⟶ FN where
  app H := (tH (H.subgroup = ⊥)).hom
  naturality H K σ := obj_ext fun u => by
    refine E.ext rfl ?_ ?_ ?_
    · change (1 : ℚ) * (sg (sgn σ) * ind (K.subgroup = ⊥) * u.1.y) =
        sg (sgn σ) * ind (K.subgroup = ⊥) * (1 * u.1.y)
      ring
    · change (0 : ℚ) * (ind (K.subgroup = ⊥) * u.1.z) = 0 * (0 * u.1.z)
      ring
    · change (0 : ℚ) * (ind (K.subgroup = ⊥) * u.1.w) = 0 * (0 * u.1.w)
      ring

/-! ### Injectivity of functors supported on the free orbit -/

/-- The free orbit, its nontrivial automorphism, and the trivial orbit. -/
def o : Orb ℤˣ := ⟨⊥⟩

def s : o ⟶ o :=
  ({ toFun := fun q => (-1 : ℤˣ) • q
     map_smul' := fun a q => smul_comm _ _ _ } : (ℤˣ ⧸ o.subgroup) →[ℤˣ] (ℤˣ ⧸ o.subgroup))

def top : Orb ℤˣ := ⟨⊤⟩

def c : o ⟶ top :=
  ({ toFun := fun _ => ((1 : ℤˣ) : ℤˣ ⧸ top.subgroup)
     map_smul' := fun a q => QuotientGroup.eq.mpr (Subgroup.mem_top _) } :
    (ℤˣ ⧸ o.subgroup) →[ℤˣ] (ℤˣ ⧸ top.subgroup))

theorem pt_s : pt s = ((-1 : ℤˣ) : ℤˣ ⧸ o.subgroup) := by
  change (((-1 : ℤˣ) * 1 : ℤˣ) : ℤˣ ⧸ o.subgroup) = _
  rw [mul_one]

theorem s_s : s ≫ s = 𝟙 o := by
  refine MulActionHom.ext fun q => ?_
  change (-1 : ℤˣ) • (-1 : ℤˣ) • q = q
  rw [smul_smul]
  simp

theorem s_c : s ≫ c = c := rfl

theorem end_o (τ : o ⟶ o) : τ = 𝟙 o ∨ τ = s := by
  rcases Int.units_eq_one_or (sgn τ) with h | h
  · left
    apply orb_ext
    rw [← mk_sgn τ, h]
    rfl
  · right
    apply orb_ext
    rw [← mk_sgn τ, h, pt_s]

theorem eq_o {H : Orb ℤˣ} (h : H.subgroup = ⊥) : H = o := by
  cases H
  exact congrArg Orb.mk h

/-- Maschke averaging: functors vanishing off the free orbit are injective. -/
theorem inj_of_zero (F : Orb ℤˣ ⥤ ModuleCat ℚ)
    (hF : ∀ H : Orb ℤˣ, H ≠ o → Limits.IsZero (F.obj H)) : Injective F := by
  classical
  refine ⟨fun {X Y} g f hf => ?_⟩
  have hm : Mono (f.app o) := inferInstance
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (f.app o).hom
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp hm))
  let r : Y.obj o ⟶ F.obj o := ModuleCat.ofHom l ≫ g.app o
  have hr : f.app o ≫ r = g.app o := by
    have : f.app o ≫ ModuleCat.ofHom l = 𝟙 _ := ModuleCat.hom_ext hl
    rw [← Category.assoc, this, Category.id_comp]
  let h0 : Y.obj o ⟶ F.obj o := (1 / 2 : ℚ) • (r + Y.map s ≫ r ≫ F.map s)
  have Fss : F.map s ≫ F.map s = 𝟙 _ := by rw [← F.map_comp, s_s, F.map_id]
  have Yss : Y.map s ≫ Y.map s = 𝟙 _ := by rw [← Y.map_comp, s_s, Y.map_id]
  have h0f : f.app o ≫ h0 = g.app o := by
    have e : f.app o ≫ Y.map s ≫ r ≫ F.map s = g.app o := by
      rw [← Category.assoc, ← f.naturality, Category.assoc, ← Category.assoc (f.app o), hr,
        ← Category.assoc, g.naturality, Category.assoc, Fss, Category.comp_id]
    simp only [h0, Linear.comp_smul, Preadditive.comp_add, hr, e]
    rw [← two_smul ℚ, smul_smul]
    norm_num
  have h0s : Y.map s ≫ h0 = h0 ≫ F.map s := by
    simp only [h0, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, Fss, Category.comp_id]
    rw [← Category.assoc (Y.map s) (Y.map s), Yss, Category.id_comp, add_comm]
  have h0n : ∀ τ : o ⟶ o, Y.map τ ≫ h0 = h0 ≫ F.map τ := by
    intro τ
    rcases end_o τ with rfl | rfl
    · rw [Y.map_id, F.map_id, Category.id_comp, Category.comp_id]
    · exact h0s
  let h : ∀ H, Y.obj H ⟶ F.obj H := fun H =>
    if hH : H = o then eqToHom (congrArg Y.obj hH) ≫ h0 ≫ eqToHom (congrArg F.obj hH.symm) else 0
  have ho : h o = h0 := by simp [h]
  refine ⟨{ app := h, naturality := ?_ }, ?_⟩
  · intro H K τ
    by_cases hK : K = o
    · have hH : H = o := eq_o (hbot τ (by rw [hK]; rfl))
      subst hK
      subst hH
      rw [ho]
      exact h0n τ
    · exact (hF K hK).eq_of_tgt _ _
  · ext H : 2
    by_cases hH : H = o
    · subst hH
      change f.app _ ≫ h _ = _
      rw [ho]
      exact h0f
    · exact (hF H hH).eq_of_tgt _ _

theorem Ft_mem : (scullWeq ℤˣ ⊓ scullFib ℤˣ) Ft := by
  refine ⟨fun H => tH_qis _, fun H => tH_surj _, fun n hn => inj_of_zero _ fun H hH => ?_⟩
  have hsub : Subsingleton ((FM ⋙ CDGA.degree n).obj H) := by
    constructor
    intro x y
    apply Subtype.ext
    have hb : ¬H.subgroup = ⊥ := fun h => hH (eq_o h)
    have h0 : ∀ u : (FM.obj H).grading n, (u.1 : (dM (H.subgroup = ⊥)).sub).1 = 0 := fun u => by
      have h := congrArg E.a (Dat.mem_gr.mp u.2)
      exact E.ext (h.symm.trans (if_neg hn.ne')) (u.1.2.1 hb) (u.1.2.2.1 hb) (u.1.2.2.2 hb)
    exact Subtype.ext ((h0 x).trans (h0 y).symm)
  exact Limits.IsZero.of_mono
    ((Limits.kernel.ι (Functor.whiskerRight Ft (CDGA.degree n))).app H)
    (ModuleCat.isZero_of_subsingleton _)

/-! ### The space `ℂˣ` with the sign action -/

theorem fixed_bot {H : Subgroup ℤˣ} (x : Fixed ℂˣ H) : H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  rcases Int.units_eq_one_or h with rfl | rfl
  · rfl
  · exfalso
    have h1 := congrArg Units.val (x.2 _ hh)
    have h2 : (((-1 : ℤˣ) • x.1 : ℂˣ) : ℂ) = -(x.1 : ℂ) := by
      change (-1 : ℤˣ) • (x.1 : ℂ) = _
      simp [Units.smul_def]
    rw [h2] at h1
    exact x.1.ne_zero (self_eq_neg.mp h1.symm)

instance : ContinuousConstSMul ℤˣ ℂˣ where
  continuous_const_smul k := by
    have h : (fun x : ℂˣ => k • x) = fun x => (k • (1 : ℂˣ)) * x := by
      funext x
      refine Units.ext ?_
      change k • (x : ℂ) = (k • (1 : ℂ)) * (x : ℂ)
      rw [smul_mul_assoc, one_mul]
    rw [h]
    exact continuous_const.mul continuous_id

instance : PathConnectedSpace (Fixed ℂˣ o.subgroup) := by
  let j : ℂˣ → Fixed ℂˣ o.subgroup := fun x => ⟨x, fun h hh => by
    have : h = 1 := hh
    rw [this, one_smul]⟩
  have hj : Function.Surjective j := fun y => ⟨y.1, rfl⟩
  exact hj.pathConnectedSpace (continuous_id.subtype_mk _)

/-- A point of the fundamental category over the free orbit. -/
def e : FundCat ℤˣ ℂˣ where
  base := Opposite.op o
  fiber := FundamentalGroupoid.mk (Classical.arbitrary (Fixed ℂˣ o.subgroup))

theorem exists_loop : ∃ m : e ⟶ e, m.base = s.op := by
  let a : Fixed ℂˣ o.subgroup := fixedMap s (Classical.arbitrary _)
  let b : Fixed ℂˣ o.subgroup := Classical.arbitrary _
  have γ := FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b))
  exact ⟨Grothendieck.Hom.mk s.op γ, rfl⟩

/-! ### Colimits of dg-algebras, and existence of `p_!` -/

instance (A : CDGA) : Nontrivial A.carrier := A.nontrivial

theorem scalar_inj (A : CDGA) : Function.Injective (algebraMap ℚ A.carrier) :=
  (algebraMap ℚ A.carrier).injective

/-- The degree `0` component of an element, as a scalar. -/
theorem ex_base (A : CDGA) (x : A.carrier) :
    ∃ q : ℚ, algebraMap ℚ A.carrier q = GradedRing.projZeroRingHom A.grading x :=
  A.connected _ (SetLike.coe_mem _)

/-- The base `A → A⁰ = ℚ`. -/
def base (A : CDGA) : A.carrier →ₐ[ℚ] ℚ where
  toFun x := (ex_base A x).choose
  map_one' := scalar_inj A (by rw [(ex_base A 1).choose_spec, map_one, map_one])
  map_mul' x y := scalar_inj A (by
    rw [(ex_base A (x * y)).choose_spec, map_mul, map_mul, (ex_base A x).choose_spec,
      (ex_base A y).choose_spec])
  map_zero' := scalar_inj A (by rw [(ex_base A 0).choose_spec, map_zero, map_zero])
  map_add' x y := scalar_inj A (by
    rw [(ex_base A (x + y)).choose_spec, map_add, map_add, (ex_base A x).choose_spec,
      (ex_base A y).choose_spec])
  commutes' q := scalar_inj A (by
    rw [(ex_base A _).choose_spec]
    exact DirectSum.decompose_of_mem_same A.grading (SetLike.algebraMap_mem_graded A.grading q))

theorem base_spec (A : CDGA) (x : A.carrier) : algebraMap ℚ A.carrier (base A x) =
    (DirectSum.decompose A.grading x 0 : A.carrier) := (ex_base A x).choose_spec

theorem base_pos (A : CDGA) {n : ℕ} (hn : n ≠ 0) {x : A.carrier} (hx : x ∈ A.grading n) :
    base A x = 0 := scalar_inj A (by
  rw [base_spec, DirectSum.decompose_of_mem_ne A.grading hx hn, map_zero])

/-- An algebra map to `ℚ` killing the positive degrees is the base. -/
theorem base_unique (A : CDGA) (f : A.carrier →ₐ[ℚ] ℚ)
    (hf : ∀ n, n ≠ 0 → ∀ x ∈ A.grading n, f x = 0) : f = base A := by
  refine AlgHom.ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero]
  | @homogeneous n m =>
    by_cases hn : n = 0
    · subst hn
      obtain ⟨q, hq⟩ := A.connected _ m.2
      rw [← hq, AlgHom.commutes, AlgHom.commutes]
    · rw [hf n hn _ m.2, base_pos A hn m.2]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Every morphism preserves the bases. -/
theorem base_natural {A B : CDGA} (f : A ⟶ B) (x : A.carrier) :
    base B (CDGA.Hom.alg f x) = base A x :=
  DFunLike.congr_fun (base_unique A ((base B).comp (CDGA.Hom.alg f)) fun n hn x hx =>
    base_pos B hn (CDGA.Hom.map_mem f n x hx)) x

theorem base_d (A : CDGA) (x : A.carrier) : base A (A.d x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn A.grading with
  | zero => rw [map_zero, map_zero]
  | homogeneous m => exact base_pos A (Nat.succ_ne_zero _) (A.d_mem _ _ m.2)
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The based dg-algebra `ℚ`. -/
def unit : CDGA := (dN False).obj

/-- The base as a morphism to `ℚ`. -/
def toUnit (A : CDGA) : A ⟶ unit := CDGA.Hom.mk
  ((Algebra.ofId ℚ unit.carrier).comp (base A))
  (fun n x hx => by
    change algebraMap ℚ unit.carrier (base A x) ∈ unit.grading n
    by_cases hn : n = 0
    · subst hn
      exact SetLike.algebraMap_mem_graded unit.grading _
    · rw [base_pos A hn hx, map_zero]
      exact Submodule.zero_mem _)
  (fun x => by
    change algebraMap ℚ unit.carrier (base A (A.d x)) =
      unit.d (algebraMap ℚ unit.carrier (base A x))
    rw [base_d, map_zero]
    refine Subtype.ext (E.ext rfl rfl rfl ?_)
    exact (zero_mul _).symm)

theorem unit_scalar (x : unit.carrier) : algebraMap ℚ unit.carrier (base unit x) = x := by
  have h : ∀ x : unit.carrier, ∃ q : ℚ, algebraMap ℚ unit.carrier q = x := fun x => by
    refine ⟨(x : (dN False).sub).1.a, Subtype.ext ?_⟩
    change algebraMap ℚ (E 0) _ = _
    rw [E.algebraMap_eq]
    exact E.ext rfl ((x : (dN False).sub).2.1 not_false).symm
      ((x : (dN False).sub).2.2.1 not_false).symm ((x : (dN False).sub).2.2.2 not_false).symm
  obtain ⟨q, rfl⟩ := h x
  rw [AlgHom.commutes]
  rfl

/-- `ℚ` is terminal: the base is the only morphism to it. -/
theorem toUnit_unique {A : CDGA} (f : A ⟶ unit) : f = toUnit A :=
  CDGA.Hom.ext (AlgHom.ext fun x => by
    change CDGA.Hom.alg f x = algebraMap ℚ unit.carrier (base A x)
    rw [← base_natural f x, unit_scalar])

/-- Every morphism is a map over `ℚ`, that is, a based map. -/
theorem toUnit_natural {A B : CDGA} (f : A ⟶ B) : f ≫ toUnit B = toUnit A := toUnit_unique _

namespace Colim

variable {J : Type} [SmallCategory J] (D : J ⥤ CDGA)

/-- The free algebra on all elements of all algebras of the diagram. -/
abbrev Fr : Type := FreeAlgebra ℚ (Σ j, (D.obj j).carrier)

/-- Evaluation of formal expressions in a cocone. -/
def ev (c : Limits.Cocone D) : Fr D →ₐ[ℚ] c.pt.carrier :=
  FreeAlgebra.lift ℚ fun p => CDGA.Hom.alg (c.ι.app p.1) p.2

theorem ev_ι (c : Limits.Cocone D) (j : J) (a : (D.obj j).carrier) :
    ev D c (FreeAlgebra.ι ℚ ⟨j, a⟩) = CDGA.Hom.alg (c.ι.app j) a :=
  FreeAlgebra.lift_ι_apply _ _

/-- Two expressions are identified when they agree in every cocone. -/
def Rl (x y : Fr D) : Prop := ∀ c, ev D c x = ev D c y

/-- The carrier of the colimit. -/
def Q : Type := RingQuot (Rl D)

instance : Ring (Q D) := inferInstanceAs (Ring (RingQuot (Rl D)))
instance : Algebra ℚ (Q D) := inferInstanceAs (Algebra ℚ (RingQuot (Rl D)))

def mk : Fr D →ₐ[ℚ] Q D := RingQuot.mkAlgHom ℚ (Rl D)

theorem mk_surj : Function.Surjective (mk D) := RingQuot.mkAlgHom_surjective ℚ (Rl D)

def evQ (c : Limits.Cocone D) : Q D →ₐ[ℚ] c.pt.carrier :=
  RingQuot.liftAlgHom ℚ ⟨ev D c, fun _ _ h => h c⟩

theorem evQ_mk (c : Limits.Cocone D) (x : Fr D) : evQ D c (mk D x) = ev D c x :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _

variable {D} in
theorem sep {x y : Q D} (h : ∀ c, evQ D c x = evQ D c y) : x = y := by
  obtain ⟨x, rfl⟩ := mk_surj D x
  obtain ⟨y, rfl⟩ := mk_surj D y
  refine RingQuot.mkAlgHom_rel ℚ (s := Rl D) fun c => ?_
  rw [← evQ_mk, ← evQ_mk, h]

/-- Elements of degree `n` having a differential. -/
def G (n : ℕ) : Submodule ℚ (Q D) where
  carrier := {x | (∀ c, evQ D c x ∈ c.pt.grading n) ∧ ∃ y, ∀ c, evQ D c y = c.pt.d (evQ D c x)}
  zero_mem' := ⟨fun c => by rw [map_zero]; exact Submodule.zero_mem _, 0, fun c => by simp⟩
  add_mem' := by
    rintro x y ⟨hx, x', hx'⟩ ⟨hy, y', hy'⟩
    exact ⟨fun c => by rw [map_add]; exact Submodule.add_mem _ (hx c) (hy c),
      x' + y', fun c => by rw [map_add, map_add, map_add, hx', hy']⟩
  smul_mem' := by
    rintro q x ⟨hx, x', hx'⟩
    exact ⟨fun c => by rw [map_smul]; exact Submodule.smul_mem _ _ (hx c),
      q • x', fun c => by rw [map_smul, map_smul, map_smul, hx']⟩

theorem d_one' (A : CDGA) : A.d 1 = 0 := by
  have h := A.leibniz 0 1 1 SetLike.GradedOne.one_mem
  rw [mul_one, one_mul, mul_one, pow_zero, one_smul] at h
  exact left_eq_add.mp h

instance : SetLike.GradedMonoid (G D) where
  one_mem := ⟨fun c => by rw [map_one]; exact SetLike.GradedOne.one_mem, 0, fun c => by
    rw [map_one, map_zero, d_one']⟩
  mul_mem := by
    rintro m n x y ⟨hx, x', hx'⟩ ⟨hy, y', hy'⟩
    exact ⟨fun c => by rw [map_mul]; exact SetLike.GradedMul.mul_mem (hx c) (hy c),
      x' * y + (-1 : ℚ) ^ m • (x * y'), fun c => by
        rw [map_mul, c.pt.leibniz m _ _ (hx c), map_add, map_smul, map_mul, map_mul, hx', hy']⟩

theorem gen_mem (j : J) (a : (D.obj j).carrier) :
    mk D (FreeAlgebra.ι ℚ ⟨j, a⟩) ∈ (DirectSum.coeAlgHom (G D)).range := by
  induction a using DirectSum.Decomposition.inductionOn (D.obj j).grading with
  | zero =>
    have : mk D (FreeAlgebra.ι ℚ ⟨j, 0⟩) = 0 := sep fun c => by
      rw [evQ_mk, ev_ι, map_zero, map_zero]
    rw [this]
    exact Subalgebra.zero_mem _
  | @homogeneous n m =>
    refine ⟨DirectSum.of (fun n => G D n) n ⟨mk D (FreeAlgebra.ι ℚ ⟨j, m.1⟩), fun c => ?_,
      mk D (FreeAlgebra.ι ℚ ⟨j, (D.obj j).d m.1⟩), fun c => ?_⟩, ?_⟩
    · rw [evQ_mk, ev_ι]
      exact CDGA.Hom.map_mem (c.ι.app j) _ _ m.2
    · rw [evQ_mk, ev_ι, evQ_mk, ev_ι]
      exact CDGA.Hom.map_d (c.ι.app j) _
    · exact DirectSum.coeAlgHom_of _ _ _
  | add x y hx hy =>
    have : mk D (FreeAlgebra.ι ℚ ⟨j, x + y⟩) =
        mk D (FreeAlgebra.ι ℚ ⟨j, x⟩) + mk D (FreeAlgebra.ι ℚ ⟨j, y⟩) := sep fun c => by
      rw [map_add, evQ_mk, evQ_mk, evQ_mk, ev_ι, ev_ι, ev_ι, map_add]
    rw [this]
    exact Subalgebra.add_mem _ hx hy

theorem coe_surj (x : Q D) : x ∈ (DirectSum.coeAlgHom (G D)).range := by
  obtain ⟨x, rfl⟩ := mk_surj D x
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | grade1 p => exact gen_mem D p.1 p.2
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb

theorem component (c : Limits.Cocone D) (f : DirectSum ℕ fun n => G D n) (n : ℕ) :
    (DirectSum.decompose c.pt.grading (evQ D c (DirectSum.coeAlgHom (G D) f)) n :
      c.pt.carrier) = evQ D c (f n) := by
  classical
  induction f using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [DirectSum.coeAlgHom_of]
    by_cases h : i = n
    · subst h
      rw [DirectSum.decompose_of_mem_same _ (y.2.1 c), DirectSum.of_eq_same]
    · rw [DirectSum.decompose_of_mem_ne _ (y.2.1 c) h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      simp
  | add x y hx hy =>
    rw [map_add, map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
      DirectSum.add_apply, Submodule.coe_add, map_add]

theorem internal : DirectSum.IsInternal (G D) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    refine DFinsupp.ext fun n => Subtype.ext (sep fun c => ?_)
    have h := component D c f n
    have hf' : DirectSum.coeAlgHom (G D) f = 0 := hf
    rw [hf', map_zero, DirectSum.decompose_zero] at h
    exact h.symm.trans (map_zero _).symm
  · intro x
    obtain ⟨f, hf⟩ := coe_surj D x
    exact ⟨f, hf⟩

instance : GradedAlgebra (G D) where
  toGradedMonoid := inferInstance
  toDecomposition := (internal D).chooseDecomposition

theorem ex_d (x : Q D) : ∃ y, ∀ c, evQ D c y = c.pt.d (evQ D c x) := by
  obtain ⟨f, rfl⟩ := coe_surj D x
  induction f using DirectSum.induction_on with
  | zero => exact ⟨0, fun c => by simp⟩
  | of i y =>
    obtain ⟨z, hz⟩ := y.2.2
    exact ⟨z, fun c => by
      rw [hz]
      exact congrArg (fun t => c.pt.d (evQ D c t)) (DirectSum.coeAlgHom_of (G D) i y).symm⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', fun c => ?_⟩
    rw [map_add, hx, hy, ← map_add, ← map_add]
    exact congrArg (fun t => c.pt.d (evQ D c t))
      (map_add (DirectSum.coeAlgHom (G D)) x y).symm

def dQ : Q D →ₗ[ℚ] Q D where
  toFun x := (ex_d D x).choose
  map_add' x y := sep fun c => by
    rw [(ex_d D (x + y)).choose_spec, map_add, map_add, map_add, (ex_d D x).choose_spec,
      (ex_d D y).choose_spec]
  map_smul' q x := sep fun c => by
    rw [(ex_d D (q • x)).choose_spec, RingHom.id_apply, map_smul, map_smul, map_smul,
      (ex_d D x).choose_spec]

theorem ev_dQ (c : Limits.Cocone D) (x : Q D) : evQ D c (dQ D x) = c.pt.d (evQ D c x) :=
  (ex_d D x).choose_spec c

/-- The cocone given by the bases. -/
def unitCocone : Limits.Cocone D where
  pt := unit
  ι :=
    { app := fun j => toUnit (D.obj j)
      naturality := fun i j f => (toUnit_natural (D.map f)).trans (Category.comp_id _).symm }

/-- All cocones give the same base. -/
theorem base_ev (c : Limits.Cocone D) (x : Q D) :
    base c.pt (evQ D c x) = base unit (evQ D (unitCocone D) x) := by
  obtain ⟨x, rfl⟩ := mk_surj D x
  have h : ((base c.pt).comp (evQ D c)).comp (mk D) =
      ((base unit).comp (evQ D (unitCocone D))).comp (mk D) := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    change base c.pt (evQ D c (mk D (FreeAlgebra.ι ℚ ⟨p.1, p.2⟩))) =
      base unit (evQ D (unitCocone D) (mk D (FreeAlgebra.ι ℚ ⟨p.1, p.2⟩)))
    rw [evQ_mk, ev_ι, evQ_mk, ev_ι, base_natural]
    exact (base_natural ((unitCocone D).ι.app p.1) p.2).symm
  exact DFunLike.congr_fun h x

/-- Elements of degree `0` of the colimit are scalars. -/
theorem conn (x : Q D) (hx : ∀ c, evQ D c x ∈ c.pt.grading 0) :
    ∃ q : ℚ, algebraMap ℚ (Q D) q = x := by
  refine ⟨base unit (evQ D (unitCocone D) x), sep fun c => ?_⟩
  obtain ⟨q, hq⟩ := c.pt.connected _ (hx c)
  rw [AlgHom.commutes, ← base_ev D c x, ← hq, AlgHom.commutes]
  rfl

/-- The colimit dg-algebra. -/
def pt : CDGA where
  carrier := Q D
  grading := G D
  d := dQ D
  d_mem n a ha := ⟨fun c => by rw [ev_dQ]; exact c.pt.d_mem _ _ (ha.1 c),
    dQ D (dQ D a), fun c => ev_dQ D c _⟩
  d_d a := sep fun c => by rw [ev_dQ, ev_dQ, c.pt.d_d, map_zero]
  leibniz n a b ha := sep fun c => by
    rw [ev_dQ, map_mul, c.pt.leibniz n _ _ (ha.1 c), map_add, map_smul, map_mul, map_mul, ev_dQ,
      ev_dQ]
  comm m n a b ha hb := sep fun c => by
    rw [map_mul, c.pt.comm m n _ _ (ha.1 c) (hb.1 c), map_smul, map_mul]
  connected x hx := conn D x hx.1
  nontrivial := (evQ D (unitCocone D)).toRingHom.domain_nontrivial

theorem ext_hom {A B : CDGA} {f g : A ⟶ B} (h : ∀ a, CDGA.Hom.alg f a = CDGA.Hom.alg g a) :
    f = g := CDGA.Hom.ext (AlgHom.ext h)

theorem evQ_gen (c : Limits.Cocone D) (j : J) (a : (D.obj j).carrier) :
    evQ D c (mk D (FreeAlgebra.ι ℚ ⟨j, a⟩)) = CDGA.Hom.alg (c.ι.app j) a := by
  rw [evQ_mk, ev_ι]

/-- The structure maps on carriers. -/
def incAlg (j : J) : (D.obj j).carrier →ₐ[ℚ] Q D :=
  AlgHom.ofLinearMap
    { toFun := fun a => mk D (FreeAlgebra.ι ℚ ⟨j, a⟩)
      map_add' := fun x y => sep fun c => by
        rw [map_add, evQ_gen, evQ_gen, evQ_gen, map_add]
      map_smul' := fun q x => sep fun c => by
        rw [RingHom.id_apply, map_smul, evQ_gen, evQ_gen, map_smul] }
    (sep fun c => (evQ_gen D c j 1).trans ((map_one _).trans (map_one _).symm))
    (fun x y => sep fun c => (evQ_gen D c j (x * y)).trans ((map_mul _ _ _).trans
      ((congrArg₂ (· * ·) (evQ_gen D c j x) (evQ_gen D c j y)).symm.trans (map_mul _ _ _).symm)))

theorem evQ_incAlg (c : Limits.Cocone D) (j : J) (a : (D.obj j).carrier) :
    evQ D c (incAlg D j a) = CDGA.Hom.alg (c.ι.app j) a := evQ_gen D c j a

theorem incAlg_mem (j : J) (n : ℕ) (a : (D.obj j).carrier) (ha : a ∈ (D.obj j).grading n) :
    incAlg D j a ∈ G D n :=
  ⟨fun c => (evQ_incAlg D c j a).symm ▸ CDGA.Hom.map_mem (c.ι.app j) _ _ ha,
    incAlg D j ((D.obj j).d a), fun c => (evQ_incAlg D c j _).trans
      ((CDGA.Hom.map_d (c.ι.app j) a).trans (congrArg _ (evQ_incAlg D c j a).symm))⟩

theorem incAlg_d (j : J) (a : (D.obj j).carrier) :
    incAlg D j ((D.obj j).d a) = dQ D (incAlg D j a) := sep fun c =>
  (evQ_incAlg D c j _).trans ((CDGA.Hom.map_d (c.ι.app j) a).trans
    ((congrArg _ (evQ_incAlg D c j a).symm).trans (ev_dQ D c _).symm))

/-- The structure maps. -/
def inc (j : J) : D.obj j ⟶ pt D := CDGA.Hom.mk (incAlg D j) (incAlg_mem D j) (incAlg_d D j)

theorem alg_comp {A B C : CDGA} (f : A ⟶ B) (g : B ⟶ C) (a : A.carrier) :
    CDGA.Hom.alg (f ≫ g) a = CDGA.Hom.alg g (CDGA.Hom.alg f a) := rfl

def cocone : Limits.Cocone D where
  pt := pt D
  ι :=
    { app := inc D
      naturality := fun i j f => ext_hom fun a => sep fun c => by
        refine (evQ_incAlg D c j (CDGA.Hom.alg (D.map f) a)).trans
          (Eq.trans ?_ (evQ_incAlg D c i a).symm)
        rw [← alg_comp, c.w] }

def desc (c : Limits.Cocone D) : pt D ⟶ c.pt :=
  CDGA.Hom.mk (evQ D c) (fun _ _ ha => ha.1 c) (fun a => ev_dQ D c a)

def isColimit : Limits.IsColimit (cocone D) where
  desc c := desc D c
  fac c j := ext_hom fun a => evQ_incAlg D c j a
  uniq c m hm := by
    refine ext_hom fun x => ?_
    have h : (CDGA.Hom.alg m).comp (mk D) = (evQ D c).comp (mk D) := by
      refine FreeAlgebra.hom_ext (funext fun p => ?_)
      refine Eq.trans ?_ (evQ_gen D c p.1 p.2).symm
      rw [← hm p.1]
      rfl
    obtain ⟨y, rfl⟩ := mk_surj D x
    exact DFunLike.congr_fun h y

end Colim

/-- The category of based dg-algebras is cocomplete. -/
instance : Limits.HasColimitsOfSize.{0, 0} CDGA where
  has_colimits_of_shape _ _ := ⟨fun D => ⟨⟨⟨Colim.cocone D, Colim.isColimit D⟩⟩⟩⟩

/-- `p_!` as an actual left Kan extension functor; it exists for every group and every space. -/
def pShriek (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : ((FundCat G X)ᵒᵖ ⥤ CDGA) ⥤ (Orb G ⥤ CDGA) :=
  (proj G X).lan

/-- `p_! ⊣ p^*`. -/
def pShriekAdj (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : pShriek G X ⊣ restrict G X :=
  (proj G X).lanAdjunction CDGA

/-! ### The contradiction -/

theorem sgn_s : sgn s = -1 := mk_inj rfl ((mk_sgn s).trans pt_s)

/-- The generators of `FM` and `FN` on the free orbit. -/
def yM : (FM.obj o).carrier :=
  (⟨⟨0, 1, 0, 0⟩, fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩ : (dM (o.subgroup = ⊥)).sub)

def zM : (FM.obj o).carrier :=
  (⟨⟨0, 0, 1, 0⟩, fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩ : (dM (o.subgroup = ⊥)).sub)

/-- `d z = y²`. -/
theorem d_zM : (FM.obj o).d zM = yM * yM := by
  refine Subtype.ext (E.ext ?_ ?_ ?_ ?_)
  · change (0 : ℚ) = 0 * 0
    norm_num
  · change (0 : ℚ) = 0 * 1 + 1 * 0
    norm_num
  · change (0 : ℚ) = 0 * 0 + 0 * 0
    norm_num
  · change (1 : ℚ) * 1 = 0 * 0 + 0 * 0 + 1 * (1 * 1)
    norm_num

/-- The nontrivial automorphism of the free orbit changes the sign of `y`. -/
theorem s_yM : CDGA.Hom.alg (FM.map s) yM = -yM := by
  refine Subtype.ext (E.ext ?_ ?_ ?_ ?_)
  · change (0 : ℚ) = -0
    norm_num
  · change sg (sgn s) * ind (o.subgroup = ⊥) * 1 = -1
    rw [sgn_s, ind_pos (show o.subgroup = ⊥ from rfl)]
    norm_num [sg]
  · change ind (o.subgroup = ⊥) * 0 = -0
    norm_num
  · change ind (o.subgroup = ⊥) * 0 = -0
    norm_num

/-- `z` goes to zero in `FN`. -/
theorem t_zM : CDGA.Hom.alg (Ft.app o) zM = 0 := by
  refine Subtype.ext (E.ext rfl ?_ ?_ ?_)
  · change (1 : ℚ) * 0 = 0
    norm_num
  · change (0 : ℚ) * 1 = 0
    norm_num
  · change (0 : ℚ) * 0 = 0
    norm_num

/-- The invariant map to `ℚ⟨1, z⟩` as a map of functors on the fundamental category. -/
def augMap : (restrict ℤˣ ℂˣ).obj FM ⟶
    (restrict ℤˣ ℂˣ).obj ((Functor.const (Orb ℤˣ)).obj dC.obj) where
  app x := (aH (((proj ℤˣ ℂˣ).obj x).subgroup = ⊥)).hom
  naturality x y m := obj_ext fun u => by
    have hy : ((proj ℤˣ ℂˣ).obj y).subgroup = ⊥ := fixed_bot y.unop.fiber.as
    refine E.ext rfl ?_ ?_ ?_
    · change (0 : ℚ) * (_ * u.1.y) = 0 * u.1.y
      rw [zero_mul, zero_mul]
    · change (1 : ℚ) * (ind (((proj ℤˣ ℂˣ).obj y).subgroup = ⊥) * u.1.z) = 1 * u.1.z
      rw [ind_pos hy, one_mul]
    · change (0 : ℚ) * (_ * u.1.w) = 0 * u.1.w
      rw [zero_mul, zero_mul]

/-- A quasi-isomorphism detects exactness. -/
theorem exact_of_qis {A B : CDGA} (f : A ⟶ B) (hf : CDGA.IsQuasiIso f) {x : A.carrier}
    (hx : A.d x = 0) (h0 : CDGA.Hom.alg f x = 0) : ∃ u, A.d u = x := by
  have h1 : CDGA.cohomologyMap f (Submodule.Quotient.mk ⟨x, hx⟩) = CDGA.cohomologyMap f 0 := by
    rw [map_zero]
    change (Submodule.Quotient.mk (CDGA.cocyclesMap f ⟨x, hx⟩) : CDGA.Cohomology B) = 0
    rw [show CDGA.cocyclesMap f ⟨x, hx⟩ = 0 from Subtype.ext h0]
    rfl
  have h2 := hf.1 h1
  rw [Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨u, hu⟩ := h2
  exact ⟨u, hu⟩

/-- `p_!` does not send the pulled back trivial fibration `p^* Ft` to a weak equivalence.  This holds
for every left adjoint of `p^*`. -/
theorem not_weq (L : ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA) ⥤ (Orb ℤˣ ⥤ CDGA)) (adj : L ⊣ restrict ℤˣ ℂˣ) :
    ¬ scullWeq ℤˣ (L.map ((restrict ℤˣ ℂˣ).map Ft)) := by
  intro h2
  obtain ⟨m, hm⟩ := exists_loop
  let LM := L.obj ((restrict ℤˣ ℂˣ).obj FM)
  let LN := L.obj ((restrict ℤˣ ℂˣ).obj FN)
  let η : FM.obj o ⟶ LM.obj o := (adj.unit.app ((restrict ℤˣ ℂˣ).obj FM)).app (Opposite.op e)
  let η' : FN.obj o ⟶ LN.obj o := (adj.unit.app ((restrict ℤˣ ℂˣ).obj FN)).app (Opposite.op e)
  let φ : FM.obj o ⟶ LM.obj top := η ≫ LM.map c
  let lt : LM ⟶ LN := L.map ((restrict ℤˣ ℂˣ).map Ft)
  -- `φ` is invariant, so it kills `y`
  have hφ : FM.map s ≫ φ = φ := by
    have hn := (adj.unit.app ((restrict ℤˣ ℂˣ).obj FM)).naturality m.op
    have hn' : FM.map m.base.unop ≫ η = η ≫ LM.map m.base.unop := hn
    rw [hm] at hn'
    have hn'' : FM.map s ≫ η = η ≫ LM.map s := hn'
    change FM.map s ≫ η ≫ LM.map c = η ≫ LM.map c
    rw [← Category.assoc, hn'', Category.assoc, ← LM.map_comp, s_c]
  have hy : CDGA.Hom.alg φ yM = 0 := by
    have h4 : CDGA.Hom.alg φ (CDGA.Hom.alg (FM.map s) yM) = CDGA.Hom.alg φ yM :=
      congrArg (fun k : FM.obj o ⟶ LM.obj top => CDGA.Hom.alg k yM) hφ
    rw [s_yM, map_neg] at h4
    have h6 : (2 : ℚ) • CDGA.Hom.alg φ yM = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h4]
      exact neg_add_cancel _
    have h7 := congrArg (fun z => (2 : ℚ)⁻¹ • z) h6
    simpa [smul_smul] using h7
  -- hence the image of `z` is closed
  have hz : (LM.obj top).d (CDGA.Hom.alg φ zM) = 0 := by
    have h := CDGA.Hom.map_d φ zM
    refine h.symm.trans ?_
    change CDGA.Hom.alg φ ((FM.obj o).d zM) = 0
    rw [d_zM, map_mul, hy, zero_mul]
  -- it goes to zero in `p_! p^* FN`
  have ht : CDGA.Hom.alg (lt.app top) (CDGA.Hom.alg φ zM) = 0 := by
    have h1 : Ft.app o ≫ η' = η ≫ lt.app o :=
      NatTrans.congr_app (adj.unit.naturality ((restrict ℤˣ ℂˣ).map Ft)) (Opposite.op e)
    have h3 : φ ≫ lt.app top = Ft.app o ≫ η' ≫ LN.map c := by
      change (η ≫ LM.map c) ≫ lt.app top = _
      rw [Category.assoc, lt.naturality, ← Category.assoc, ← h1, Category.assoc]
    have h4 : CDGA.Hom.alg (lt.app top) (CDGA.Hom.alg φ zM) =
        CDGA.Hom.alg (η' ≫ LN.map c) (CDGA.Hom.alg (Ft.app o) zM) :=
      congrArg (fun k : FM.obj o ⟶ LN.obj top => CDGA.Hom.alg k zM) h3
    rw [h4, t_zM, map_zero]
  -- so it would have to be exact, but it is not
  obtain ⟨u, hu⟩ := exact_of_qis (lt.app top) (h2 top) hz ht
  let Ψ : LM ⟶ (Functor.const (Orb ℤˣ)).obj dC.obj := (adj.homEquiv _ _).symm augMap
  have h5 : η ≫ Ψ.app o = (aH (o.subgroup = ⊥)).hom := by
    have h : (adj.homEquiv _ _) Ψ = augMap := Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit] at h
    exact NatTrans.congr_app h (Opposite.op e)
  have h6 : φ ≫ Ψ.app top = (aH (o.subgroup = ⊥)).hom := by
    rw [← h5]
    change (η ≫ LM.map c) ≫ Ψ.app top = _
    rw [Category.assoc, Ψ.naturality]
    rfl
  have h7 : CDGA.Hom.alg (Ψ.app top) (CDGA.Hom.alg φ zM) =
      CDGA.Hom.alg (aH (o.subgroup = ⊥)).hom zM :=
    congrArg (fun k : FM.obj o ⟶ dC.obj => CDGA.Hom.alg k zM) h6
  have h8 : CDGA.Hom.alg (Ψ.app top) (CDGA.Hom.alg φ zM) =
      dC.obj.d (CDGA.Hom.alg (Ψ.app top) u) := by
    rw [← hu]
    exact CDGA.Hom.map_d (Ψ.app top) u
  have h9 : (1 : ℚ) * 1 = 0 :=
    congrArg (fun v : dC.sub => v.1.z) (h7.symm.trans h8)
  norm_num at h9

/-- The acyclicity condition for the left transfer fails: `p^* Ft` has the right lifting property
against every map that `p_!` sends to a cofibration, but `p_!` does not send it to a weak
equivalence.  No property of model categories enters here. -/
theorem acyclicity_fails (L : ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA) ⥤ (Orb ℤˣ ⥤ CDGA))
    (adj : L ⊣ restrict ℤˣ ℂˣ) :
    ((scullCof ℤˣ).inverseImage L).rlp ((restrict ℤˣ ℂˣ).map Ft) ∧
      ¬ (scullWeq ℤˣ).inverseImage L ((restrict ℤˣ ℂˣ).map Ft) :=
  ⟨fun _ _ i hi => (adj.hasLiftingProperty_iff i Ft).mp (hi Ft Ft_mem), not_weq L adj⟩

theorem not_transfers : ¬ LeftTransfers ℤˣ ℂˣ := by
  rintro ⟨L, adj, T, hcof, hW⟩
  have h1 : (HomotopicalAlgebra.trivialFibrations ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA))
      ((restrict ℤˣ ℂˣ).map Ft) := by
    rw [← MorphismProperty.rlp_eq_of_wfs
      (HomotopicalAlgebra.cofibrations ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA))
      (HomotopicalAlgebra.trivialFibrations ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA)), hcof]
    exact (acyclicity_fails L adj).1
  have h2 := h1.2
  rw [hW] at h2
  exact not_weq L adj h2

/-- The failure is not caused by a missing `p_!`: the left Kan extension functor exists, and there
is no model structure whose cofibrations and weak equivalences are created by it. -/
theorem not_transfers_lan : ¬ ∃ T : HomotopicalAlgebra.ModelCategory ((FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA),
    @HomotopicalAlgebra.cofibrations _ _ T.categoryWithCofibrations =
      (scullCof ℤˣ).inverseImage (pShriek ℤˣ ℂˣ) ∧
    @HomotopicalAlgebra.weakEquivalences _ _ T.categoryWithWeakEquivalences =
      (scullWeq ℤˣ).inverseImage (pShriek ℤˣ ℂˣ) :=
  fun ⟨T, hcof, hW⟩ => not_transfers ⟨_, pShriekAdj ℤˣ ℂˣ, T, hcof, hW⟩

/-- The weak equivalences created by `p_!` are not the objectwise quasi-isomorphisms, which are the
literal analogue of Scull's weak equivalences for functors on `Π_G(X)ᵒᵖ`. -/
theorem created_ne_objectwise :
    ∃ (A B : (FundCat ℤˣ ℂˣ)ᵒᵖ ⥤ CDGA) (f : A ⟶ B), (∀ x, CDGA.IsQuasiIso (f.app x)) ∧
      ¬ scullWeq ℤˣ ((pShriek ℤˣ ℂˣ).map f) :=
  ⟨_, _, (restrict ℤˣ ℂˣ).map Ft, fun x => Ft_mem.1 ((proj ℤˣ ℂˣ).obj x),
    not_weq _ (pShriekAdj ℤˣ ℂˣ)⟩

/-- Extra generality, not part of `main`: the claim for all discrete groups fails as well. -/
private theorem not_transfers_discrete : ¬ ∀ (G : Type) [Group G] (X : Type) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X], LeftTransfers G X :=
  fun h => not_transfers (h ℤˣ ℂˣ)

/-! ### Injective systems of rational vector spaces -/

namespace Sys

/-- Maschke averaging: equivariant extension along an equivariant injection. -/
theorem avg {Γ A B W : Type} [Group Γ] [Finite Γ] [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (ρA : Representation ℚ Γ A) (ρB : Representation ℚ Γ B) (ρW : Representation ℚ Γ W)
    (f : A →ₗ[ℚ] B) (hf : Function.Injective f) (hfe : ∀ γ a, f (ρA γ a) = ρB γ (f a))
    (g : A →ₗ[ℚ] W) (hge : ∀ γ a, g (ρA γ a) = ρW γ (g a)) :
    ∃ h : B →ₗ[ℚ] W, (∀ a, h (f a) = g a) ∧ ∀ γ b, h (ρB γ b) = ρW γ (h b) := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  have hl' : ∀ a, l (f a) = a := fun a => LinearMap.congr_fun hl a
  have inv : ∀ (γ : Γ) (w : W), ρW γ⁻¹ (ρW γ w) = w := fun γ w => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine ⟨(Fintype.card Γ : ℚ)⁻¹ • ∑ γ : Γ, ρW γ⁻¹ ∘ₗ g ∘ₗ l ∘ₗ ρB γ, ?_, ?_⟩
  · intro a
    have h1 : ∀ γ : Γ, (ρW γ⁻¹ ∘ₗ g ∘ₗ l ∘ₗ ρB γ) (f a) = g a := fun γ => by
      simp only [LinearMap.comp_apply]
      rw [← hfe, hl', hge, inv]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun γ _ => h1 γ,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · intro δ b
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, LinearMap.comp_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
    rw [Equiv.coe_mulRight, mul_inv_rev, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply]
    have : ∀ w : W, ρW δ (ρW δ⁻¹ w) = w := fun w => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [this]

variable {C : Type} [SmallCategory C]

/-- The linear map attached to a morphism. -/
def act (V : C ⥤ ModuleCat.{0} ℚ) {x y : C} (σ : x ⟶ y) : V.obj x →ₗ[ℚ] V.obj y := (V.map σ).hom

theorem act_id (V : C ⥤ ModuleCat.{0} ℚ) (x : C) (v : V.obj x) : act V (𝟙 x) v = v := by
  rw [act, V.map_id]; rfl

theorem act_comp (V : C ⥤ ModuleCat.{0} ℚ) {x y z : C} (σ : x ⟶ y) (τ : y ⟶ z) (v : V.obj x) :
    act V (σ ≫ τ) v = act V τ (act V σ v) := by
  rw [act, V.map_comp]; rfl

theorem act_nat {V W : C ⥤ ModuleCat.{0} ℚ} (f : V ⟶ W) {x y : C} (σ : x ⟶ y) (v : V.obj x) :
    (f.app y).hom (act V σ v) = act W σ ((f.app x).hom v) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality σ)) v

/-- The automorphism group acts on the value. -/
def rep (V : C ⥤ ModuleCat.{0} ℚ) (x : C) : Representation ℚ (Aut x) (V.obj x) where
  toFun a := act V a.hom
  map_one' := LinearMap.ext fun v => act_id V x v
  map_mul' a b := LinearMap.ext fun v => act_comp V b.hom a.hom v

/-- The socle `V_x`: the elements killed by every non-invertible morphism out of `x`. -/
def soc (V : C ⥤ ModuleCat.{0} ℚ) (x : C) : Submodule ℚ (V.obj x) where
  carrier := {v | ∀ (y : C) (σ : x ⟶ y), ¬ IsIso σ → act V σ v = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun ha hb y σ h => by rw [map_add, ha y σ h, hb y σ h, add_zero]
  smul_mem' := fun q v hv y σ h => by rw [map_smul, hv y σ h, smul_zero]

theorem soc_act (V : C ⥤ ModuleCat.{0} ℚ) {x y : C} (σ : x ⟶ y) [IsIso σ] {v : V.obj x}
    (hv : v ∈ soc V x) : act V σ v ∈ soc V y := by
  intro z τ hτ
  rw [← act_comp]
  exact hv z _ fun h => hτ (IsIso.of_isIso_comp_left σ τ)

/-- The action of the automorphism group on the socle. -/
def socRep (V : C ⥤ ModuleCat.{0} ℚ) (x : C) : Representation ℚ (Aut x) (soc V x) where
  toFun a := (rep V x a).restrict fun _ hv =>
    haveI : IsIso (Iso.hom a) := Iso.isIso_hom a
    soc_act V (Iso.hom a) hv
  map_one' := LinearMap.ext fun v => Subtype.ext (act_id V x v.1)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (act_comp V b.hom a.hom v.1)

/-- Chain condition: there is no infinite chain of non-invertible morphisms. -/
def Chain (C : Type) [SmallCategory C] : Prop :=
  WellFounded fun y x : C => ∃ σ : x ⟶ y, ¬ IsIso σ

/-- Every nonzero element can be moved to a nonzero element of a socle. -/
theorem to_soc (hC : Chain C) (V : C ⥤ ModuleCat.{0} ℚ) (x : C) (v : V.obj x) (hv : v ≠ 0) :
    ∃ (y : C) (σ : x ⟶ y), act V σ v ≠ 0 ∧ act V σ v ∈ soc V y := by
  induction x using hC.induction with
  | _ x ih =>
    by_cases h : v ∈ soc V x
    · exact ⟨x, 𝟙 x, by rwa [act_id], by rwa [act_id]⟩
    · have h' : ∃ (y : C) (σ : x ⟶ y), ¬ IsIso σ ∧ act V σ v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h fun y σ hσ => hc y σ hσ
      obtain ⟨y, σ, hσ, hne⟩ := h'
      obtain ⟨z, τ, h1, h2⟩ := ih y ⟨σ, hσ⟩ _ hne
      exact ⟨z, σ ≫ τ, by rwa [act_comp], by rwa [act_comp]⟩

/-- A map of systems is injective as soon as it is injective on socles. -/
theorem inj_of_soc (hC : Chain C) {V W : C ⥤ ModuleCat.{0} ℚ} (f : V ⟶ W)
    (h : ∀ x, ∀ v ∈ soc V x, (f.app x).hom v = 0 → v = 0) (x : C) :
    Function.Injective (f.app x).hom := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨y, σ, h1, h2⟩ := to_soc hC V x v hne
  exact h1 (h y _ h2 (by rw [act_nat, hv, map_zero]))

section Cofree

variable {ι : Type} (o : ι → C) (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
  (ρ : ∀ i, Representation ℚ (Aut (o i)) (W i))

/-- The value at `y` of the product over `i` of the systems coinduced from `W i`. -/
def coVal (y : C) : Submodule ℚ (∀ i, (y ⟶ o i) → W i) where
  carrier := {φ | ∀ i σ (a : Aut (o i)), φ i (σ ≫ a.hom) = ρ i a (φ i σ)}
  zero_mem' := fun i _ a => (map_zero (ρ i a)).symm
  add_mem' := fun h h' i σ a => by
    simp only [Pi.add_apply]
    rw [h i σ a, h' i σ a, map_add]
  smul_mem' := fun q φ h i σ a => by
    simp only [Pi.smul_apply]
    rw [h i σ a, map_smul]

/-- The product over `i` of the systems coinduced from the representations `W i`. -/
def co : C ⥤ ModuleCat.{0} ℚ where
  obj y := ModuleCat.of ℚ (coVal o W ρ y)
  map {y z} τ := ModuleCat.ofHom
    { toFun := fun φ => ⟨fun i σ => φ.1 i (τ ≫ σ), fun i σ a =>
        (congrArg (φ.1 i) (Category.assoc τ σ (Iso.hom a)).symm).trans (φ.2 i _ a)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id y := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext ?_)
    funext i σ
    exact congrArg (φ.1 i) (Category.id_comp σ)
  map_comp τ τ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext ?_)
    funext i σ
    exact congrArg (φ.1 i) (Category.assoc τ τ' σ)

/-- Equivariant maps `V (o i) → W i` assemble to a map of systems. -/
def toCo (V : C ⥤ ModuleCat.{0} ℚ) (h : ∀ i, V.obj (o i) →ₗ[ℚ] W i)
    (he : ∀ i a v, h i (rep V (o i) a v) = ρ i a (h i v)) : V ⟶ co o W ρ where
  app y := ModuleCat.ofHom
    { toFun := fun v => ⟨fun i σ => h i (act V σ v), fun i σ a =>
        (congrArg (h i) (act_comp V σ (Iso.hom a) v)).trans (he i a _)⟩
      map_add' := fun v w => Subtype.ext (funext fun i => funext fun σ =>
        (congrArg (h i) (map_add (act V σ) v w)).trans (map_add (h i) _ _))
      map_smul' := fun q v => Subtype.ext (funext fun i => funext fun σ =>
        (congrArg (h i) (map_smul (act V σ) q v)).trans (map_smul (h i) _ _)) }
  naturality y z τ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_)
    funext i σ
    exact congrArg (h i) (act_comp V τ σ v).symm

/-- Products of coinduced systems are injective. -/
theorem co_injective [∀ i, Finite (Aut (o i))] : Injective (co o W ρ) := by
  refine ⟨fun {A B} g f hf => ?_⟩
  have key : ∀ i, ∃ h : B.obj (o i) →ₗ[ℚ] W i,
      (∀ a, h ((f.app (o i)).hom a) = ((g.app (o i)).hom a).1 i (𝟙 _)) ∧
      ∀ a b, h (rep B (o i) a b) = ρ i a (h b) := by
    intro i
    have hm : Mono (f.app (o i)) := inferInstance
    let g' : A.obj (o i) →ₗ[ℚ] W i :=
      { toFun := fun a => ((g.app (o i)).hom a).1 i (𝟙 _)
        map_add' := fun a b => by rw [map_add]; rfl
        map_smul' := fun q a => by rw [map_smul]; rfl }
    refine avg (rep A (o i)) (rep B (o i)) (ρ i) (f.app (o i)).hom
      ((ModuleCat.mono_iff_injective _).mp hm) (fun a v => act_nat f a.hom v) g' fun a v => ?_
    have h1 := act_nat g a.hom v
    change ((g.app (o i)).hom (act A a.hom v)).1 i (𝟙 _) = ρ i a (((g.app (o i)).hom v).1 i (𝟙 _))
    rw [h1, ← ((g.app (o i)).hom v).2 i (𝟙 _) a, Category.id_comp]
    change ((g.app (o i)).hom v).1 i (a.hom ≫ 𝟙 _) = _
    rw [Category.comp_id]
  choose h h1 h2 using key
  refine ⟨toCo o W ρ B h h2, ?_⟩
  ext y : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_)
  funext i σ
  change h i (act B σ ((f.app y).hom a)) = ((g.app y).hom a).1 i σ
  rw [← act_nat, h1, act_nat]
  exact congrArg (((g.app y).hom a).1 i) (Category.comp_id σ)

end Cofree

section Hull

variable {ι : Type} (o : ι → C) [∀ i, Finite (Aut (o i))] (V : C ⥤ ModuleCat.{0} ℚ)

theorem exists_retr (i : ι) : ∃ h : V.obj (o i) →ₗ[ℚ] soc V (o i),
    (∀ a : soc V (o i), h a.1 = a) ∧
      ∀ a b, h (rep V (o i) a b) = socRep V (o i) a (h b) :=
  avg (socRep V (o i)) (rep V (o i)) (socRep V (o i)) (soc V (o i)).subtype
    Subtype.val_injective (fun _ _ => rfl) LinearMap.id (fun _ _ => rfl)

/-- The product, over representatives of the isomorphism classes, of the systems coinduced from
the socles of `V`. -/
def hull : C ⥤ ModuleCat.{0} ℚ := co o (fun i => soc V (o i)) (fun i => socRep V (o i))

/-- The canonical map to the hull (given by equivariant projections onto the socles). -/
def toHull : V ⟶ hull o V :=
  toCo o _ _ V (fun i => (exists_retr o V i).choose) (fun i => (exists_retr o V i).choose_spec.2)

theorem toHull_soc (y : C) (v : V.obj y) (i : ι) (σ : y ⟶ o i)
    (h : act V σ v ∈ soc V (o i)) : (((toHull o V).app y).hom v).1 i σ = ⟨act V σ v, h⟩ :=
  (exists_retr o V i).choose_spec.1 ⟨_, h⟩

theorem hull_injective : Injective (hull o V) := co_injective o _ _

variable (hC : Chain C) (hs : ∀ y, ∃ i, Nonempty (y ≅ o i))
include hs

include hC in
/-- Every system embeds into its hull. -/
theorem toHull_inj (y : C) : Function.Injective ((toHull o V).app y).hom := by
  refine inj_of_soc hC (toHull o V) (fun x v hv h0 => ?_) y
  obtain ⟨i, ⟨e⟩⟩ := hs x
  have h1 := toHull_soc o V x v i e.hom (soc_act V e.hom hv)
  rw [h0] at h1
  have h2 : act V e.hom v = 0 := (congrArg Subtype.val h1).symm
  rw [← act_id V x v, ← e.hom_inv_id, act_comp, h2, map_zero]

variable (hu : ∀ i j, Nonempty (o i ≅ o j) → i = j)
include hu

/-- The socle of the hull is contained in the image of `V`. -/
theorem soc_hull (y : C) (e : (hull o V).obj y) (he : e ∈ soc (hull o V) y) :
    ∃ v, ((toHull o V).app y).hom v = e := by
  obtain ⟨i, ⟨s⟩⟩ := hs y
  let w : soc V (o i) := e.1 i s.hom
  have hz : ∀ j (σ : y ⟶ o j), ¬ IsIso σ → e.1 j σ = 0 := fun j σ hσ => by
    have h := congrArg (fun z : (hull o V).obj (o j) => z.1 j (𝟙 _)) (he _ σ hσ)
    exact (congrArg (e.1 j) (Category.comp_id σ)).symm.trans h
  refine ⟨act V s.inv w.1, Subtype.ext ?_⟩
  funext j σ
  by_cases hσ : IsIso σ
  · obtain rfl : i = j := hu i j ⟨s.symm ≪≫ asIso σ⟩
    let a : Aut (o i) := s.symm ≪≫ asIso σ
    have ha : act V σ (act V s.inv w.1) = act V a.hom w.1 := (act_comp V s.inv σ w.1).symm
    have hm : act V σ (act V s.inv w.1) ∈ soc V (o i) := by
      rw [ha]; exact soc_act V a.hom w.2
    rw [toHull_soc o V y _ i σ hm]
    have h2 : s.hom ≫ a.hom = σ := by simp [a]
    refine Eq.trans ?_ (congrArg (e.1 i) h2)
    rw [e.2 i s.hom a]
    exact Subtype.ext ha
  · have h0 : act V σ (act V s.inv w.1) = 0 := by
      rw [← act_comp]
      exact w.2 _ _ fun h => hσ (IsIso.of_isIso_comp_left s.inv σ)
    have hm : act V σ (act V s.inv w.1) ∈ soc V (o j) := by rw [h0]; exact Submodule.zero_mem _
    rw [toHull_soc o V y _ j σ hm, hz j σ hσ]
    exact Subtype.ext h0

include hC in
/-- A system is injective if and only if it is the product of the systems coinduced from its
socles. -/
theorem injective_iff : Injective V ↔ IsIso (toHull o V) := by
  constructor
  · intro hV
    have hmono : Mono (toHull o V) := by
      have : ∀ y, Mono ((toHull o V).app y) := fun y =>
        (ModuleCat.mono_iff_injective _).mpr (toHull_inj o V hC hs y)
      exact NatTrans.mono_of_mono_app _
    let q : hull o V ⟶ V := Injective.factorThru (𝟙 V) (toHull o V)
    have hq : toHull o V ≫ q = 𝟙 V := Injective.comp_factorThru _ _
    have hq' : ∀ y v, (q.app y).hom (((toHull o V).app y).hom v) = v := fun y v =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hq y)) v
    have hqm : Mono q := by
      have : ∀ y, Mono (q.app y) := fun y => (ModuleCat.mono_iff_injective _).mpr
        (inj_of_soc hC q (fun x e he h0 => by
          obtain ⟨v, rfl⟩ := soc_hull o V hs hu x e he
          rw [hq'] at h0
          rw [h0, map_zero]) y)
      exact NatTrans.mono_of_mono_app _
    refine ⟨q, hq, ?_⟩
    rw [← cancel_mono q, Category.assoc, hq, Category.comp_id, Category.id_comp]
  · intro h
    have := hull_injective o V
    exact Injective.of_iso (asIso (toHull o V)).symm this

end Hull

/-! #### The orbit category of a finite group -/

section Orbit

variable {G : Type} [Group G]

theorem orb_surj {H K : Orb G} (σ : H ⟶ K) : Function.Surjective (Orb.toMap σ) := by
  intro q
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Orb.toMap σ ((1 : G) : G ⧸ H.subgroup))
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨(b * a⁻¹) • ((1 : G) : G ⧸ H.subgroup), ?_⟩
  rw [map_smul, ← ha]
  change ((b * a⁻¹ * a : G) : G ⧸ K.subgroup) = _
  rw [inv_mul_cancel_right]

theorem orb_iso {H K : Orb G} (σ : H ⟶ K) (h : Function.Injective (Orb.toMap σ)) : IsIso σ := by
  let e := Equiv.ofBijective (Orb.toMap σ) ⟨h, orb_surj σ⟩
  let τ : K ⟶ H := ({ toFun := e.symm
                      map_smul' := fun g q => by
                        apply e.injective
                        rw [e.apply_symm_apply]
                        change _ = Orb.toMap σ (g • e.symm q)
                        rw [map_smul]
                        exact congrArg (g • ·) (e.apply_symm_apply q).symm } :
    (G ⧸ K.subgroup) →[G] (G ⧸ H.subgroup))
  exact ⟨τ, MulActionHom.ext fun q => e.symm_apply_apply q,
    MulActionHom.ext fun q => e.apply_symm_apply q⟩

variable (G) [Finite G]

theorem orb_chain : Chain (Orb G) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun H : Orb G => Nat.card (G ⧸ H.subgroup)) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro K H ⟨σ, hσ⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ (orb_surj σ)) fun h => hσ ?_
  exact orb_iso σ ((Nat.bijective_iff_surjective_and_card _).mpr ⟨orb_surj σ, h.symm⟩).1

instance (H : Orb G) : Finite (Aut H) := by
  have : Finite (H ⟶ H) := Finite.of_injective
    (fun σ : H ⟶ H => (Orb.toMap σ : G ⧸ H.subgroup → G ⧸ H.subgroup))
    (fun _ _ h => MulActionHom.ext (congrFun h))
  exact Finite.of_injective (fun a : Aut H => a.hom) (fun _ _ h => Iso.ext h)

/-- Representatives of the isomorphism classes of orbits. -/
def orbRep (i : Quotient (isIsomorphicSetoid (Orb G))) : Orb G := i.out

/-- For a finite group `G`, a system of rational vector spaces on the orbit category is injective
if and only if the canonical map to the product, over the isomorphism classes of orbits `G/H`, of
the systems coinduced from the `Aut (G/H)`-representations `V_H` is an isomorphism.  Here `V_H` is
the set of elements of `V (G/H)` killed by all non-invertible maps out of `G/H`. -/
theorem orb_injective_iff (V : Orb G ⥤ ModuleCat.{0} ℚ) :
    Injective V ↔ IsIso (toHull (orbRep G) V) :=
  injective_iff _ V (orb_chain G) (fun y => ⟨Quotient.mk _ y, by
    exact (Quotient.mk_out (s := isIsomorphicSetoid (Orb G)) y).map Iso.symm⟩)
    fun i j h => by
      rw [← Quotient.out_eq i, ← Quotient.out_eq j]
      exact Quotient.sound h

/-- For a finite group every system embeds into an injective one, namely its hull. -/
theorem orb_embeds (V : Orb G ⥤ ModuleCat.{0} ℚ) :
    Injective (hull (orbRep G) V) ∧
      ∀ H, Function.Injective ((toHull (orbRep G) V).app H).hom :=
  ⟨hull_injective _ V, toHull_inj _ V (orb_chain G) fun y => ⟨Quotient.mk _ y, by
    exact (Quotient.mk_out (s := isIsomorphicSetoid (Orb G)) y).map Iso.symm⟩⟩

/-- There are finitely many isomorphism classes of orbits, so the product in `hull` is a finite
direct sum. -/
instance : Finite (Quotient (isIsomorphicSetoid (Orb G))) := by
  have : Finite (Orb G) := Finite.of_injective Orb.subgroup fun H K h => by
    cases H; cases K; exact congrArg Orb.mk h
  infer_instance

/-- Proposition 2.5 for a finite group: a system is injective if and only if it is isomorphic to a
sum, over representatives of the orbits `G/H`, of systems coinduced from representations `W` of the
automorphism groups `Aut (G/H)`. -/
theorem orb_injective_iff_exists (V : Orb G ⥤ ModuleCat.{0} ℚ) :
    Injective V ↔ ∃ (W : Quotient (isIsomorphicSetoid (Orb G)) → Type)
      (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℚ (W i))
      (ρ : ∀ i, Representation ℚ (Aut (orbRep G i)) (W i)), Nonempty (V ≅ co (orbRep G) W ρ) := by
  constructor
  · intro h
    have hi : IsIso (toHull (orbRep G) V) := (orb_injective_iff G V).mp h
    exact ⟨_, _, _, _, ⟨@asIso _ _ _ _ (toHull (orbRep G) V) hi⟩⟩
  · rintro ⟨W, _, _, ρ, ⟨i⟩⟩
    have := co_injective (orbRep G) W ρ
    exact Injective.of_iso i.symm this

end Orbit

end Sys

end OMA.Aux

/-- Scull's model structure on systems of based dg-algebras does not left-transfer along `p_!` for
general finite `G` and general `X`: it fails for the group `{1, -1}` acting on the nonzero complex
numbers by sign. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412833.main) := by
  intro h
  exact OMA.Aux.not_transfers (h ℤˣ ℂˣ)
