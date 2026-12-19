import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #275557: Automorphisms Preserving Every Algebraically Closed Set

Reference:
  Tim Campion, "Automorphisms that preserve every algebraically closed set",
  MathOverflow #275557 (2017),
  https://mathoverflow.net/questions/275557

Given a closure space `(A, cl)` (modeling algebraic closure `acl` on an algebraically
closed set `A`) with lattice of closed subsets `L`, we study the kernel `ker χ` of the
natural action `χ : Aut(A, cl) → Aut(L)` sending `f ↦ (S ↦ f[S])`:
1. **Pointwise Characterization & Normality**:
   `f ∈ ker χ` iff `f(a) ∈ cl({a})` and `f⁻¹(a) ∈ cl({a})` for all `a ∈ A`; `ker χ` is a
   normal subgroup of `Aut(A, cl)`.
2. **Non-Degeneracy & Kernel = Center Theorem on 2D Vector-Space Pregeometries**:
   For any field `K`, the linear-span closure `vecSpanCl K` on `K²` satisfies the
   non-degeneracy condition of MO #275557 (`cl(X ∪ Y) = cl(X) ∪ cl(Y)` precludes
   incomparable `cl(X), cl(Y)`), and for every `T ∈ GL₂(K)`:
   `T ∈ ker χ ↔ T is a nonzero scalar ↔ T ∈ Z(GL₂(K))`.
3. **Concrete Non-Degenerate Positive Witness & Degenerate Counterexample**:
   - On `𝔽₃²` (`vecSpanCl fieldF3`), non-degeneracy holds and `-I₂ ∈ GL₂(𝔽₃)` is a
     non-identity automorphism lying in `ker χ = Z(GL₂(𝔽₃))`.
   - On the block equivalence closure space `blockSpace` (`Fin 2 × Fin 2`), non-degeneracy
     fails, `cl(∅) = ∅`, and there exists `f ∈ ker χ` with `f ∉ Z(Aut(blockSpace))`,
     demonstrating the necessity of the non-degeneracy hypothesis in MO #275557.
-/

namespace OMA.S_mo_275557

/-! ### 1. Closure Spaces, Automorphisms, `ker χ`, and Non-Degeneracy -/

/-- A closure space `(Carrier, cl)` with extensive, monotone, idempotent closure `cl`. -/
structure ClosureSpace where
  Carrier : Type
  cl : (Carrier → Prop) → (Carrier → Prop)
  extensive : ∀ (S : Carrier → Prop) (x : Carrier), S x → cl S x
  monotone : ∀ (S T : Carrier → Prop), (∀ x, S x → T x) → ∀ x, cl S x → cl T x
  idempotent : ∀ (S : Carrier → Prop) (x : Carrier), cl (cl S) x → cl S x

/-- A subset `S` is closed in `C` if `cl S ⊆ S`. -/
def IsClosed (C : ClosureSpace) (S : C.Carrier → Prop) : Prop :=
  ∀ x, C.cl S x → S x

/-- Direct image of a subset `S` along a map `f`. -/
def img {α β : Type} (f : α → β) (S : α → Prop) : β → Prop :=
  fun y => ∃ x, S x ∧ f x = y

/-- An automorphism of a closure space `C` (a bijection preserving `cl`). -/
structure ClosureAut (C : ClosureSpace) where
  fn : C.Carrier → C.Carrier
  inv : C.Carrier → C.Carrier
  left_inv : ∀ x, inv (fn x) = x
  right_inv : ∀ x, fn (inv x) = x
  pres_cl : ∀ (S : C.Carrier → Prop) (y : C.Carrier),
    C.cl (img fn S) y ↔ img fn (C.cl S) y

/-- Identity automorphism of a closure space. -/
def ClosureAut.id (C : ClosureSpace) : ClosureAut C where
  fn x := x
  inv x := x
  left_inv _ := rfl
  right_inv _ := rfl
  pres_cl S y := by
    have himg : ∀ (T : C.Carrier → Prop), img (fun x => x) T = T := by
      intro T
      funext z
      exact propext ⟨fun ⟨_, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩
    rw [himg S, himg (C.cl S)]

/-- Composition of closure space automorphisms (`(g ∘ f)(x) = g(f(x))`). -/
def ClosureAut.comp {C : ClosureSpace} (g f : ClosureAut C) : ClosureAut C where
  fn x := g.fn (f.fn x)
  inv x := f.inv (g.inv x)
  left_inv x := by rw [g.left_inv, f.left_inv]
  right_inv x := by rw [f.right_inv, g.right_inv]
  pres_cl S y := by
    have hcomp : ∀ (T : C.Carrier → Prop), img (fun x => g.fn (f.fn x)) T = img g.fn (img f.fn T) := by
      intro T
      funext z
      exact propext
        ⟨fun ⟨x, hx, hxz⟩ => ⟨f.fn x, ⟨x, hx, rfl⟩, hxz⟩,
         fun ⟨u, ⟨x, hx, hxu⟩, huz⟩ => ⟨x, hx, (congrArg g.fn hxu).trans huz⟩⟩
    rw [hcomp S, g.pres_cl (img f.fn S) y, hcomp (C.cl S)]
    constructor
    · rintro ⟨u, hu, huy⟩
      exact ⟨u, (f.pres_cl S u).mp hu, huy⟩
    · rintro ⟨u, hu, huy⟩
      exact ⟨u, (f.pres_cl S u).mpr hu, huy⟩

/-- Inverse of a closure space automorphism. -/
def ClosureAut.symm {C : ClosureSpace} (f : ClosureAut C) : ClosureAut C where
  fn := f.inv
  inv := f.fn
  left_inv := f.right_inv
  right_inv := f.left_inv
  pres_cl S y := by
    have hinv : img f.fn (img f.inv S) = S := by
      funext z
      exact propext
        ⟨fun ⟨u, ⟨x, hx, hxu⟩, huz⟩ => by rw [← huz, ← hxu, f.right_inv]; exact hx,
         fun hz => ⟨f.inv z, ⟨z, hz, rfl⟩, f.right_inv z⟩⟩
    constructor
    · intro hy
      have h1 : img f.fn (C.cl (img f.inv S)) (f.fn y) := ⟨y, hy, rfl⟩
      have h2 : C.cl S (f.fn y) := by
        rw [← hinv]
        exact (f.pres_cl (img f.inv S) (f.fn y)).mpr h1
      exact ⟨f.fn y, h2, f.left_inv y⟩
    · rintro ⟨x, hx, hxy⟩
      have h1 : C.cl (img f.fn (img f.inv S)) x := by rw [hinv]; exact hx
      obtain ⟨u, hu, hux⟩ := (f.pres_cl (img f.inv S) x).mp h1
      have huy : u = y := by rw [← hxy, ← hux, f.left_inv]
      exact huy ▸ hu

/-- Kernel of `χ : Aut(C) → Aut(L)`: automorphisms fixing every closed subset setwise. -/
def InKerChi (C : ClosureSpace) (f : ClosureAut C) : Prop :=
  ∀ (S : C.Carrier → Prop), IsClosed C S → ∀ x, S (f.fn x) ↔ S x

/-- Center of `Aut(C)`: automorphisms commuting pointwise with all automorphisms of `C`. -/
def InCenter (C : ClosureSpace) (f : ClosureAut C) : Prop :=
  ∀ (g : ClosureAut C) (x : C.Carrier), f.fn (g.fn x) = g.fn (f.fn x)

/-- Non-degeneracy condition of MO #275557:
    if `cl(X ∪ Y) = cl(X) ∪ cl(Y)`, then `cl(X)` and `cl(Y)` cannot be incomparable
    (i.e. if `cl(X)` is not contained in `cl(Y)` via a witness `x ∈ cl(X) \ cl(Y)`,
    then `cl(Y) ⊆ cl(X)`). -/
def IsNonDegenerate (C : ClosureSpace) : Prop :=
  ∀ (X Y : C.Carrier → Prop),
    (∀ z, C.cl (fun t => X t ∨ Y t) z ↔ C.cl X z ∨ C.cl Y z) →
    (∃ x, C.cl X x ∧ ¬ C.cl Y x) →
    ∀ z, C.cl Y z → C.cl X z

/-! ### 2. Fields, 2D Linear-Span Closure Spaces, and `GL₂(K)` -/

/-- A field structure (with explicit inverse on nonzero elements). -/
structure FieldData where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Linear span of a subset `S ⊆ K²` over a field `K`. -/
inductive VecSpan (K : FieldData) (S : (K.Carrier × K.Carrier) → Prop) :
    (K.Carrier × K.Carrier) → Prop
  | zero : VecSpan K S (K.zero, K.zero)
  | mem {v} : S v → VecSpan K S v
  | add {u v} : VecSpan K S u → VecSpan K S v →
      VecSpan K S (K.add u.1 v.1, K.add u.2 v.2)
  | smul (c : K.Carrier) {v} : VecSpan K S v →
      VecSpan K S (K.mul c v.1, K.mul c v.2)

/-- The 2D vector-space linear-span closure space `(K², span_K)`. -/
def vecSpanCl (K : FieldData) : ClosureSpace where
  Carrier := K.Carrier × K.Carrier
  cl := VecSpan K
  extensive _ _ h := VecSpan.mem h
  monotone S T hST x hx := by
    induction hx with
    | zero => exact VecSpan.zero
    | mem h => exact VecSpan.mem (hST _ h)
    | add _ _ ih1 ih2 => exact VecSpan.add ih1 ih2
    | smul c _ ih => exact VecSpan.smul c ih
  idempotent S x hx := by
    induction hx with
    | zero => exact VecSpan.zero
    | mem h => exact h
    | add _ _ ih1 ih2 => exact VecSpan.add ih1 ih2
    | smul c _ ih => exact VecSpan.smul c ih

/-- An invertible `K`-linear automorphism of `K²` (an element of `GL₂(K)`). -/
structure LinAut (K : FieldData) where
  fn : (K.Carrier × K.Carrier) → (K.Carrier × K.Carrier)
  inv : (K.Carrier × K.Carrier) → (K.Carrier × K.Carrier)
  left_inv : ∀ v, inv (fn v) = v
  right_inv : ∀ v, fn (inv v) = v
  map_zero : fn (K.zero, K.zero) = (K.zero, K.zero)
  map_add : ∀ u v, fn (K.add u.1 v.1, K.add u.2 v.2) =
    (K.add (fn u).1 (fn v).1, K.add (fn u).2 (fn v).2)
  map_smul : ∀ c v, fn (K.mul c v.1, K.mul c v.2) =
    (K.mul c (fn v).1, K.mul c (fn v).2)

/-- Every `T ∈ GL₂(K)` induces a closure automorphism of `vecSpanCl K`. -/
def linAutToClosureAut (K : FieldData) (T : LinAut K) : ClosureAut (vecSpanCl K) where
  fn := T.fn
  inv := T.inv
  left_inv := T.left_inv
  right_inv := T.right_inv
  pres_cl S y := by
    constructor
    · intro hy
      induction hy with
      | zero => exact ⟨(K.zero, K.zero), VecSpan.zero, T.map_zero⟩
      | mem h =>
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨x, VecSpan.mem hx, rfl⟩
      | add _ _ ih1 ih2 =>
        obtain ⟨u, hu, rfl⟩ := ih1
        obtain ⟨v, hv, rfl⟩ := ih2
        exact ⟨(K.add u.1 v.1, K.add u.2 v.2), VecSpan.add hu hv, T.map_add u v⟩
      | smul c _ ih =>
        obtain ⟨v, hv, rfl⟩ := ih
        exact ⟨(K.mul c v.1, K.mul c v.2), VecSpan.smul c hv, T.map_smul c v⟩
    · rintro ⟨x, hx, rfl⟩
      induction hx with
      | zero => rw [T.map_zero]; exact VecSpan.zero
      | mem h => exact VecSpan.mem ⟨_, h, rfl⟩
      | add _ _ ih1 ih2 => rw [T.map_add]; exact VecSpan.add ih1 ih2
      | smul c _ ih => rw [T.map_smul]; exact VecSpan.smul c ih

/-! ### 3. Concrete Field `𝔽₃` and Degenerate Block Closure Space -/

/-- The finite field `𝔽₃ = ℤ/3ℤ` on `Fin 3`. -/
def fieldF3 : FieldData where
  Carrier := Fin 3
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  zero := ⟨0, by decide⟩
  neg a := ⟨(3 - a.val % 3) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  one := ⟨1, by decide⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_zero := by decide
  zero_mul := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

/-- Degenerate block closure space on `Fin 2 × Fin 2`:
    `cl(S)` saturates `S` along second-coordinate fibers `(i, _)`. -/
def blockSpace : ClosureSpace where
  Carrier := Fin 2 × Fin 2
  cl S p := ∃ j : Fin 2, S (p.1, j)
  extensive _ p hp := ⟨p.2, hp⟩
  monotone _ _ hST _ := fun ⟨j, hj⟩ => ⟨j, hST _ hj⟩
  idempotent _ _ := fun ⟨_, ⟨j, hj⟩⟩ => ⟨j, hj⟩

/-! ### 4. Main Theorem -/

/--
**Main Theorem (MO #275557)**:
1. **Pointwise Characterization & Normality of `ker χ`**:
   In any closure space `C`, `f ∈ ker χ` iff `f(a) ∈ cl({a})` and `f⁻¹(a) ∈ cl({a})` for
   all `a ∈ C`; moreover `ker χ` is a normal subgroup of `Aut(C)`.
2. **Non-Degeneracy & `ker χ = Scalars = Z(GL₂(K))` over Any Field `K`**:
   For every field `K`, `vecSpanCl K` is non-degenerate (`IsNonDegenerate (vecSpanCl K)`),
   and for every `T ∈ GL₂(K)`:
   - `InKerChi (vecSpanCl K) (linAutToClosureAut K T)` iff `T` is a nonzero scalar multiple
     of the identity;
   - `T` is a nonzero scalar multiple of the identity iff `T` lies in the center `Z(GL₂(K))`.
3. **Concrete Non-Degenerate Witness (`𝔽₃²`) & Degenerate Counterexample (`blockSpace`)**:
   - On `𝔽₃²`, `IsNonDegenerate (vecSpanCl fieldF3)` holds and there exists a non-identity
     `T : LinAut fieldF3` (`T(1, 0) ≠ (1, 0)`) lying in both `ker χ` and `Z(GL₂(𝔽₃))`.
   - On `blockSpace`, `¬ IsNonDegenerate blockSpace`, `cl(∅) = ∅`, and there exists
     `f : ClosureAut blockSpace` with `InKerChi blockSpace f`, `¬ InCenter blockSpace f`,
     and `f(0, 0) ≠ (0, 0)`.
-/
theorem main :
    -- Part 1: Pointwise characterization and normality of ker χ
    (∀ (C : ClosureSpace) (f g : ClosureAut C),
      (InKerChi C f ↔
        ∀ a : C.Carrier, C.cl (fun y => y = a) (f.fn a) ∧ C.cl (fun y => y = a) (f.inv a)) ∧
      InKerChi C (ClosureAut.id C) ∧
      (InKerChi C f → InKerChi C g → InKerChi C (ClosureAut.comp g f)) ∧
      (InKerChi C f → InKerChi C (ClosureAut.symm f)) ∧
      (InKerChi C f → InKerChi C (ClosureAut.comp g (ClosureAut.comp f (ClosureAut.symm g))))) ∧
    -- Part 2: Non-degeneracy and ker χ = Scalars = Z(GL₂(K)) over any field K
    (∀ (K : FieldData),
      IsNonDegenerate (vecSpanCl K) ∧
      ∀ (T : LinAut K),
        (InKerChi (vecSpanCl K) (linAutToClosureAut K T) ↔
          ∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2)) ∧
        ((∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2)) ↔
          ∀ (G : LinAut K) (v : K.Carrier × K.Carrier), T.fn (G.fn v) = G.fn (T.fn v))) ∧
    -- Part 3: Concrete positive witness (𝔽₃²) and degenerate counterexample (blockSpace)
    (IsNonDegenerate (vecSpanCl fieldF3) ∧
     (∃ T : LinAut fieldF3,
       T.fn (fieldF3.one, fieldF3.zero) ≠ (fieldF3.one, fieldF3.zero) ∧
       InKerChi (vecSpanCl fieldF3) (linAutToClosureAut fieldF3 T) ∧
       ∀ (G : LinAut fieldF3) (v : fieldF3.Carrier × fieldF3.Carrier),
         T.fn (G.fn v) = G.fn (T.fn v)) ∧
     ¬ IsNonDegenerate blockSpace ∧
     (∀ x : blockSpace.Carrier, ¬ blockSpace.cl (fun _ => False) x) ∧
     (∃ f : ClosureAut blockSpace,
       f.fn (⟨0, by decide⟩, ⟨0, by decide⟩) ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) ∧
       InKerChi blockSpace f ∧
       ¬ InCenter blockSpace f)) := by
  sorry

end OMA.S_mo_275557
