import Mathlib.Init

/-!
# Right Kan Liftings in Bicategories with Adjoints and Fourier-Mukai Serre Bicategories

Formalization of MathOverflow #364739 (Kan liftings and projective varieties):
Given a bicategory where every 1-morphism admits left and right adjoints
(such as the Fourier-Mukai bicategory Var of smooth projective varieties via
Serre kernels, Caldararu-Willerton), we prove:

1. Universal Bicategorical Existence, Absoluteness & Uniqueness:
   Whenever f : B -> C has a right adjoint fR : C -> B in any bicategory B,
   the composite fR o g is an absolute right Kan lifting Rift_f(g) for every g : A -> C,
   unique up to unique 2-isomorphism.
2. Dual & Extension Constructions:
   Left adjoints fL -| f yield left Kan liftings Lift_f(g) = fL o g and right Kan
   extensions Ran_f(g) = g o fL; right adjoints f -| fR yield left Kan extensions
   Lan_f(g) = g o fR.
3. Exact Bicategorical Characterization (Street's Theorem / General Schemes Boundary):
   A 1-morphism f : B -> C admits a right adjoint iff the identity id_C admits an
   absolute right Kan lifting along f.
4. Serre-Kernel Bicategory Formula (Model of Var):
   In any Serre bicategory (with Serre kernels S_X and dual kernels P^v satisfying
   P -| S_Y o P^v and P^v o S_Z -| P), every pair of kernels admits explicit
   absolute right Kan liftings Rift_P(Q) = (S_Y o P^v) o Q, left Kan liftings
   Lift_P(Q) = (P^v o S_Z) o Q, and both Kan extensions.
5. Concrete Non-Degenerate Serre Bicategory Instantiation (zero Classical.choice):
   (a) A multi-object Serre bicategory on objects Int with 1-cells FMKernel (rank, shift),
       2-cells FMHom2 (integer matrices), vertical composition fmVcomp, Fourier-Mukai
       convolution fmHcomp, Serre kernels fmSerre, dual kernels fmDual, and distinct
       non-trivial 2-cells on a rank-2 kernel;
   (b) intOrderBicat: the 2-category of monotone maps on Z, exhibiting a 1-morphism
       with strictly distinct left and right Kan liftings (ceilDiv2 vs floorDiv2)
       and a 1-morphism (zeroMap) with no right Kan lifting of id.
-/

namespace OMA.S_mo_364739

/-- A weak 2-category (bicategory) on given 0-cells, 1-cells, and 2-cells,
    with explicit associator, unitors, and coherence laws. -/
structure Bicategory (Obj : Type) (Hom1 : Obj → Obj → Type)
    (Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type) where
  id2 : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f f
  vcomp : ∀ {X Y : Obj} {f g h : Hom1 X Y}, Hom2 g h → Hom2 f g → Hom2 f h
  vcomp_id_left : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom1 X Y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  id1 : ∀ (X : Obj), Hom1 X X
  hcomp : ∀ {X Y Z : Obj}, Hom1 Y Z → Hom1 X Y → Hom1 X Z
  hcomp2 : ∀ {X Y Z : Obj} {g₁ g₂ : Hom1 Y Z} {f₁ f₂ : Hom1 X Y},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (hcomp g₁ f₁) (hcomp g₂ f₂)
  hcomp2_id : ∀ {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y),
    hcomp2 (id2 g) (id2 f) = id2 (hcomp g f)
  interchange : ∀ {X Y Z : Obj} {g₁ g₂ g₃ : Hom1 Y Z} {f₁ f₂ f₃ : Hom1 X Y}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp2 β₂ α₂) (hcomp2 β₁ α₁) = hcomp2 (vcomp β₂ β₁) (vcomp α₂ α₁)
  assoc : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    Hom2 (hcomp (hcomp h g) f) (hcomp h (hcomp g f))
  assocInv : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    Hom2 (hcomp h (hcomp g f)) (hcomp (hcomp h g) f)
  assoc_inv_left : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    vcomp (assocInv h g f) (assoc h g f) = id2 (hcomp (hcomp h g) f)
  assoc_inv_right : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    vcomp (assoc h g f) (assocInv h g f) = id2 (hcomp h (hcomp g f))
  assoc_nat : ∀ {W X Y Z : Obj} {h₁ h₂ : Hom1 Y Z} {g₁ g₂ : Hom1 X Y} {f₁ f₂ : Hom1 W X}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (assoc h₂ g₂ f₂) (hcomp2 (hcomp2 γ β) α) =
      vcomp (hcomp2 γ (hcomp2 β α)) (assoc h₁ g₁ f₁)
  leftUnitor : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 (hcomp (id1 Y) f) f
  leftUnitorInv : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f (hcomp (id1 Y) f)
  leftUnitor_inv_left : ∀ {X Y : Obj} (f : Hom1 X Y),
    vcomp (leftUnitorInv f) (leftUnitor f) = id2 (hcomp (id1 Y) f)
  leftUnitor_inv_right : ∀ {X Y : Obj} (f : Hom1 X Y),
    vcomp (leftUnitor f) (leftUnitorInv f) = id2 f
  leftUnitor_nat : ∀ {X Y : Obj} {f₁ f₂ : Hom1 X Y} (α : Hom2 f₁ f₂),
    vcomp (leftUnitor f₂) (hcomp2 (id2 (id1 Y)) α) = vcomp α (leftUnitor f₁)
  rightUnitor : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 (hcomp f (id1 X)) f
  rightUnitorInv : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f (hcomp f (id1 X))
  rightUnitor_inv_left : ∀ {X Y : Obj} (f : Hom1 X Y),
    vcomp (rightUnitorInv f) (rightUnitor f) = id2 (hcomp f (id1 X))
  rightUnitor_inv_right : ∀ {X Y : Obj} (f : Hom1 X Y),
    vcomp (rightUnitor f) (rightUnitorInv f) = id2 f
  rightUnitor_nat : ∀ {X Y : Obj} {f₁ f₂ : Hom1 X Y} (α : Hom2 f₁ f₂),
    vcomp (rightUnitor f₂) (hcomp2 α (id2 (id1 X))) = vcomp α (rightUnitor f₁)
  pentagon : ∀ {V W X Y Z : Obj} (k : Hom1 Y Z) (h : Hom1 X Y) (g : Hom1 W X) (f : Hom1 V W),
    vcomp (hcomp2 (id2 k) (assoc h g f))
      (vcomp (assoc k (hcomp h g) f) (hcomp2 (assoc k h g) (id2 f))) =
      vcomp (assoc k h (hcomp g f)) (assoc (hcomp k h) g f)
  triangle : ∀ {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y),
    vcomp (hcomp2 (id2 g) (leftUnitor f)) (assoc g (id1 Y) f) =
      hcomp2 (rightUnitor g) (id2 f)

/-- A 2-isomorphism between parallel 1-morphisms in a bicategory. -/
structure Iso2 {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} (f g : Hom1 X Y) where
  hom : Hom2 f g
  inv : Hom2 g f
  inv_hom : B.vcomp inv hom = B.id2 f
  hom_inv : B.vcomp hom inv = B.id2 g

/-- An internal adjunction f -| u in a bicategory B. -/
structure Adjunction {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} (f : Hom1 X Y) (u : Hom1 Y X) where
  unit : Hom2 (B.id1 X) (B.hcomp u f)
  counit : Hom2 (B.hcomp f u) (B.id1 Y)
  triangle_left :
    B.vcomp (B.leftUnitor f)
      (B.vcomp (B.hcomp2 counit (B.id2 f))
        (B.vcomp (B.assocInv f u f)
          (B.vcomp (B.hcomp2 (B.id2 f) unit) (B.rightUnitorInv f)))) = B.id2 f
  triangle_right :
    B.vcomp (B.rightUnitor u)
      (B.vcomp (B.hcomp2 (B.id2 u) counit)
        (B.vcomp (B.assoc u f u)
          (B.vcomp (B.hcomp2 unit (B.id2 u)) (B.leftUnitorInv u)))) = B.id2 u

/-- A right Kan lifting (r, eps) of g : A -> C along f : B -> C. -/
structure RightKanLifting {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (f : Hom1 X Y) (g : Hom1 A Y) (r : Hom1 A X) where
  eps : Hom2 (B.hcomp f r) g
  factor : ∀ {h : Hom1 A X}, Hom2 (B.hcomp f h) g → Hom2 h r
  fac_eq : ∀ {h : Hom1 A X} (γ : Hom2 (B.hcomp f h) g),
    B.vcomp eps (B.hcomp2 (B.id2 f) (factor γ)) = γ
  fac_uniq : ∀ {h : Hom1 A X} (γ : Hom2 (B.hcomp f h) g) (β : Hom2 h r),
    B.vcomp eps (B.hcomp2 (B.id2 f) β) = γ → β = factor γ

/-- A right Kan lifting (r, eps) of g along f is absolute if precomposition with any k
    yields a right Kan lifting of g o k along f. -/
def IsAbsRightKanLifting {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (f : Hom1 X Y) (g : Hom1 A Y) (r : Hom1 A X)
    (eps : Hom2 (B.hcomp f r) g) : Prop :=
  ∀ {Z : Obj} (k : Hom1 Z A),
    ∃ (rkl : RightKanLifting B f (B.hcomp g k) (B.hcomp r k)),
      rkl.eps = B.vcomp (B.hcomp2 eps (B.id2 k)) (B.assocInv f r k)

/-- A left Kan lifting (l, eta) of g : A -> C along f : B -> C. -/
structure LeftKanLifting {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (f : Hom1 X Y) (g : Hom1 A Y) (l : Hom1 A X) where
  eta : Hom2 g (B.hcomp f l)
  factor : ∀ {h : Hom1 A X}, Hom2 g (B.hcomp f h) → Hom2 l h
  fac_eq : ∀ {h : Hom1 A X} (γ : Hom2 g (B.hcomp f h)),
    B.vcomp (B.hcomp2 (B.id2 f) (factor γ)) eta = γ
  fac_uniq : ∀ {h : Hom1 A X} (γ : Hom2 g (B.hcomp f h)) (β : Hom2 l h),
    B.vcomp (B.hcomp2 (B.id2 f) β) eta = γ → β = factor γ

/-- A right Kan extension (r, eps) of g : A -> C along j : A -> B. -/
structure RightKanExtension {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (j : Hom1 A X) (g : Hom1 A Y) (r : Hom1 X Y) where
  eps : Hom2 (B.hcomp r j) g
  factor : ∀ {h : Hom1 X Y}, Hom2 (B.hcomp h j) g → Hom2 h r
  fac_eq : ∀ {h : Hom1 X Y} (γ : Hom2 (B.hcomp h j) g),
    B.vcomp eps (B.hcomp2 (factor γ) (B.id2 j)) = γ
  fac_uniq : ∀ {h : Hom1 X Y} (γ : Hom2 (B.hcomp h j) g) (β : Hom2 h r),
    B.vcomp eps (B.hcomp2 β (B.id2 j)) = γ → β = factor γ

/-- A left Kan extension (l, eta) of g : A -> C along j : A -> B. -/
structure LeftKanExtension {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (j : Hom1 A X) (g : Hom1 A Y) (l : Hom1 X Y) where
  eta : Hom2 g (B.hcomp l j)
  factor : ∀ {h : Hom1 X Y}, Hom2 g (B.hcomp h j) → Hom2 l h
  fac_eq : ∀ {h : Hom1 X Y} (γ : Hom2 g (B.hcomp h j)),
    B.vcomp (B.hcomp2 (factor γ) (B.id2 j)) eta = γ
  fac_uniq : ∀ {h : Hom1 X Y} (γ : Hom2 g (B.hcomp h j)) (β : Hom2 l h),
    B.vcomp (B.hcomp2 β (B.id2 j)) eta = γ → β = factor γ

/-- A Serre bicategory modeling the Fourier-Mukai bicategory Var of smooth projective
    varieties (Caldararu-Willerton): each object has a Serre kernel S_X, each 1-morphism
    P : Y -> Z has a dual kernel P^v : Z -> Y, and P admits right adjoint S_Y o P^v
    and left adjoint P^v o S_Z. -/
structure SerreBicategory (Obj : Type) (Hom1 : Obj → Obj → Type)
    (Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type) where
  toBicategory : Bicategory Obj Hom1 Hom2
  serre : ∀ (X : Obj), Hom1 X X
  dual : ∀ {X Y : Obj}, Hom1 X Y → Hom1 Y X
  rightAdj : ∀ {Y Z : Obj} (P : Hom1 Y Z),
    Adjunction toBicategory P (toBicategory.hcomp (serre Y) (dual P))
  leftAdj : ∀ {Y Z : Obj} (P : Hom1 Y Z),
    Adjunction toBicategory (toBicategory.hcomp (dual P) (serre Z)) P

/-! ### Concrete Non-Degenerate Instantiation 1: Shifted Z-Linear Fourier-Mukai Kernels -/

/-- A shifted finite-rank Z-linear kernel (rank, shift). -/
structure FMKernel where
  rank : Nat
  shift : Int

/-- Degree-0 Z-linear 2-morphisms between shifted finite-rank kernels. -/
def FMHom2 (P Q : FMKernel) : Type :=
  if P.shift = Q.shift then (Fin Q.rank → Fin P.rank → Int) else PUnit

/-- Identity 2-morphism on a shifted kernel. -/
def fmId2 (P : FMKernel) : FMHom2 P P := by
  unfold FMHom2
  rw [if_pos rfl]
  exact fun i j => if i = j then (1 : Int) else 0

/-- Finite sum of an Int-valued function on Fin n. -/
def finSumInt : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Matrix multiplication of two integer matrices. -/
def matMul {a b c : Nat} (M : Fin c → Fin b → Int) (N : Fin b → Fin a → Int) :
    Fin c → Fin a → Int :=
  fun i k => finSumInt b (fun j => M i j * N j k)

/-- Vertical composition in the shifted Fourier-Mukai kernel bicategory. -/
def fmVcomp {P Q R : FMKernel} (β : FMHom2 Q R) (α : FMHom2 P Q) : FMHom2 P R := by
  unfold FMHom2 at β α ⊢
  by_cases hpq : P.shift = Q.shift
  · by_cases hqr : Q.shift = R.shift
    · have hpr : P.shift = R.shift := hpq.trans hqr
      rw [if_pos hpr]
      rw [if_pos hpq] at α
      rw [if_pos hqr] at β
      exact matMul β α
    · have hpr : P.shift ≠ R.shift := fun h => hqr (hpq.symm.trans h)
      rw [if_neg hpr]
      exact PUnit.unit
  · by_cases hpr : P.shift = R.shift
    · rw [if_pos hpr]
      exact fun _ _ => 0
    · rw [if_neg hpr]
      exact PUnit.unit

/-- Fourier-Mukai convolution of shifted kernels over intermediate dimension dY. -/
def fmHcomp (dY : Int) (Q P : FMKernel) : FMKernel :=
  ⟨Q.rank * P.rank, Q.shift + P.shift - dY⟩

/-- Identity kernel at dimension dX. -/
def fmId1 (dX : Int) : FMKernel :=
  ⟨1, dX⟩

/-- Calabi-Yau Serre kernel at dimension dX. -/
def fmSerre (dX : Int) : FMKernel :=
  ⟨1, dX⟩

/-- Derived dual kernel P^v for P : dY -> dZ. -/
def fmDual (dY dZ : Int) (P : FMKernel) : FMKernel :=
  ⟨P.rank, dY + dZ - P.shift⟩

/-! ### Concrete Non-Degenerate Instantiation 2: Monotone Maps on Z (2-Category) -/

/-- Monotone endomaps on Z. -/
structure IntMono where
  fn : Int → Int
  mono : ∀ {a b : Int}, a ≤ b → fn a ≤ fn b

/-- Pointwise order 2-cells between monotone maps on Z. -/
def IntMonoHom2 (f g : IntMono) : Type :=
  PLift (∀ x : Int, f.fn x ≤ g.fn x)

/-- The 2-category of monotone maps on Z (single object PUnit). -/
def intOrderBicat : Bicategory PUnit (fun _ _ => IntMono) (fun f g => IntMonoHom2 f g) where
  id2 := fun _ => ⟨fun _ => Int.le_refl _⟩
  vcomp := fun β α => ⟨fun x => Int.le_trans (α.down x) (β.down x)⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  id1 := fun _ => ⟨fun x => x, fun h => h⟩
  hcomp := fun g f => ⟨fun x => g.fn (f.fn x), fun h => g.mono (f.mono h)⟩
  hcomp2 := fun {_ _ _ g₁ _ _ f₂} β α =>
    ⟨fun x => Int.le_trans (g₁.mono (α.down x)) (β.down (f₂.fn x))⟩
  hcomp2_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => ⟨fun _ => Int.le_refl _⟩
  assocInv := fun _ _ _ => ⟨fun _ => Int.le_refl _⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ => ⟨fun _ => Int.le_refl _⟩
  leftUnitorInv := fun _ => ⟨fun _ => Int.le_refl _⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ => ⟨fun _ => Int.le_refl _⟩
  rightUnitorInv := fun _ => ⟨fun _ => Int.le_refl _⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

/-- Doubling map x ↦ 2*x on Z. -/
def doubleMap : IntMono where
  fn := fun x => 2 * x
  mono := fun {_ _} h => by omega

/-- Floor division by 2 on Z (right adjoint to doubleMap). -/
def floorDiv2 : IntMono where
  fn := fun y => y / 2
  mono := fun {_ _} h => by omega

/-- Ceiling division by 2 on Z (left adjoint to doubleMap). -/
def ceilDiv2 : IntMono where
  fn := fun y => (y + 1) / 2
  mono := fun {_ _} h => by omega

/-- Constant zero map on Z (has neither right adjoint nor right Kan lifting of id). -/
def zeroMap : IntMono where
  fn := fun _ => 0
  mono := fun _ => Int.le_refl 0

/--
Main theorem answering MathOverflow #364739 (Kan liftings and projective varieties):

(1) Universal Existence, Absoluteness & Uniqueness in any Bicategory:
    If f : B -> C has a right adjoint fR : C -> B, then for every g : A -> C,
    fR o g is an absolute right Kan lifting of g along f, and any two right Kan
    liftings of g along f are uniquely 2-isomorphic.
(2) Dual Liftings & Kan Extensions from Adjoints:
    Left adjoints fL -| f yield left Kan liftings Lift_f(g) = fL o g and right Kan
    extensions Ran_f(g) = g o fL; right adjoints f -| fR yield left Kan extensions
    Lan_f(g) = g o fR.
(3) Exact Converse Characterization (Street's Theorem / General Schemes Boundary):
    In any bicategory, f : B -> C admits a right adjoint iff id_C admits an absolute
    right Kan lifting along f.
(4) Serre-Kernel Bicategory Formula (Model of Var):
    In any Serre bicategory, every pair of kernels admits an explicit absolute right
    Kan lifting Rift_P(Q) = (S_Y o P^v) o Q, left Kan lifting Lift_P(Q) = (P^v o S_Z) o Q,
    and both right and left Kan extensions.
(5) Concrete Non-Degenerate Serre Bicategory Instantiation (FMKernel):
    There exists a Serre bicategory S on objects Int, 1-cells FMKernel, 2-cells FMHom2,
    whose identity 2-cell is fmId2, vertical composition is fmVcomp, identity 1-cell is
    fmId1, horizontal composition is fmHcomp, Serre kernel is fmSerre, dual is fmDual,
    and whose 2-cell space on a rank-2 kernel has distinct elements.
(6) Concrete Non-Symmetric & Non-Existence Witnesses on intOrderBicat:
    doubleMap admits both right Kan lifting floorDiv2 and left Kan lifting ceilDiv2
    of id with floorDiv2.fn 1 ≠ ceilDiv2.fn 1, while zeroMap admits no right Kan
    lifting of id (and no right adjoint).
-/
theorem main :
    -- (1a) Right adjoint yields absolute right Kan lifting fR o g
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj} (f : Hom1 X Y) (fR : Hom1 Y X),
      Adjunction B f fR →
      ∀ (g : Hom1 A Y),
        ∃ (rkl : RightKanLifting B f g (B.hcomp fR g)),
          IsAbsRightKanLifting B f g (B.hcomp fR g) rkl.eps) ∧
    -- (1b) Uniqueness of right Kan liftings up to unique 2-isomorphism
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj} (f : Hom1 X Y) (g : Hom1 A Y)
      (r₁ r₂ : Hom1 A X) (K₁ : RightKanLifting B f g r₁) (K₂ : RightKanLifting B f g r₂),
      ∃ (iso : Iso2 B r₁ r₂),
        B.vcomp K₂.eps (B.hcomp2 (B.id2 f) iso.hom) = K₁.eps ∧
        ∀ (φ : Hom2 r₁ r₂), B.vcomp K₂.eps (B.hcomp2 (B.id2 f) φ) = K₁.eps → φ = iso.hom) ∧
    -- (2) Left Kan liftings, right Kan extensions, and left Kan extensions from adjoints
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj} (f : Hom1 X Y) (fL : Hom1 Y X),
      Adjunction B fL f →
      (∀ (g : Hom1 A Y), Nonempty (LeftKanLifting B f g (B.hcomp fL g))) ∧
      (∀ (g : Hom1 X A), Nonempty (RightKanExtension B f g (B.hcomp g fL)))) ∧
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj} (f : Hom1 X Y) (fR : Hom1 Y X),
      Adjunction B f fR →
      ∀ (g : Hom1 X A), Nonempty (LeftKanExtension B f g (B.hcomp g fR))) ∧
    -- (3) Exact converse characterization: right adjoint <-> absolute Rift_f(id_Y)
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} (f : Hom1 X Y),
      (∃ (fR : Hom1 Y X), Nonempty (Adjunction B f fR)) ↔
      (∃ (r : Hom1 Y X) (rkl : RightKanLifting B f (B.id1 Y) r),
        IsAbsRightKanLifting B f (B.id1 Y) r rkl.eps)) ∧
    -- (4) Explicit Serre-kernel bicategory formula (model of Var)
    (∀ {Obj : Type} {Hom1 : Obj → Obj → Type}
      {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
      (S : SerreBicategory Obj Hom1 Hom2) {X Y Z : Obj}
      (P : Hom1 Y Z) (Q : Hom1 X Z),
      (∃ (rkl : RightKanLifting S.toBicategory P Q
          (S.toBicategory.hcomp (S.toBicategory.hcomp (S.serre Y) (S.dual P)) Q)),
        IsAbsRightKanLifting S.toBicategory P Q
          (S.toBicategory.hcomp (S.toBicategory.hcomp (S.serre Y) (S.dual P)) Q) rkl.eps) ∧
      Nonempty (LeftKanLifting S.toBicategory P Q
        (S.toBicategory.hcomp (S.toBicategory.hcomp (S.dual P) (S.serre Z)) Q))) ∧
    -- (5) Concrete non-degenerate Serre bicategory of shifted Z-linear kernels
    (∃ (S : SerreBicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q)),
      (∀ (X Y : Int) (P : FMKernel), S.toBicategory.id2 (X := X) (Y := Y) P = fmId2 P) ∧
      (∀ (X Y : Int) (P Q R : FMKernel) (β : FMHom2 Q R) (α : FMHom2 P Q),
        S.toBicategory.vcomp (X := X) (Y := Y) β α = fmVcomp β α) ∧
      (∀ (dX : Int), S.toBicategory.id1 dX = fmId1 dX) ∧
      (∀ (dX dY dZ : Int) (Q P : FMKernel),
        S.toBicategory.hcomp (X := dX) (Y := dY) (Z := dZ) Q P = fmHcomp dY Q P) ∧
      (∀ (dX : Int), S.serre dX = fmSerre dX) ∧
      (∀ (dY dZ : Int) (P : FMKernel), S.dual (X := dY) (Y := dZ) P = fmDual dY dZ P) ∧
      (∃ (α β : FMHom2 ⟨2, 1⟩ ⟨2, 1⟩), α ≠ β)) ∧
    -- (6) Concrete non-symmetric Lift != Rift and non-existence witness on intOrderBicat
    (Nonempty (RightKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) doubleMap (intOrderBicat.id1 PUnit.unit) floorDiv2) ∧
      Nonempty (LeftKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) doubleMap (intOrderBicat.id1 PUnit.unit) ceilDiv2) ∧
      floorDiv2.fn 1 ≠ ceilDiv2.fn 1 ∧
      (∀ (r : IntMono), RightKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) zeroMap (intOrderBicat.id1 PUnit.unit) r → False)) := by
  sorry

end OMA.S_mo_364739
