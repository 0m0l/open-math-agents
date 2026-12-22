import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Pi.Basic

namespace OMA.S_mo_365501

/-!
# Group Cohomology as Homotopy Groups (MathOverflow 365501)

This formalization models all three parts of the question from first principles:
1. For a group extension `1 → Ker p → E → G → 1`, the section groupoid `SectionObj p`
   has `π₁ ≃* H⁰(G; Ker p)` as groups and `π₀ ≃ H¹(G; Ker p)` as pointed sets.
2. For an abelian `G`-module `A`, the bar coboundary satisfies `d ∘ d = 0`, and the
   non-connective `Ω`-spectrum `{X_n}_{n ∈ ℕ}` of section spaces (modeled via Dold-Kan
   as truncated shifted cochain complexes) satisfies `π_{k+1}(X_{n+1}) ≃+ π_k(X_n)`
   for all `n, k` and `π_{n-i}(X_n) ≃+ H^i(G; A)` for all `i ≤ n`.
3. As the single-loop-space analogue, for a `G`-crossed module `∂ : M → N`:
   - `H⁰(G; M → N) = (ker ∂)^G` is an abelian group;
   - `H¹(G; M → N)` carries a group structure specializing to `N^G` when `M` is
     trivial and to `H¹(G; M)` when `N` is trivial;
   - `H²(G; M → N)` is a pointed set of Dedecker-Breen 2-cocycles modulo
     coboundary equivalence;
   - the lifting problem for a 1-cochain `f : G → N` with boundary lift `c` is
     governed by a 3-cocycle obstruction in `H³(G; (ker ∂)_f)`.
-/

-- ============================================================================
-- Part 1: Non-abelian G-groups, H⁰, H¹, and the Section Groupoid
-- ============================================================================

/-- A group `A` equipped with an action of a group `G` by group automorphisms. -/
structure GGroup (G A : Type*) [Group G] [Group A] where
  act : G → A → A
  one_act : ∀ a, act 1 a = a
  mul_act : ∀ g h a, act (g * h) a = act g (act h a)
  act_mul : ∀ g a b, act g (a * b) = act g a * act g b

/-- The `0`-th non-abelian group cohomology `H⁰(G; A) = A^G`. -/
abbrev NonAbelianH0 {G A : Type*} [Group G] [Group A] (ga : GGroup G A) : Type _ :=
  { a : A // ∀ g : G, ga.act g a = a }

instance {G A : Type*} [Group G] [Group A] (ga : GGroup G A) : Group (NonAbelianH0 ga) where
  mul x y := ⟨x.1 * y.1, fun g => by rw [ga.act_mul, x.2 g, y.2 g]⟩
  one := ⟨1, fun g => by
    have h := ga.act_mul g 1 1
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)⟩
  inv x := ⟨x.1⁻¹, fun g => by
    have h := ga.act_mul g x.1 x.1⁻¹
    rw [mul_inv_cancel, x.2 g] at h
    have h1 : ga.act g 1 = 1 := by
      have h0 := ga.act_mul g 1 1
      rw [mul_one] at h0
      exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
    rw [h1] at h
    exact mul_left_cancel (h.symm.trans (mul_inv_cancel x.1).symm)⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)

/-- Non-abelian 1-cocycles `Z¹(G; A)`: crossed homomorphisms `c(gh) = c(g) · (g · c(h))`. -/
abbrev NonAbelianZ1 {G A : Type*} [Group G] [Group A] (ga : GGroup G A) : Type _ :=
  { c : G → A // ∀ g h : G, c (g * h) = c g * ga.act g (c h) }

/-- Coboundary equivalence on non-abelian 1-cocycles. -/
def NonAbelianH1Rel {G A : Type*} [Group G] [Group A] (ga : GGroup G A)
    (c₁ c₂ : NonAbelianZ1 ga) : Prop :=
  ∃ a : A, ∀ g : G, c₂.1 g = a * c₁.1 g * (ga.act g a)⁻¹

def nonAbelianH1Setoid {G A : Type*} [Group G] [Group A] (ga : GGroup G A) :
    Setoid (NonAbelianZ1 ga) where
  r := NonAbelianH1Rel ga
  iseqv :=
    { refl := fun c => ⟨1, fun g => by
        have h1 : ga.act g 1 = 1 := by
          have h0 := ga.act_mul g 1 1
          rw [mul_one] at h0
          exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
        rw [h1, inv_one, one_mul, mul_one]⟩
      symm := fun {c₁ c₂} ⟨a, ha⟩ => ⟨a⁻¹, fun g => by
        have hact_inv : ga.act g a⁻¹ = (ga.act g a)⁻¹ := by
          have h := ga.act_mul g a a⁻¹
          rw [mul_inv_cancel] at h
          have h1 : ga.act g 1 = 1 := by
            have h0 := ga.act_mul g 1 1
            rw [mul_one] at h0
            exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
          rw [h1] at h
          exact mul_left_cancel (h.symm.trans (mul_inv_cancel (ga.act g a)).symm)
        rw [ha g, hact_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
          mul_assoc, inv_mul_cancel, mul_one]⟩
      trans := fun {c₁ c₂ c₃} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b * a, fun g => by
        rw [hb g, ha g, ga.act_mul, mul_inv_rev]
        simp only [mul_assoc]⟩ }

/-- The pointed set `H¹(G; A)` of non-abelian 1-cocycles modulo coboundaries. -/
def NonAbelianH1 {G A : Type*} [Group G] [Group A] (ga : GGroup G A) : Type _ :=
  Quotient (nonAbelianH1Setoid ga)

/-- Distinguished basepoint of `H¹(G; A)` (the trivial 1-cocycle). -/
def nonAbelianH1Base {G A : Type*} [Group G] [Group A] (ga : GGroup G A) : NonAbelianH1 ga :=
  Quotient.mk (nonAbelianH1Setoid ga) ⟨fun _ => 1, fun g _ => by
    have h1 : ga.act g 1 = 1 := by
      have h0 := ga.act_mul g 1 1
      rw [mul_one] at h0
      exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
    rw [h1, mul_one]⟩

/-- The kernel `Ker p = { e : E // p e = 1 }` of a group homomorphism `p : E →* G`. -/
abbrev Ker {E G : Type*} [Group E] [Group G] (p : E →* G) : Type _ :=
  { e : E // p e = 1 }

instance {E G : Type*} [Group E] [Group G] (p : E →* G) : Group (Ker p) where
  mul x y := ⟨x.1 * y.1, by rw [map_mul, x.2, y.2, mul_one]⟩
  one := ⟨1, map_one p⟩
  inv x := ⟨x.1⁻¹, by rw [map_inv, x.2, inv_one]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)

/-- Objects of the section groupoid `Sect(E → G)`: group homomorphisms `s : G →* E` with `p ∘ s = id`. -/
abbrev SectionObj {E G : Type*} [Group E] [Group G] (p : E →* G) : Type _ :=
  { s : G →* E // ∀ g : G, p (s g) = g }

/-- Morphisms in the section groupoid `Sect(E → G)`: conjugation by `a ∈ Ker p`. -/
abbrev SectionHom {E G : Type*} [Group E] [Group G] {p : E →* G}
    (s₁ s₂ : SectionObj p) : Type _ :=
  { a : Ker p // ∀ g : G, a.1 * s₁.1 g * a.1⁻¹ = s₂.1 g }

/-- Automorphism group `π₁(Sect(E → G), s₀) = Aut(s₀)` of a basepoint section `s₀`. -/
abbrev SectionAut {E G : Type*} [Group E] [Group G] {p : E →* G} (s₀ : SectionObj p) : Type _ :=
  SectionHom s₀ s₀

instance {E G : Type*} [Group E] [Group G] {p : E →* G} (s₀ : SectionObj p) :
    Group (SectionAut s₀) where
  mul x y := ⟨x.1 * y.1, fun g => by
    change x.1.1 * y.1.1 * s₀.1 g * (x.1.1 * y.1.1)⁻¹ = s₀.1 g
    calc x.1.1 * y.1.1 * s₀.1 g * (x.1.1 * y.1.1)⁻¹
        = x.1.1 * (y.1.1 * s₀.1 g * y.1.1⁻¹) * x.1.1⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]
      _ = x.1.1 * s₀.1 g * x.1.1⁻¹ := by rw [y.2 g]
      _ = s₀.1 g := x.2 g⟩
  one := ⟨1, fun g => by change 1 * s₀.1 g * (1 : E)⁻¹ = s₀.1 g; rw [inv_one, one_mul, mul_one]⟩
  inv x := ⟨x.1⁻¹, fun g => by
    change x.1.1⁻¹ * s₀.1 g * (x.1.1⁻¹)⁻¹ = s₀.1 g
    rw [inv_inv]
    calc x.1.1⁻¹ * s₀.1 g * x.1.1
        = x.1.1⁻¹ * (x.1.1 * s₀.1 g * x.1.1⁻¹) * x.1.1 := by rw [x.2 g]
      _ = s₀.1 g := by simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)

/-- Connected components relation on `SectionObj p` (existence of a morphism in the groupoid). -/
def sectionPi0Setoid {E G : Type*} [Group E] [Group G] (p : E →* G) :
    Setoid (SectionObj p) where
  r s₁ s₂ := Nonempty (SectionHom s₁ s₂)
  iseqv :=
    { refl := fun s => ⟨⟨1, fun g => by
        change 1 * s.1 g * (1 : E)⁻¹ = s.1 g; rw [inv_one, one_mul, mul_one]⟩⟩
      symm := fun {s₁ s₂} ⟨⟨a, ha⟩⟩ => ⟨⟨a⁻¹, fun g => by
        change a.1⁻¹ * s₂.1 g * (a.1⁻¹)⁻¹ = s₁.1 g
        rw [← ha g, inv_inv]
        simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one]⟩⟩
      trans := fun {s₁ s₂ s₃} ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ => ⟨⟨b * a, fun g => by
        change b.1 * a.1 * s₁.1 g * (b.1 * a.1)⁻¹ = s₃.1 g
        calc b.1 * a.1 * s₁.1 g * (b.1 * a.1)⁻¹
            = b.1 * (a.1 * s₁.1 g * a.1⁻¹) * b.1⁻¹ := by rw [mul_inv_rev]; simp only [mul_assoc]
          _ = b.1 * s₂.1 g * b.1⁻¹ := by rw [ha g]
          _ = s₃.1 g := hb g⟩⟩ }

/-- `π₀(Sect(E → G))`, the set of isomorphism classes of sections. -/
def SectionPi0 {E G : Type*} [Group E] [Group G] (p : E →* G) : Type _ :=
  Quotient (sectionPi0Setoid p)

/-- The conjugation `G`-group action on `Ker p` induced by a basepoint section `s₀`. -/
def sectionGGroup {E G : Type*} [Group E] [Group G] {p : E →* G} (s₀ : SectionObj p) :
    GGroup G (Ker p) where
  act g a := ⟨s₀.1 g * a.1 * (s₀.1 g)⁻¹, by
    rw [map_mul, map_mul, map_inv, a.2, mul_one, mul_inv_cancel]⟩
  one_act a := Subtype.ext (by simp only [map_one, one_mul, inv_one, mul_one])
  mul_act g h a := Subtype.ext (by simp only [map_mul, mul_inv_rev, mul_assoc])
  act_mul g a b := Subtype.ext (by
    change s₀.1 g * (a.1 * b.1) * (s₀.1 g)⁻¹ =
      (s₀.1 g * a.1 * (s₀.1 g)⁻¹) * (s₀.1 g * b.1 * (s₀.1 g)⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left])

-- ============================================================================
-- Part 2: Abelian G-modules, Inhomogeneous Bar Cochains, and Ω-Spectrum
-- ============================================================================

/-- An additive abelian group `A` equipped with a left `G`-action by additive automorphisms. -/
structure GModule (G A : Type*) [Group G] [AddCommGroup A] where
  smul : G → A → A
  one_smul : ∀ a, smul 1 a = a
  mul_smul : ∀ g h a, smul (g * h) a = smul g (smul h a)
  smul_add : ∀ g a b, smul g (a + b) = smul g a + smul g b

/-- Alternating sum `∑_{j=0}^{m-1} (-1)^j f(j)` over `Fin m`. -/
def altSum {A : Type*} [AddCommGroup A] : ∀ {m : ℕ}, (Fin m → A) → A
  | 0, _ => 0
  | _ + 1, f => f 0 - altSum (fun i => f i.succ)

/-- Inhomogeneous `n`-cochains `C^n(G; A) = (G^n → A)`. -/
abbrev Cochain (G A : Type*) (n : ℕ) : Type _ :=
  (Fin n → G) → A

/-- Face map merging adjacent coordinates `k` and `k+1` in a tuple `g : Fin (n + 1) → G`. -/
def mergeTuple {G : Type*} [Group G] {n : ℕ} (k : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun i =>
    if i.val < k.val then g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
    else if i.val = k.val then
      g ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩ * g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    else g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Individual face term `j : Fin (n + 2)` of the inhomogeneous bar coboundary `d^n f`. -/
def faceTerm {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) {n : ℕ}
    (f : Cochain G A n) (g : Fin (n + 1) → G) (j : Fin (n + 2)) : A :=
  if hj0 : j.val = 0 then
    M.smul (g ⟨0, Nat.zero_lt_succ n⟩) (f (fun i => g i.succ))
  else if hjn : j.val ≤ n then
    f (mergeTuple ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.zero_lt_one) hjn⟩ g)
  else
    f (fun i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

/-- Inhomogeneous bar coboundary `d^n : C^n(G; A) → C^{n+1}(G; A)`. -/
def coboundary {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) {n : ℕ}
    (f : Cochain G A n) : Cochain G A (n + 1) :=
  fun g => altSum (faceTerm M f g)

/-- Inhomogeneous bar coboundary packaged as an additive group homomorphism. -/
def coboundaryHom {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) :
    Cochain G A n →+ Cochain G A (n + 1) where
  toFun := coboundary M
  map_zero' := by
    have halt0 : ∀ {m : ℕ}, altSum (fun _ : Fin m => (0 : A)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => simp only [altSum, ih, sub_zero]
    have hsmul0 : ∀ g : G, M.smul g 0 = 0 := fun g => by
      have h := M.smul_add g 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    funext g
    simp only [coboundary, Pi.zero_apply]
    have h : faceTerm M (0 : Cochain G A n) g = fun _ => 0 := by
      funext j
      simp only [faceTerm, Pi.zero_apply]
      split_ifs
      · exact hsmul0 _
      · rfl
      · rfl
    rw [h]
    exact halt0
  map_add' f₁ f₂ := by
    have haltAdd : ∀ {m : ℕ} (u v : Fin m → A), altSum (fun i => u i + v i) = altSum u + altSum v := by
      intro m
      induction m with
      | zero => intro _ _; exact (add_zero 0).symm
      | succ k ih =>
          intro u v
          simp only [altSum, ih, sub_add_sub_comm]
    funext g
    simp only [coboundary, Pi.add_apply]
    have h : faceTerm M (f₁ + f₂) g = fun j => faceTerm M f₁ g j + faceTerm M f₂ g j := by
      funext j
      simp only [faceTerm, Pi.add_apply]
      split_ifs
      · exact M.smul_add _ _ _
      · rfl
      · rfl
    rw [h]
    exact haltAdd _ _

/-- Group `n`-cocycles `Z^n(G; A) = ker(d^n)`. -/
abbrev Cocycle {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) : Type _ :=
  { f : Cochain G A n // coboundary M f = 0 }

instance {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) :
    AddCommGroup (Cocycle M n) :=
  let addFn : Cocycle M n → Cocycle M n → Cocycle M n := fun x y =>
    ⟨x.1 + y.1, by
      change coboundaryHom M n (x.1 + y.1) = 0
      rw [map_add]
      exact (congrArg₂ (· + ·) x.2 y.2).trans (add_zero 0)⟩
  let zeroEl : Cocycle M n := ⟨0, map_zero (coboundaryHom M n)⟩
  let negFn : Cocycle M n → Cocycle M n := fun x =>
    ⟨-x.1, by
      change coboundaryHom M n (-x.1) = 0
      rw [map_neg]
      exact (congrArg Neg.neg x.2).trans neg_zero⟩
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
    zero_add := fun x => Subtype.ext (zero_add x.1)
    add_zero := fun x => Subtype.ext (add_zero x.1)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
    add_comm := fun x y => Subtype.ext (add_comm x.1 y.1) }

/-- Coboundary equivalence on `Z^n(G; A)`. -/
def CohomRel {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) :
    ∀ {n : ℕ}, Cocycle M n → Cocycle M n → Prop
  | 0, f₁, f₂ => f₁ = f₂
  | m + 1, f₁, f₂ => ∃ h : Cochain G A m, f₁.1 - f₂.1 = coboundary M h

def cohomSetoid {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) :
    Setoid (Cocycle M n) where
  r := CohomRel M
  iseqv :=
    { refl := fun f => by
        cases n with
        | zero => rfl
        | succ m => exact ⟨0, by rw [sub_self]; exact (map_zero (coboundaryHom M m)).symm⟩
      symm := fun {f₁ f₂} h => by
        cases n with
        | zero => exact h.symm
        | succ m =>
            rcases h with ⟨u, hu⟩
            refine ⟨-u, ?_⟩
            change f₂.1 - f₁.1 = coboundaryHom M m (-u)
            rw [map_neg, ← neg_sub]
            exact congrArg Neg.neg hu
      trans := fun {f₁ f₂ f₃} h₁ h₂ => by
        cases n with
        | zero => exact h₁.trans h₂
        | succ m =>
            rcases h₁ with ⟨u, hu⟩
            rcases h₂ with ⟨v, hv⟩
            refine ⟨u + v, ?_⟩
            change f₁.1 - f₃.1 = coboundaryHom M m (u + v)
            rw [map_add, ← sub_add_sub_cancel f₁.1 f₂.1 f₃.1]
            exact congrArg₂ (· + ·) hu hv }

/-- The `n`-th group cohomology `H^n(G; A)` as an additive abelian group. -/
def GroupCohomology {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) : Type _ :=
  Quotient (cohomSetoid M n)

instance {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) :
    AddCommGroup (GroupCohomology M n) :=
  let addFn : GroupCohomology M n → GroupCohomology M n → GroupCohomology M n :=
    Quotient.lift₂ (fun x y => Quotient.mk (cohomSetoid M n) (x + y)) (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      cases n with
      | zero => exact congrArg₂ (· + ·) ha hb
      | succ m =>
          rcases ha with ⟨u, hu⟩
          rcases hb with ⟨v, hv⟩
          refine ⟨u + v, ?_⟩
          change (a₁.1 + b₁.1) - (a₂.1 + b₂.1) = coboundaryHom M m (u + v)
          rw [map_add, add_sub_add_comm]
          exact congrArg₂ (· + ·) hu hv)
  let zeroEl : GroupCohomology M n := Quotient.mk (cohomSetoid M n) 0
  let negFn : GroupCohomology M n → GroupCohomology M n :=
    Quotient.lift (fun x => Quotient.mk (cohomSetoid M n) (-x)) (by
      intro a₁ a₂ ha
      apply Quotient.sound
      cases n with
      | zero => exact congrArg Neg.neg ha
      | succ m =>
          rcases ha with ⟨u, hu⟩
          refine ⟨-u, ?_⟩
          change (-a₁.1) - (-a₂.1) = coboundaryHom M m (-u)
          rw [map_neg]
          calc (-a₁.1) - (-a₂.1) = -(a₁.1 - a₂.1) := by
                rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
            _ = -coboundaryHom M m u := congrArg Neg.neg hu)
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg (Quotient.mk _) (add_assoc a b c)
    zero_add := fun x => Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (zero_add a)
    add_zero := fun x => Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (add_zero a)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun x => Quotient.inductionOn x fun a =>
      congrArg (Quotient.mk _) (neg_add_cancel a)
    add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg (Quotient.mk _) (add_comm a b) }

/-- Degree-`k` chain group of the level-`n` section space `X_n` (Dold-Kan non-negative chain model). -/
def SpecChain (G A : Type*) (n k : ℕ) : Type _ :=
  Nat.rec (motive := fun _ => ℕ → Type _)
    (fun m => Cochain G A m)
    (fun _ ih m => match m with | 0 => PUnit | m' + 1 => ih m')
    k n

instance specChainAddCommGroup {G A : Type*} [AddCommGroup A] (n k : ℕ) :
    AddCommGroup (SpecChain G A n k) :=
  Nat.rec (motive := fun k => ∀ m, AddCommGroup (SpecChain G A m k))
    (fun _ => Pi.addCommGroup)
    (fun _ ih m => match m with
      | 0 =>
        let addFn : PUnit → PUnit → PUnit := fun _ _ => PUnit.unit
        let zeroEl : PUnit := PUnit.unit
        let negFn : PUnit → PUnit := fun _ => PUnit.unit
        { add := addFn
          zero := zeroEl
          neg := negFn
          add_assoc := fun _ _ _ => rfl
          zero_add := fun _ => rfl
          add_zero := fun _ => rfl
          nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
          zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
          neg_add_cancel := fun _ => rfl
          add_comm := fun _ _ => rfl }
      | m' + 1 => ih m')
    k n

/-- Boundary operator `∂_{k+1} : (X_n)_{k+1} →+ (X_n)_k` of the level-`n` section space `X_n`. -/
def specBoundaryHom {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) :
    ∀ (n k : ℕ), SpecChain G A n (k + 1) →+ SpecChain G A n k
  | 0, _ => 0
  | n + 1, 0 => coboundaryHom M n
  | n + 1, k + 1 => specBoundaryHom M n k

/-- `k`-cycles of the level-`n` section space `X_n`: `ker(d^n)` for `k = 0` (good truncation)
    and `ker(∂_k)` for `k > 0`. -/
def SpecCycle {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) : ℕ → Type _
  | 0 => Cocycle M n
  | k + 1 => { x : SpecChain G A n (k + 1) // specBoundaryHom M n k x = 0 }

instance specCycleAddCommGroup {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n : ℕ) :
    ∀ (k : ℕ), AddCommGroup (SpecCycle M n k)
  | 0 => inferInstanceAs (AddCommGroup (Cocycle M n))
  | k + 1 =>
      let addFn : SpecCycle M n (k + 1) → SpecCycle M n (k + 1) → SpecCycle M n (k + 1) :=
        fun x y => ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩
      let zeroEl : SpecCycle M n (k + 1) := ⟨0, map_zero (specBoundaryHom M n k)⟩
      let negFn : SpecCycle M n (k + 1) → SpecCycle M n (k + 1) :=
        fun x => ⟨-x.1, by rw [map_neg, x.2, neg_zero]⟩
      { add := addFn
        zero := zeroEl
        neg := negFn
        add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
        zero_add := fun x => Subtype.ext (zero_add x.1)
        add_zero := fun x => Subtype.ext (add_zero x.1)
        nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
        zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
        neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
        add_comm := fun x y => Subtype.ext (add_comm x.1 y.1) }

/-- Underlying chain element of a `SpecCycle`. -/
def specCycleVal {G A : Type*} [Group G] [AddCommGroup A] {M : GModule G A} {n : ℕ} :
    ∀ {k : ℕ}, SpecCycle M n k → SpecChain G A n k
  | 0, x => x.1
  | _ + 1, x => x.1

/-- Homology equivalence relation on `SpecCycle M n k` (`x - y ∈ im ∂_{k+1}`). -/
def specPiSetoid {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n k : ℕ) :
    Setoid (SpecCycle M n k) where
  r x y := ∃ z : SpecChain G A n (k + 1), specCycleVal x - specCycleVal y = specBoundaryHom M n k z
  iseqv :=
    { refl := fun x => ⟨0, by rw [sub_self, map_zero]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨-z, by rw [map_neg, ← hz, neg_sub]⟩
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨u + v, by rw [map_add, ← hu, ← hv, sub_add_sub_cancel]⟩ }

/-- The `k`-th homotopy group `π_k(X_n)` of the level-`n` section space `X_n`. -/
def SpectrumPi {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n k : ℕ) : Type _ :=
  Quotient (specPiSetoid M n k)

instance {G A : Type*} [Group G] [AddCommGroup A] (M : GModule G A) (n k : ℕ) :
    AddCommGroup (SpectrumPi M n k) :=
  let addFn : SpectrumPi M n k → SpectrumPi M n k → SpectrumPi M n k :=
    Quotient.lift₂ (fun x y => Quotient.mk (specPiSetoid M n k) (x + y)) (by
      intro a₁ b₁ a₂ b₂ ⟨u, hu⟩ ⟨v, hv⟩
      apply Quotient.sound
      refine ⟨u + v, ?_⟩
      rw [map_add, ← hu, ← hv]
      cases k with
      | zero => exact add_sub_add_comm a₁.1 b₁.1 a₂.1 b₂.1
      | succ _ => exact add_sub_add_comm a₁.1 b₁.1 a₂.1 b₂.1)
  let zeroEl : SpectrumPi M n k := Quotient.mk (specPiSetoid M n k) 0
  let negFn : SpectrumPi M n k → SpectrumPi M n k :=
    Quotient.lift (fun x => Quotient.mk (specPiSetoid M n k) (-x)) (by
      intro a₁ a₂ ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨-u, ?_⟩
      rw [map_neg, ← hu]
      cases k with
      | zero =>
          change (-a₁.1) - (-a₂.1) = -(a₁.1 - a₂.1)
          rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
      | succ _ =>
          change (-a₁.1) - (-a₂.1) = -(a₁.1 - a₂.1)
          rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm])
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg (Quotient.mk _) (add_assoc a b c)
    zero_add := fun x => Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (zero_add a)
    add_zero := fun x => Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (add_zero a)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun x => Quotient.inductionOn x fun a =>
      congrArg (Quotient.mk _) (neg_add_cancel a)
    add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
      congrArg (Quotient.mk _) (add_comm a b) }

-- ============================================================================
-- Part 3: Single-Loop-Space Analogue — G-Crossed Modules (Strict 2-Groups)
-- ============================================================================

/-- A `G`-equivariant crossed module `∂ : M → N` (the algebraic model of a connected
    2-type with `G`-action, whose loop space is a single loop space). -/
structure GCrossedModule (G M N : Type*) [Group G] [Group M] [Group N] where
  bdry : M →* N
  nAct : N → M → M
  one_nAct : ∀ m, nAct 1 m = m
  mul_nAct : ∀ n₁ n₂ m, nAct (n₁ * n₂) m = nAct n₁ (nAct n₂ m)
  nAct_mul : ∀ n m₁ m₂, nAct n (m₁ * m₂) = nAct n m₁ * nAct n m₂
  equivar : ∀ n m, bdry (nAct n m) = n * bdry m * n⁻¹
  peiffer : ∀ m₁ m₂, nAct (bdry m₁) m₂ = m₁ * m₂ * m₁⁻¹
  actM : GGroup G M
  actN : GGroup G N
  bdry_equiv : ∀ g m, bdry (actM.act g m) = actN.act g (bdry m)
  nAct_equiv : ∀ g n m, actM.act g (nAct n m) = nAct (actN.act g n) (actM.act g m)

/-- `H⁰(G; M → N) = (ker ∂)^G`. -/
abbrev CrossedH0 {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N) : Type _ :=
  { m : M // cm.bdry m = 1 ∧ ∀ g : G, cm.actM.act g m = m }

/-- `1`-cocycles `Z¹(G; M → N)` of a `G`-crossed module. -/
abbrev Crossed1Cocycle {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Type _ :=
  { p : N × (G → M) //
    (∀ g : G, cm.bdry (p.2 g) = p.1 * (cm.actN.act g p.1)⁻¹) ∧
    (∀ g h : G, p.2 (g * h) = p.2 g * cm.actM.act g (p.2 h)) }

/-- Product of two `1`-cocycles in `Z¹(G; M → N)`. -/
def crossed1Mul {G M N : Type*} [Group G] [Group M] [Group N] {cm : GCrossedModule G M N}
    (x y : Crossed1Cocycle cm) : Crossed1Cocycle cm :=
  ⟨(x.1.1 * y.1.1, fun g => x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g)),
    ⟨fun g => by
      rw [map_mul, cm.equivar, x.2.1 g, y.2.1 g, cm.actN.act_mul, mul_inv_rev]
      simp only [mul_assoc, inv_mul_cancel_left],
     fun g h => by
      dsimp only
      rw [x.2.2 g h, y.2.2 g h, cm.nAct_mul, cm.actM.act_mul, cm.nAct_equiv]
      have hcomm : cm.actM.act g (x.1.2 h) *
          cm.nAct (cm.actN.act (g * h) x.1.1) (y.1.2 g) =
          cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) * cm.actM.act g (x.1.2 h) := by
        have hp := cm.peiffer (cm.actM.act g (x.1.2 h))
          (cm.nAct (cm.actN.act (g * h) x.1.1) (y.1.2 g))
        rw [cm.bdry_equiv, x.2.1 h, cm.actN.act_mul, ← cm.mul_nAct] at hp
        have hinv : cm.actN.act g (cm.actN.act h x.1.1)⁻¹ =
            (cm.actN.act (g * h) x.1.1)⁻¹ := by
          rw [cm.actN.mul_act]
          have h1 : cm.actN.act g 1 = 1 := by
            have h0 := cm.actN.act_mul g 1 1
            rw [mul_one] at h0
            exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
          have hm := cm.actN.act_mul g (cm.actN.act h x.1.1) (cm.actN.act h x.1.1)⁻¹
          rw [mul_inv_cancel, h1] at hm
          exact mul_left_cancel (hm.symm.trans (mul_inv_cancel _).symm)
        rw [hinv, mul_assoc, inv_mul_cancel, mul_one] at hp
        calc cm.actM.act g (x.1.2 h) * cm.nAct (cm.actN.act (g * h) x.1.1) (y.1.2 g)
            = cm.actM.act g (x.1.2 h) * cm.nAct (cm.actN.act (g * h) x.1.1) (y.1.2 g) *
                (cm.actM.act g (x.1.2 h))⁻¹ * cm.actM.act g (x.1.2 h) := by
                  rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) * cm.actM.act g (x.1.2 h) := by
                  rw [← hp]
      rw [cm.actN.mul_act]
      calc x.1.2 g * cm.actM.act g (x.1.2 h) *
            (cm.nAct (cm.actN.act g (cm.actN.act h x.1.1)) (y.1.2 g) *
             cm.nAct (cm.actN.act g (cm.actN.act h x.1.1)) (cm.actM.act g (y.1.2 h)))
          = x.1.2 g * (cm.actM.act g (x.1.2 h) *
              cm.nAct (cm.actN.act (g * h) x.1.1) (y.1.2 g)) *
              cm.nAct (cm.actN.act g (cm.actN.act h x.1.1)) (cm.actM.act g (y.1.2 h)) := by
                rw [cm.actN.mul_act]; simp only [mul_assoc]
        _ = x.1.2 g * (cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) * cm.actM.act g (x.1.2 h)) *
              cm.nAct (cm.actN.act g (cm.actN.act h x.1.1)) (cm.actM.act g (y.1.2 h)) := by
                rw [hcomm]
        _ = x.1.2 g * cm.nAct (cm.actN.act g x.1.1) (y.1.2 g) *
              (cm.actM.act g (x.1.2 h) *
               cm.nAct (cm.actN.act g (cm.actN.act h x.1.1)) (cm.actM.act g (y.1.2 h))) := by
                simp only [mul_assoc]⟩⟩

/-- Coboundary equivalence on `Z¹(G; M → N)` generated by `m ∈ M`. -/
def Crossed1Rel {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)
    (x y : Crossed1Cocycle cm) : Prop :=
  ∃ m : M,
    x.1.1 = cm.bdry m * y.1.1 ∧
    ∀ g : G, x.1.2 g = m * (cm.actM.act g m)⁻¹ * cm.nAct (cm.actN.act g (cm.bdry m)) (y.1.2 g)

/-- Dedecker-Breen `2`-cocycle condition for `(f : G → N, c : G → G → M)`. -/
def IsCrossed2Cocycle {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)
    (f : G → N) (c : G → G → M) : Prop :=
  (∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) ∧
  (∀ g h k : G, cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k) = c g h * c (g * h) k)

/-- `2`-cocycles `Z²(G; M → N)`. -/
abbrev Crossed2Cocycle {G M N : Type*} [Group G] [Group M] [Group N]
    (cm : GCrossedModule G M N) : Type _ :=
  { p : (G → N) × (G → G → M) // IsCrossed2Cocycle cm p.1 p.2 }

/-- Coboundary equivalence on `Z²(G; M → N)`. -/
def Crossed2Rel {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)
    (x y : Crossed2Cocycle cm) : Prop :=
  ∃ u : G → M,
    (∀ g : G, y.1.1 g = cm.bdry (u g) * x.1.1 g) ∧
    (∀ g h : G, y.1.2 g h = u g * cm.nAct (x.1.1 g) (cm.actM.act g (u h)) * x.1.2 g h * (u (g * h))⁻¹)

/-- Additive wrapper for `ker ∂` (used as coefficients of the `H³` obstruction). -/
structure KerBdryAdd {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N) where
  val : M
  mem : cm.bdry val = 1

/-- Additive abelian group structure on `ker ∂` (commutativity follows from the Peiffer identity). -/
instance {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N) :
    AddCommGroup (KerBdryAdd cm) :=
  let addFn : KerBdryAdd cm → KerBdryAdd cm → KerBdryAdd cm :=
    fun x y => ⟨x.1 * y.1, by rw [map_mul, x.2, y.2, mul_one]⟩
  let zeroEl : KerBdryAdd cm := ⟨1, map_one cm.bdry⟩
  let negFn : KerBdryAdd cm → KerBdryAdd cm :=
    fun x => ⟨x.1⁻¹, by rw [map_inv, x.2, inv_one]⟩
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun x y z => by
      cases x; cases y; cases z
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr (mul_assoc _ _ _)
    zero_add := fun x => by
      cases x
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr (one_mul _)
    add_zero := fun x => by
      cases x
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr (mul_one _)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    neg_add_cancel := fun x => by
      cases x
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr (inv_mul_cancel _)
    add_comm := fun x y => by
      cases x with | mk xv xm =>
      cases y with | mk yv ym =>
      have hcomm : xv * yv = yv * xv := by
        have hp := cm.peiffer xv yv
        rw [xm, cm.one_nAct] at hp
        calc xv * yv = xv * yv * xv⁻¹ * xv := by rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = yv * xv := by rw [← hp]
      exact (KerBdryAdd.mk.injEq _ _ _ _).mpr hcomm }

/-- Twisted `G`-module structure on `ker ∂` induced by a `1`-cochain `f : G → N`
    with boundary lift `c : G → G → M`. -/
def twistedKerGModule {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)
    (f : G → N) (c : G → G → M)
    (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) :
    GModule G (KerBdryAdd cm) where
  smul g a := ⟨cm.nAct (f g) (cm.actM.act g a.1), by
    rw [cm.equivar, cm.bdry_equiv, a.2]
    have h1 : cm.actN.act g 1 = 1 := by
      have h0 := cm.actN.act_mul g 1 1
      rw [mul_one] at h0
      exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
    rw [h1, mul_one, mul_inv_cancel]⟩
  one_smul a := by
    cases a with | mk av am =>
    have h1 := hlift 1 1
    rw [mul_one, cm.actN.one_act] at h1
    have hf1 : f 1 = cm.bdry (c 1 1) := mul_right_cancel (b := f 1) h1.symm
    have hval : cm.nAct (f 1) (cm.actM.act 1 av) = av := by
      rw [hf1, cm.actM.one_act, cm.peiffer]
      have hcomm : c 1 1 * av = av * c 1 1 := by
        have hp := cm.peiffer av (c 1 1)
        rw [am, cm.one_nAct] at hp
        calc c 1 1 * av = av * c 1 1 * av⁻¹ * av := by rw [← hp]
          _ = av * c 1 1 := by rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    exact (KerBdryAdd.mk.injEq _ _ _ _).mpr hval
  mul_smul g h a := by
    cases a with | mk av am =>
    have hval : cm.nAct (f (g * h)) (cm.actM.act (g * h) av) =
        cm.nAct (f g) (cm.actM.act g (cm.nAct (f h) (cm.actM.act h av))) := by
      rw [cm.actM.mul_act, cm.nAct_equiv, ← cm.mul_nAct, ← hlift g h, cm.mul_nAct, cm.peiffer]
      have hmem : cm.bdry (cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av))) = 1 := by
        rw [cm.equivar, cm.bdry_equiv, cm.bdry_equiv, am]
        have h1h : cm.actN.act h 1 = 1 := by
          have h0 := cm.actN.act_mul h 1 1
          rw [mul_one] at h0
          exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
        have h1g : cm.actN.act g 1 = 1 := by
          have h0 := cm.actN.act_mul g 1 1
          rw [mul_one] at h0
          exact mul_left_cancel (h0.symm.trans (mul_one _).symm)
        rw [h1h, h1g, mul_one, mul_inv_cancel]
      have hcomm : c g h * cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)) =
          cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)) * c g h := by
        have hp := cm.peiffer (cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av))) (c g h)
        rw [hmem, cm.one_nAct] at hp
        calc c g h * cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av))
            = cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)) * c g h *
                (cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)))⁻¹ *
                cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)) := by rw [← hp]
          _ = cm.nAct (f (g * h)) (cm.actM.act g (cm.actM.act h av)) * c g h := by
              rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    exact (KerBdryAdd.mk.injEq _ _ _ _).mpr hval
  smul_add g a b := by
    cases a; cases b
    exact (KerBdryAdd.mk.injEq _ _ _ _).mpr (by
      change cm.nAct (f g) (cm.actM.act g (_ * _)) =
        cm.nAct (f g) (cm.actM.act g _) * cm.nAct (f g) (cm.actM.act g _)
      rw [cm.actM.act_mul, cm.nAct_mul])

/-- The 3-cochain obstruction `o_{f, c} ∈ C³(G; (ker ∂)_f)` measuring failure of `(f, c)`
    to be a Dedecker-Breen 2-cocycle. -/
def obstruction3 {G M N : Type*} [Group G] [Group M] [Group N] (cm : GCrossedModule G M N)
    (f : G → N) (c : G → G → M)
    (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)) :
    Cochain G (KerBdryAdd cm) 3 :=
  fun tup =>
    let g := tup ⟨0, by decide⟩
    let h := tup ⟨1, by decide⟩
    let k := tup ⟨2, by decide⟩
    ⟨cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k) * (c (g * h) k)⁻¹ * (c g h)⁻¹, by
      have h1 : cm.bdry (cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k)) * f (g * h * k) =
          cm.bdry (c g h * c (g * h) k) * f (g * h * k) := by
        calc cm.bdry (cm.nAct (f g) (cm.actM.act g (c h k)) * c g (h * k)) * f (g * h * k)
            = f g * cm.actN.act g (cm.bdry (c h k)) * (f g)⁻¹ * (cm.bdry (c g (h * k)) * f (g * (h * k))) := by
                rw [map_mul, cm.equivar, cm.bdry_equiv, mul_assoc g h k, mul_assoc]
          _ = f g * cm.actN.act g (cm.bdry (c h k)) * (f g)⁻¹ * (f g * cm.actN.act g (f (h * k))) := by
                rw [hlift g (h * k)]
          _ = f g * cm.actN.act g (cm.bdry (c h k) * f (h * k)) := by
                rw [cm.actN.act_mul]
                simp only [mul_assoc, inv_mul_cancel_left]
          _ = f g * cm.actN.act g (f h * cm.actN.act h (f k)) := by rw [hlift h k]
          _ = f g * cm.actN.act g (f h) * cm.actN.act (g * h) (f k) := by
                rw [cm.actN.act_mul, cm.actN.mul_act, mul_assoc]
          _ = cm.bdry (c g h) * (f (g * h) * cm.actN.act (g * h) (f k)) := by
                rw [← hlift g h, mul_assoc]
          _ = cm.bdry (c g h) * (cm.bdry (c (g * h) k) * f (g * h * k)) := by
                rw [← hlift (g * h) k]
          _ = cm.bdry (c g h * c (g * h) k) * f (g * h * k) := by
                rw [map_mul, ← mul_assoc]
      have h2 := mul_right_cancel h1
      rw [map_mul, map_mul, map_inv, map_inv, h2, map_mul]
      calc cm.bdry (c g h) * cm.bdry (c (g * h) k) * (cm.bdry (c (g * h) k))⁻¹ * (cm.bdry (c g h))⁻¹
          = cm.bdry (c g h) * (cm.bdry (c (g * h) k) * (cm.bdry (c (g * h) k))⁻¹) * (cm.bdry (c g h))⁻¹ := by
              rw [mul_assoc (cm.bdry (c g h))]
        _ = 1 := by rw [mul_inv_cancel, mul_one, mul_inv_cancel]⟩

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete resolution of MathOverflow 365501:
    1. Section groupoid `Sect(E → G)` realizes `H⁰` as `π₁` (groups) and `H¹` as `π₀`
       (pointed sets).
    2. For any abelian `G`-module `A`, the bar coboundary satisfies `d ∘ d = 0`, and
       the section `Ω`-spectrum `{X_n}_{n ∈ ℕ}` satisfies `π_{k+1}(X_{n+1}) ≃+ π_k(X_n)`
       for all `n, k` and `π_{n-i}(X_n) ≃+ H^i(G; A)` for all `i ≤ n`.
    3. For any `G`-crossed module `∂ : M → N` (single-loop-space analogue):
       - `H⁰(G; M → N)` is an abelian group;
       - `Z¹(G; M → N) / Crossed1Rel` is a well-defined quotient group specializing to
         `N^G` (when `M` is trivial) and `H¹(G; M)` (when `N` is trivial);
       - `Crossed2Rel` is an equivalence relation making `H²(G; M → N)` a pointed set;
       - the 3-cochain obstruction `o_{f, c}` is a 3-cocycle whose cohomology class in
         `H³(G; (ker ∂)_f)` vanishes iff `f` admits a Dedecker-Breen 2-cocycle lift. -/
theorem main :
    -- Part 1: Section groupoid of a group extension 1 → Ker p → E → G → 1
    (∀ (E G : Type) [Group E] [Group G] (p : E →* G) (s₀ : SectionObj p),
      Nonempty (SectionAut s₀ ≃* NonAbelianH0 (sectionGGroup s₀)) ∧
      ∃ e : SectionPi0 p ≃ NonAbelianH1 (sectionGGroup s₀),
        e (Quotient.mk (sectionPi0Setoid p) s₀) = nonAbelianH1Base (sectionGGroup s₀)) ∧
    -- Part 2: Non-connective Ω-spectrum for all i ∈ ℕ (abelian G-module A)
    (∀ (G A : Type) [Group G] [AddCommGroup A] (M : GModule G A),
      (∀ (n : ℕ) (f : Cochain G A n), coboundary M (coboundary M f) = 0) ∧
      (∀ (n k : ℕ), Nonempty (SpectrumPi M (n + 1) (k + 1) ≃+ SpectrumPi M n k)) ∧
      (∀ (n i : ℕ), i ≤ n → Nonempty (SpectrumPi M n (n - i) ≃+ GroupCohomology M i))) ∧
    -- Part 3: Single-loop-space analogue via G-crossed modules ∂ : M → N
    (∀ (G M N : Type) [Group G] [Group M] [Group N] (cm : GCrossedModule G M N),
      -- (3a) H⁰ is an abelian group
      (∃ inst : CommGroup (CrossedH0 cm),
        ∀ x y : CrossedH0 cm, (@HMul.hMul _ _ _ (@instHMul _ inst.toMul) x y).1 = x.1 * y.1) ∧
      -- (3b) Crossed1Rel is an equivalence relation and the quotient H¹ carries a group structure
      (∃ (eqv1 : Equivalence (Crossed1Rel cm))
         (inst1 : Group (Quotient (Setoid.mk (Crossed1Rel cm) eqv1))),
        (∀ x y : Crossed1Cocycle cm,
          @HMul.hMul _ _ _ (@instHMul _ inst1.toMul)
            (Quotient.mk (Setoid.mk (Crossed1Rel cm) eqv1) x)
            (Quotient.mk (Setoid.mk (Crossed1Rel cm) eqv1) y) =
          Quotient.mk (Setoid.mk (Crossed1Rel cm) eqv1) (crossed1Mul x y)) ∧
        (Subsingleton M →
          Nonempty (@MulEquiv (Quotient (Setoid.mk (Crossed1Rel cm) eqv1)) (NonAbelianH0 cm.actN)
            inst1.toMul inferInstance)) ∧
        (Subsingleton N →
          Nonempty (Quotient (Setoid.mk (Crossed1Rel cm) eqv1) ≃ NonAbelianH1 cm.actM))) ∧
      -- (3c) Crossed2Rel is an equivalence relation and H² is a pointed set
      (Equivalence (Crossed2Rel cm) ∧ Nonempty (Crossed2Cocycle cm)) ∧
      -- (3d) H³ obstruction: o_{f, c} is a 3-cocycle and vanishes in H³ iff f lifts to a 2-cocycle
      (∀ (f : G → N) (c : G → G → M)
         (hlift : ∀ g h : G, cm.bdry (c g h) * f (g * h) = f g * cm.actN.act g (f h)),
        let T := twistedKerGModule cm f c hlift
        coboundary T (obstruction3 cm f c hlift) = 0 ∧
        ((∃ c' : G → G → M, IsCrossed2Cocycle cm f c') ↔
          ∃ a : Cochain G (KerBdryAdd cm) 2, obstruction3 cm f c hlift = coboundary T a))) := by
  sorry

end OMA.S_mo_365501
