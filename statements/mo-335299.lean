import Mathlib

open CategoryTheory Limits Abelian AlgebraicGeometry Opposite
noncomputable section
namespace OMA.S_mo_335299
namespace GlobalDepth

variable {Z X : Scheme.{0}}

/-- Sections of the defining ideal on an open. -/
def ideal (i : Z ⟶ X) (U : X.Opens) : Ideal Γ(X, U) :=
  RingHom.ker (i.app U).hom

/-- Sheafifying these sectionwise powers gives the ideal sheaf powers. -/
def powSub (i : Z ⟶ X) (n : ℕ) :
    (PresheafOfModules.unit X.ringCatSheaf.obj).Submodule where
  obj U := ideal i U.unop ^ (n+1)
  map {U V} f := by
    change ideal i U.unop ^ (n+1) ≤
      (ideal i V.unop ^ (n+1)).comap (X.presheaf.map f).hom
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    apply pow_le_pow_left'
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change (i.app U.unop) x = 0 at hx
    change (i.app V.unop) (X.presheaf.map f x) = 0
    rw [← CommRingCat.comp_apply, i.naturality, CommRingCat.comp_apply, hx, map_zero]

abbrev Mod (X : Scheme.{0}) := SheafOfModules.{0} X.ringCatSheaf

def inc (i : Z ⟶ X) (n : ℕ) :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (powSub i n).ι

/-- The quotient O_X / J^(n+1) in sheaves of modules. -/
def Q (i : Z ⟶ X) (n : ℕ) : Mod X := cokernel (inc i n)

def transition (i : Z ⟶ X) (n : ℕ) : Q i (n+1) ⟶ Q i n :=
  cokernel.desc (inc i (n+1)) (cokernel.π (inc i n)) (by
    have decreasing : powSub i (n+1) ≤ powSub i n :=
      fun _ => Ideal.pow_le_pow_right (Nat.le_succ _)
    have h : inc i (n+1) =
        (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
        (PresheafOfModules.Submodule.homOfLE decreasing) ≫ inc i n := by
      unfold inc
      rw [← Functor.map_comp, PresheafOfModules.Submodule.homOfLE_ι]
    erw [h, Category.assoc, cokernel.condition, comp_zero])

abbrev layer (i : Z ⟶ X) (n : ℕ) := kernel (transition i n)

local instance extInst (X : Scheme.{0}) : HasExt.{1} (Mod X) := HasExt.standard _

def diagram (i : Z ⟶ X) (F : Mod X) (d : ℕ) : ℕ ⥤ AddCommGrpCat.{1} :=
  Functor.ofSequence (X := fun n => AddCommGrpCat.of (Ext.{1} (Q i n) F d))
    (fun n => AddCommGrpCat.ofHom ((Ext.mk₀ (transition i n)).precomp F (zero_add d)))

/-- Global cohomology with support, in the direct limit presentation for
Noetherian schemes and quasi-coherent coefficients. -/
def H (i : Z ⟶ X) (F : Mod X) (d : ℕ) : AddCommGrpCat.{1} :=
  colimit (diagram i F d)

def first (P : ℕ → Prop) : ℕ∞ := ⨅ d : ℕ, ⨅ _ : P d, (d : ℕ∞)

def e (i : Z ⟶ X) (F : Mod X) := first fun d => Nontrivial (Ext.{1} (Q i 0) F d)
def h (i : Z ⟶ X) (F : Mod X) := first fun d => Nontrivial (H i F d)
def l (i : Z ⟶ X) (F : Mod X) :=
  first fun d => ∃ n, Nontrivial (Ext.{1} (layer i n) F d)

/-- Objects built from A by finite extensions, direct summands and
cokernels of monomorphisms. -/
inductive Built (A : Mod X) : Mod X → Prop
  | base : Built A A
  | summand {B C : Mod X} (s : B ⟶ C) (r : C ⟶ B) :
      s ≫ r = 𝟙 B → Built A C → Built A B
  | extension (S : ShortComplex (Mod X)) :
      S.ShortExact → Built A S.X₁ → Built A S.X₃ → Built A S.X₂
  | quotient (S : ShortComplex (Mod X)) :
      S.ShortExact → Built A S.X₁ → Built A S.X₂ → Built A S.X₃

end GlobalDepth
open GlobalDepth

theorem main : ∀ {Z X : Scheme.{0}} [IsNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    (F : GlobalDepth.Mod X) [SheafOfModules.IsQuasicoherent F],
    (min (e i F) (l i F) = min (h i F) (l i F)) ∧
    (min (h i F) (l i F + 1) ≤ e i F) ∧
    (e i F ≤ l i F → e i F = h i F) ∧
    ((∀ n, Built (Q i 0) (layer i n)) → e i F = h i F) := by sorry

end OMA.S_mo_335299
