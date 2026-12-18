import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_345712

/-- A contextual category (Cartmell / Voevodsky / Kapulkin-Lumsdaine Appendix B)
with graded objects Obj n, father map ft : Obj (n+1) → Obj n, canonical projections
proj X : X → ft X, and canonical pullbacks along any morphism into ft X. -/
structure CtxCat where
  Obj : Nat → Type 1
  Hom : ∀ {m n : Nat}, Obj m → Obj n → Type 0
  id : ∀ {n : Nat} (X : Obj n), Hom X X
  comp : ∀ {k m n : Nat} {X : Obj k} {Y : Obj m} {Z : Obj n},
    Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {m n : Nat} {X : Obj m} {Y : Obj n} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {m n : Nat} {X : Obj m} {Y : Obj n} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {j k m n : Nat} {W : Obj j} {X : Obj k} {Y : Obj m} {Z : Obj n}
    (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  ft : ∀ {n : Nat}, Obj (n + 1) → Obj n
  proj : ∀ {n : Nat} (X : Obj (n + 1)), Hom X (ft X)
  pullObj : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)},
    Hom Δ (ft X) → Obj (m + 1)
  ft_pullObj : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)} (f : Hom Δ (ft X)),
    ft (pullObj f) = Δ
  pullProj : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)} (f : Hom Δ (ft X)),
    Hom (pullObj f) Δ
  pullProj_eq : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)} (f : Hom Δ (ft X)),
    pullProj f = Eq.rec (motive := fun Y _ => Hom (pullObj f) Y) (proj (pullObj f)) (ft_pullObj f)
  pullHom : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)} (f : Hom Δ (ft X)),
    Hom (pullObj f) X
  pull_comm : ∀ {m n : Nat} {Δ : Obj m} {X : Obj (n + 1)} (f : Hom Δ (ft X)),
    comp f (pullProj f) = comp (proj X) (pullHom f)
  pullLift : ∀ {k m n : Nat} {Θ : Obj k} {Δ : Obj m} {X : Obj (n + 1)}
    (f : Hom Δ (ft X)) (u : Hom Θ Δ) (v : Hom Θ X),
    comp f u = comp (proj X) v → Hom Θ (pullObj f)
  pullLift_proj : ∀ {k m n : Nat} {Θ : Obj k} {Δ : Obj m} {X : Obj (n + 1)}
    (f : Hom Δ (ft X)) (u : Hom Θ Δ) (v : Hom Θ X)
    (h : comp f u = comp (proj X) v),
    comp (pullProj f) (pullLift f u v h) = u
  pullLift_hom : ∀ {k m n : Nat} {Θ : Obj k} {Δ : Obj m} {X : Obj (n + 1)}
    (f : Hom Δ (ft X)) (u : Hom Θ Δ) (v : Hom Θ X)
    (h : comp f u = comp (proj X) v),
    comp (pullHom f) (pullLift f u v h) = v
  pullLift_uniq : ∀ {k m n : Nat} {Θ : Obj k} {Δ : Obj m} {X : Obj (n + 1)}
    (f : Hom Δ (ft X)) (u : Hom Θ Δ) (v : Hom Θ X)
    (h : comp f u = comp (proj X) v) (w : Hom Θ (pullObj f)),
    comp (pullProj f) w = u → comp (pullHom f) w = v → w = pullLift f u v h

/-- Self-pullback (Γ, A, p_A^* A) ∈ Obj (n+2) of X = (Γ, A) ∈ Obj (n+1) along p_A. -/
def CtxCat.selfPull (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) : C.Obj (n + 2) :=
  C.pullObj (C.proj X)

/-- First projection p_{p_A^* A} : (Γ, A, p_A^* A) → (Γ, A). -/
def CtxCat.fstProj (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.Hom (C.selfPull X) X :=
  C.pullProj (C.proj X)

/-- Second projection q(p_A, A) : (Γ, A, p_A^* A) → (Γ, A). -/
def CtxCat.sndProj (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.Hom (C.selfPull X) X :=
  C.pullHom (C.proj X)

/-- Canonical diagonal morphism δ_A : (Γ, A) → (Γ, A, p_A^* A). -/
def CtxCat.diag (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.Hom X (C.selfPull X) :=
  C.pullLift (C.proj X) (C.id X) (C.id X) rfl

/-- Canonical twist morphism τ_A : (Γ, A, p_A^* A) → (Γ, A, p_A^* A) swapping coordinates. -/
def CtxCat.twist (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.Hom (C.selfPull X) (C.selfPull X) :=
  C.pullLift (C.proj X) (C.sndProj X) (C.fstProj X) (C.pull_comm (C.proj X)).symm

/-- Formation and reflexivity data for an identity type over X = (Γ, A) ∈ Obj (n+1),
consisting of (Γ, A, p_A^* A, Id_A) ∈ Obj (n+3), projection p_{Id_A}, and refl_A. -/
structure IdTypeForm (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) where
  idObj : C.Obj (n + 3)
  ft_idObj : C.ft idObj = C.selfPull X
  idProj : C.Hom idObj (C.selfPull X)
  refl : C.Hom X idObj

/-- Bullet (2) condition: refl_A is a section of the composite p_{p_A^* A} ∘ p_{Id_A}. -/
def ReflIsCompositeSection {C : CtxCat} {n : Nat} {X : C.Obj (n + 1)}
    (I : IdTypeForm C X) : Prop :=
  C.comp (C.comp (C.fstProj X) I.idProj) I.refl = C.id X

/-- Second-coordinate section condition: refl_A is a section of q(p_A, A) ∘ p_{Id_A}. -/
def ReflIsSecondSection {C : CtxCat} {n : Nat} {X : C.Obj (n + 1)}
    (I : IdTypeForm C X) : Prop :=
  C.comp (C.comp (C.sndProj X) I.idProj) I.refl = C.id X

/-- Diagonal factorization condition: p_{Id_A} ∘ refl_A = δ_A. -/
def ReflFactorsDiag {C : CtxCat} {n : Nat} {X : C.Obj (n + 1)}
    (I : IdTypeForm C X) : Prop :=
  C.comp I.idProj I.refl = C.diag X

/-- Bullet (3) of Definition B.1.3: the J-eliminator for every dependent type
B ∈ Obj (n+4) over idObj (with projection p_B : B → idObj) and d : X → B
satisfying p_B ∘ d = refl_A. -/
def HasJElim (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)} (I : IdTypeForm C X) : Prop :=
  ∀ (B : C.Obj (n + 4)) (hft : C.ft B = I.idObj) (d : C.Hom X B),
    C.comp (hft ▸ C.proj B) d = I.refl →
    ∃ j : C.Hom I.idObj B,
      C.comp (hft ▸ C.proj B) j = C.id I.idObj ∧
      C.comp j I.refl = d

/-- Awodey-Warren left lifting property (LLP) of refl_A against all display projections
p_E : E → ft E (for any E ∈ Obj (m+1) and any commuting square over ft E). -/
def HasLLPAgainstDisplay (C : CtxCat) {n : Nat} {X : C.Obj (n + 1)}
    (I : IdTypeForm C X) : Prop :=
  ∀ {m : Nat} (E : C.Obj (m + 1)) (u : C.Hom I.idObj (C.ft E)) (d : C.Hom X E),
    C.comp (C.proj E) d = C.comp u I.refl →
    ∃ l : C.Hom I.idObj E,
      C.comp (C.proj E) l = u ∧
      C.comp l I.refl = d

/-- Existence of a symmetry morphism symm : Id_A → Id_A swapping endpoints and fixing refl_A. -/
def HasSymmetry {C : CtxCat} {n : Nat} {X : C.Obj (n + 1)}
    (I : IdTypeForm C X) : Prop :=
  ∃ symm : C.Hom I.idObj I.idObj,
    C.comp I.idProj symm = C.comp (C.twist X) I.idProj ∧
    C.comp symm I.refl = I.refl

/-- Telescopes of dependent types in Type 0, yielding the standard contextual category SetCtxCat. -/
def Tel (n : Nat) : Σ (O : Type 1), (O → Type 0) :=
  Nat.rec (motive := fun _ => Σ (O : Type 1), (O → Type 0))
    ⟨PUnit, fun _ => PUnit⟩
    (fun _ prev => ⟨Σ Γ : prev.1, (prev.2 Γ → Type 0), fun ⟨Γ, A⟩ => Σ γ : prev.2 Γ, A γ⟩)
    n

/-- Objects of length n in SetCtxCat. -/
abbrev TelObj (n : Nat) : Type 1 := (Tel n).1

/-- Semantic evaluation of a telescope context as a Type 0. -/
abbrev TelEval {n : Nat} (Γ : TelObj n) : Type 0 := (Tel n).2 Γ

/-- The standard contextual category of dependent types in Type 0. -/
def SetCtxCat : CtxCat where
  Obj := TelObj
  Hom Γ Δ := TelEval Γ → TelEval Δ
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  ft X := X.1
  proj _ x := x.1
  pullObj {m _} {Δ} {X} f := ⟨Δ, fun δ => X.2 (f δ)⟩
  ft_pullObj _ := rfl
  pullProj _ x := x.1
  pullProj_eq _ := rfl
  pullHom f x := ⟨f x.1, x.2⟩
  pull_comm _ := rfl
  pullLift {k m n} {Θ} {Δ} {X} f u v h θ := ⟨u θ, Eq.rec (motive := fun γ _ => X.2 γ) (v θ).2 (congrFun h θ).symm⟩
  pullLift_proj _ _ _ _ := rfl
  pullLift_hom {k m n} {Θ} {Δ} {X} f u v h := by
    funext θ
    have hrec : ∀ {γ : TelEval X.1} (p : Σ a, X.2 a) (e : p.1 = γ),
        Sigma.mk γ (Eq.rec (motive := fun a _ => X.2 a) p.2 e) = p := by
      intro γ p e
      cases p with | mk a b => cases e; rfl
    exact hrec (v θ) (congrFun h θ).symm
  pullLift_uniq {k m n} {Θ} {Δ} {X} f u v h w hproj hhom := by
    funext θ
    have h1 : (w θ).1 = u θ := congrFun hproj θ
    have h2 : Sigma.mk (f (w θ).1) (w θ).2 = v θ := congrFun hhom θ
    have hrec : ∀ {a : TelEval Δ} (b : X.2 (f a)) (p : Σ c, X.2 c) (e : p.1 = f a),
        Sigma.mk (f a) b = p → b = Eq.rec (motive := fun c _ => X.2 c) p.2 e := by
      intro a b p e hp
      cases hp
      rfl
    cases hw : w θ with
    | mk w1 w2 =>
      rw [hw] at h1 h2
      dsimp at h1 h2
      subst h1
      exact congrArg (Sigma.mk (u θ)) (hrec w2 (v θ) (congrFun h θ).symm h2)

/-- Canonical Martin-Lof identity type in SetCtxCat over any X = (Γ, A). -/
def stdIdType {n : Nat} (X : SetCtxCat.Obj (n + 1)) : IdTypeForm SetCtxCat X where
  idObj := ⟨SetCtxCat.selfPull X, fun ⟨⟨_, a⟩, b⟩ => PLift (a = b)⟩
  ft_idObj := rfl
  idProj x := x.1
  refl x := ⟨⟨x, x.2⟩, ⟨rfl⟩⟩

/-- Concrete object (empty, Bool) ∈ SetCtxCat.Obj 1. -/
def boolObj : SetCtxCat.Obj 1 := ⟨PUnit.unit, fun _ => Bool⟩

/-- Contrast witness 1: twisted relation (Bool.not a = b) with refl a = (a, not a, rfl).
Satisfies ReflIsCompositeSection and HasJElim, yet violates ReflFactorsDiag. -/
def twistedIdForm : IdTypeForm SetCtxCat boolObj where
  idObj := ⟨SetCtxCat.selfPull boolObj, fun ⟨⟨_, a⟩, b⟩ => PLift (Bool.not a = b)⟩
  ft_idObj := rfl
  idProj x := x.1
  refl x := ⟨⟨x, Bool.not x.2⟩, ⟨rfl⟩⟩

/-- Contrast witness 2: indiscrete relation PUnit with refl a = (a, a, ()).
Satisfies ReflFactorsDiag, yet violates HasJElim. -/
def trivIdForm : IdTypeForm SetCtxCat boolObj where
  idObj := ⟨SetCtxCat.selfPull boolObj, fun _ => PUnit⟩
  ft_idObj := rfl
  idProj x := x.1
  refl x := ⟨⟨x, x.2⟩, PUnit.unit⟩

/-- Main theorem for mo-345712 (Categorical semantics of the identity type, Def B.1.3):
(1a) Diagonal factorization p_{Id_A} ∘ refl_A = δ_A holds iff refl_A is simultaneously a
     section of both p_{p_A^* A} ∘ p_{Id_A} (Def B.1.3 bullet 2) and q(p_A, A) ∘ p_{Id_A};
(1b) The J-eliminator (Def B.1.3 bullet 3) is equivalent to the Awodey-Warren left lifting
     property (LLP) of refl_A against all display projections;
(1c) Any Def B.1.3 identity type (diagonal factorization + J-eliminator, with idProj = proj idObj)
     admits a symmetry morphism swapping endpoints and preserving refl_A;
(2a) Positive witness: SetCtxCat with stdIdType satisfies both ReflFactorsDiag and HasJElim
     for every object X at every context length n;
(2b) Contrast witness 1: twistedIdForm on Bool satisfies ReflIsCompositeSection AND HasJElim
     yet strictly violates ReflFactorsDiag;
(2c) Contrast witness 2: trivIdForm on Bool satisfies ReflFactorsDiag yet strictly violates
     HasJElim. -/
theorem main :
    -- (1a) Equivalence of diagonal factorization with the two projection-section laws
    (∀ (C : CtxCat) (n : Nat) (X : C.Obj (n + 1)) (I : IdTypeForm C X),
      ReflFactorsDiag I ↔ (ReflIsCompositeSection I ∧ ReflIsSecondSection I)) ∧
    -- (1b) Equivalence of Def B.1.3 J-eliminator with Awodey-Warren LLP against display maps
    (∀ (C : CtxCat) (n : Nat) (X : C.Obj (n + 1)) (I : IdTypeForm C X),
      HasJElim C I ↔ HasLLPAgainstDisplay C I) ∧
    -- (1c) Symmetry morphism derived from diagonal factorization + J-eliminator
    (∀ (C : CtxCat) (n : Nat) (X : C.Obj (n + 1)) (I : IdTypeForm C X),
      I.idProj = (I.ft_idObj ▸ C.proj I.idObj) →
      ReflFactorsDiag I → HasJElim C I → HasSymmetry I) ∧
    -- (2a) Positive witness: standard type-theoretic model satisfies full Def B.1.3
    (∀ (n : Nat) (X : SetCtxCat.Obj (n + 1)),
      ReflFactorsDiag (stdIdType X) ∧ HasJElim SetCtxCat (stdIdType X)) ∧
    -- (2b) Contrast witness 1: section of p_{p*A} ∘ p_{Id_A} + J-elim does NOT imply diagonal
    (ReflIsCompositeSection twistedIdForm ∧
      HasJElim SetCtxCat twistedIdForm ∧
      ¬ ReflFactorsDiag twistedIdForm) ∧
    -- (2c) Contrast witness 2: diagonal factorization alone does NOT imply J-eliminator
    (ReflFactorsDiag trivIdForm ∧
      ¬ HasJElim SetCtxCat trivIdForm) := by
  sorry

end OMA.S_mo_345712
