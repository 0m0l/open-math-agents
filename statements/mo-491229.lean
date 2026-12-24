import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Satisfiability

/-!
# On an invariant of $\aleph_0$-categorical theories

Source: https://mathoverflow.net/questions/491229

For an `ℵ₀`-categorical first-order theory `T` (complete, in a countable language) with countably
infinite model `M ⊨ T`, let `Φ` be the collection of tuples `φs` of parameter-free formulas such
that `(M; φs^M)` has the same definable relations as `M`, let `d_{φs}` be the extended
shortest-path metric of the associated Gaifman graph on `M`, and let `G(T) : ℕ∞` be the supremum
over `φs ∈ Φ` of the extended diameter of `(M, d_{φs})`. Following the author's clarification on
the source page, interpretations and interdefinability are parameter-free. The problem asks
whether there exists an `ℵ₀`-categorical theory `T` with `1 < G(T) < ⊤` that does not interpret
any `ℵ₀`-categorical theory with a strictly smaller value of `G`.
-/

namespace OMA.S_mo_491229

open FirstOrder Language

/-- A theory `T` in a countable language `L` is `ℵ₀`-categorical if it is complete, has a
countably infinite model, and any two countably infinite models of `T` are isomorphic. -/
def IsAleph0Categorical {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  L.card ≤ Cardinal.aleph0 ∧
    T.IsComplete ∧
    (∃ (M : Type) (_ : L.Structure M), M ⊨ T ∧ Cardinal.mk M = Cardinal.aleph0) ∧
    ∀ (M N : Type) [L.Structure M] [L.Structure N],
      M ⊨ T → N ⊨ T →
        Cardinal.mk M = Cardinal.aleph0 → Cardinal.mk N = Cardinal.aleph0 →
          Nonempty (M ≃[L] N)

/-- The relational language associated to an indexed tuple `φs` of parameter-free `L`-formulas,
having one `n`-ary relation symbol for each entry of `φs` of arity `n`. -/
def formulaTupleLanguage {L : Language.{0, 0}} {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) : Language.{0, 0} where
  Functions _ := Empty
  Relations n := { i : ι // (φs i).1 = n }

/-- The induced structure `(M; φs^M)` interpreting each symbol of `formulaTupleLanguage φs` by the
relation realized in `M` by the corresponding formula of `φs`. -/
abbrev formulaTupleStructure {L : Language.{0, 0}} (M : Type) [L.Structure M] {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) :
    (formulaTupleLanguage φs).Structure M where
  funMap f := f.elim
  RelMap r xs := (φs r.1).2.Realize Empty.elim (xs ∘ Fin.cast r.2)

/-- The structure `(M; φs^M)` has the same `∅`-definable relations (of every finite arity) as `M`.
Following the problem's parameter-free setting, both the tuple `φs` and interdefinability are
taken without parameters. -/
def SameDefinableRelations {L : Language.{0, 0}} (M : Type) [L.Structure M] {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → M)),
    (∅ : Set M).Definable L S ↔
      @Set.Definable M (∅ : Set M) (formulaTupleLanguage φs) (formulaTupleStructure M φs)
        (Fin n) S

/-- The Gaifman graph on `M` determined by `φs`, placing an edge between distinct `a, b : M`
whenever some tuple realizing some formula of `φs` in `M` contains both `a` and `b`. -/
def gaifmanGraph {L : Language.{0, 0}} (M : Type) [L.Structure M] {ι : Type}
    (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n) : SimpleGraph M where
  Adj a b :=
    a ≠ b ∧ ∃ (i : ι) (c : Fin (φs i).1 → M),
      (φs i).2.Realize Empty.elim c ∧ a ∈ Set.range c ∧ b ∈ Set.range c
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨i, c, hc, ha, hb⟩ := h.2; ⟨i, c, hc, hb, ha⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The supremum in `ℕ∞` of the Gaifman-graph extended diameters of `M` over all countable tuples
`φs` of parameter-free `L`-formulas such that `(M; φs^M)` has the same definable relations as `M`
(this coincides with the supremum over finite tuples whenever a finite generating tuple exists,
and covers arbitrary countable languages). -/
noncomputable def modelGaifmanInvariant {L : Language.{0, 0}} (M : Type) [L.Structure M] : ℕ∞ :=
  ⨆ (ι : Type) (_ : Countable ι) (φs : ι → Σ n : ℕ, L.BoundedFormula Empty n)
    (_ : SameDefinableRelations M φs), (gaifmanGraph M φs).ediam

/-- The Gaifman-diameter invariant `G(T) : ℕ∞` of an `ℵ₀`-categorical theory `T`, evaluated on its
(unique up to isomorphism) countably infinite model `M ⊨ T`. -/
noncomputable def gaifmanInvariant {L : Language.{0, 0}} (T : L.Theory) : ℕ∞ :=
  ⨆ (M : Type) (str : L.Structure M) (_ : @Theory.Model L M str T)
    (_ : Cardinal.mk M = Cardinal.aleph0), @modelGaifmanInvariant L M str

/-- Concatenates `n` tuples of length `d` in `M` into a single tuple of length `n * d`. -/
def flattenTuples {M : Type} {n d : ℕ} (xs : Fin n → Fin d → M) (k : Fin (n * d)) : M :=
  xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Syntactic data of a `d`-dimensional parameter-free first-order interpretation from `L₁` to
`L₂`: a domain formula on `M^d`, a definable equivalence relation on the domain, and formulas
defining the relations and function graphs of `L₂` on `d`-tuples. -/
structure ParameterFreeInterpretation (L₁ L₂ : Language.{0, 0}) where
  dim : ℕ
  dim_pos : 0 < dim
  dom : L₁.BoundedFormula Empty dim
  equiv : L₁.BoundedFormula Empty (dim + dim)
  rel : ∀ {n : ℕ}, L₂.Relations n → L₁.BoundedFormula Empty (n * dim)
  func : ∀ {n : ℕ}, L₂.Functions n → L₁.BoundedFormula Empty ((n + 1) * dim)

/-- The domain in `M^d` defined by an interpretation `I`. -/
def ParameterFreeInterpretation.Domain {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M] : Type :=
  { x : Fin I.dim → M // I.dom.Realize Empty.elim x }

/-- The binary relation on `I.Domain M` defined by `I.equiv`. -/
def ParameterFreeInterpretation.EquivRel {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M]
    (x y : I.Domain M) : Prop :=
  I.equiv.Realize Empty.elim (Fin.addCases x.1 y.1)

/-- Semantic admissibility of `I` in an `L₁`-structure `M`: nonempty domain, equivalence relation,
congruence for interpreted relations and function graphs, and totality and single-valuedness
modulo `I.EquivRel M` for interpreted function graphs. -/
structure ParameterFreeInterpretation.ValidIn {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M] : Prop where
  domain_nonempty : Nonempty (I.Domain M)
  equiv_isEquivalence : Equivalence (I.EquivRel M)
  rel_congr :
    ∀ {n : ℕ} (R : L₂.Relations n) (xs ys : Fin n → I.Domain M),
      (∀ i, I.EquivRel M (xs i) (ys i)) →
        (I.rel R).Realize Empty.elim (flattenTuples (fun i => (xs i).1)) →
          (I.rel R).Realize Empty.elim (flattenTuples (fun i => (ys i).1))
  func_congr :
    ∀ {n : ℕ} (f : L₂.Functions n) (xs ys : Fin n → I.Domain M) (x y : I.Domain M),
      (∀ i, I.EquivRel M (xs i) (ys i)) → I.EquivRel M x y →
        (I.func f).Realize Empty.elim (flattenTuples (Fin.snoc (fun i => (xs i).1) x.1)) →
          (I.func f).Realize Empty.elim (flattenTuples (Fin.snoc (fun i => (ys i).1) y.1))
  func_total :
    ∀ {n : ℕ} (f : L₂.Functions n) (xs : Fin n → I.Domain M),
      ∃ y : I.Domain M,
        (I.func f).Realize Empty.elim (flattenTuples (Fin.snoc (fun i => (xs i).1) y.1))
  func_unique :
    ∀ {n : ℕ} (f : L₂.Functions n) (xs : Fin n → I.Domain M) (y₁ y₂ : I.Domain M),
      (I.func f).Realize Empty.elim (flattenTuples (Fin.snoc (fun i => (xs i).1) y₁.1)) →
        (I.func f).Realize Empty.elim (flattenTuples (Fin.snoc (fun i => (xs i).1) y₂.1)) →
          I.EquivRel M y₁ y₂

/-- The setoid on `I.Domain M` induced by an admissible interpretation. -/
def ParameterFreeInterpretation.setoid {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M]
    (h : I.ValidIn M) : Setoid (I.Domain M) :=
  ⟨I.EquivRel M, h.equiv_isEquivalence⟩

/-- The quotient carrier `I.Domain M / I.EquivRel M` of the interpreted structure. -/
def ParameterFreeInterpretation.Carrier {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M]
    (h : I.ValidIn M) : Type :=
  Quotient (I.setoid M h)

/-- The interpreted `L₂`-structure on `I.Carrier M h`. -/
noncomputable abbrev ParameterFreeInterpretation.interpretedStructure {L₁ L₂ : Language.{0, 0}}
    (I : ParameterFreeInterpretation L₁ L₂) (M : Type) [L₁.Structure M]
    (h : I.ValidIn M) : L₂.Structure (I.Carrier M h) where
  funMap f qs :=
    Quotient.mk (I.setoid M h)
      (Classical.choose (h.func_total f (fun i => Quotient.out (qs i))))
  RelMap R qs :=
    (I.rel R).Realize Empty.elim (flattenTuples (fun i => (Quotient.out (qs i)).1))

/-- A theory `T₁` interprets a theory `T₂` (without parameters) if there exists a parameter-free
first-order interpretation `I` from `L₁` to `L₂` that is admissible in every nonempty model
`M ⊨ T₁` and whose interpreted `L₂`-structure in `M` is always a model of `T₂`. -/
def Interprets {L₁ L₂ : Language.{0, 0}} (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ I : ParameterFreeInterpretation L₁ L₂,
    ∀ (M : Type) [L₁.Structure M] [Nonempty M], M ⊨ T₁ →
      ∃ h : I.ValidIn M,
        @Theory.Model L₂ (I.Carrier M h) (I.interpretedStructure M h) T₂

theorem main :
    ∃ (L : Language.{0, 0}) (T : L.Theory),
      IsAleph0Categorical T ∧
        (1 : ℕ∞) < gaifmanInvariant T ∧
        gaifmanInvariant T < ⊤ ∧
        ¬ ∃ (L' : Language.{0, 0}) (T' : L'.Theory),
            IsAleph0Categorical T' ∧
              Interprets T T' ∧
              gaifmanInvariant T' < gaifmanInvariant T := by
  sorry

end OMA.S_mo_491229
