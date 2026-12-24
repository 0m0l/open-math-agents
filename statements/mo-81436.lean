import Mathlib

/-!
# adelic quadratic forms

Source: https://mathoverflow.net/questions/81436/adelic-quadratic-forms
Credit: @bufoproover

Local and global quadratic forms have well-understood classifications. What
happens over the adele ring A of a global field F? For a positive integer n,
let G be GL(n,A) and let S consist of the symmetric matrices in G. What are
the orbits of S under the action sending s to g s gᵀ? The source notes that
even for n = 1 and F = ℚ, some orbits have no representative in the
diagonal image of the rational points.

Rows and columns are indexed by Fin n. The objects are invertible symmetric
matrices, also in characteristic two. Global fields include number fields
and finite extensions of rational function fields over finite fields. In
the function field case, all places are indexed by their normalized
surjective discrete valuations, including the places over infinity.

The classification is a bijection from adelic orbits to the following
data: a congruence class over the completion at every place and, at all
but finitely many nonarchimedean places, a congruence class of symmetric
invertible matrices over the valuation ring that maps to the specified
class over the completion. Integral classes are compared using invertible
matrices over the valuation ring. Two data sets are identified when their
classes over the completions agree everywhere and their integral classes
agree outside a finite set. In the encoding, an integral class at an
exceptional place is a placeholder and need not lift the field class.
The bijection must take an adelic matrix to its actual local classes and,
outside a finite set, to the classes of its integral components.
-/

namespace OMA.S_mo_81436

open Filter IsDedekindDomain

abbrev SymmetricUnit (n : ℕ) (R : Type*) [CommRing R] :=
  {s : Matrix.GeneralLinearGroup (Fin n) R // s.val.IsSymm}

def Congruent (n : ℕ) {R : Type*} [CommRing R]
    (s t : SymmetricUnit n R) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin n) R,
    t.val.val = g.val * s.val.val * g.val.transpose

abbrev Orbit (n : ℕ) (R : Type*) [CommRing R] :=
  Quot (Congruent n (R := R))

def HasLocalClass (n : ℕ) {R L : Type*} [CommRing R] [CommRing L]
    (f : R → L) (s : SymmetricUnit n R) (c : Orbit n L) : Prop :=
  ∃ t : SymmetricUnit n L,
    Quot.mk (Congruent n) t = c ∧
      ∀ i j, t.val.val i j = f (s.val.val i j)

def FinitePlaceData (n : ℕ) {J : Type*}
    (L : J → Type*) [∀ v, CommRing (L v)] (O : ∀ v, Subring (L v)) :=
  {p : (∀ v, Orbit n (L v)) × (∀ v, Orbit n (O v)) //
    ∀ᶠ v in cofinite,
      ∃ t : SymmetricUnit n (O v),
        Quot.mk (Congruent n) t = p.2 v ∧
          HasLocalClass n (O v).subtype t (p.1 v)}

abbrev FinitePlaceClasses (n : ℕ) {J : Type*}
    (L : J → Type*) [∀ v, CommRing (L v)] (O : ∀ v, Subring (L v)) :=
  Quot (fun p q : FinitePlaceData n L O =>
    p.val.1 = q.val.1 ∧ (∀ᶠ v in cofinite, p.val.2 v = q.val.2 v))

def Classifies (n : ℕ) {A : Type*} [CommRing A] {I J : Type*}
    (K : I → Type*) [∀ v, CommRing (K v)]
    (L : J → Type*) [∀ v, CommRing (L v)] (O : ∀ v, Subring (L v))
    (a : ∀ v, A → K v) (b : ∀ v, A → L v) : Prop :=
  ∃ e : Orbit n A ≃ ((∀ v, Orbit n (K v)) × FinitePlaceClasses n L O),
    ∀ s : SymmetricUnit n A,
      let c := e (Quot.mk (Congruent n) s)
      (∀ v, HasLocalClass n (a v) s (c.1 v)) ∧
        ∃ p : FinitePlaceData n L O,
          Quot.mk _ p = c.2 ∧
          (∀ v, HasLocalClass n (b v) s (p.val.1 v)) ∧
          (∀ᶠ v in cofinite,
            ∃ t : SymmetricUnit n (O v),
              Quot.mk (Congruent n) t = p.val.2 v ∧
                ∀ i j, (t.val.val i j : L v) = b v (s.val.val i j))

def NumberFieldClassification (n : ℕ) (F : Type*) [Field F] [NumberField F] :
    Prop :=
  Classifies (A := NumberField.AdeleRing (NumberField.RingOfIntegers F) F) n
    (fun v : NumberField.InfinitePlace F => v.Completion)
    (fun v : HeightOneSpectrum (NumberField.RingOfIntegers F) => v.adicCompletion F)
    (fun v => by
      first
      | exact (v.adicCompletionIntegers F).toSubring
      | exact v.adicCompletionIntegers F)
    (fun v x => x.1 v)
    (fun v x => by
      first
      | exact x.2 v
      | exact x.2.1 v)

abbrev FunctionPlace (F : Type*) [Field F] :=
  {v : Valuation F (WithZero (Multiplicative ℤ)) //
    Function.Surjective (fun x : F => v x)}

abbrev FunctionCompletion {F : Type*} [Field F] (v : FunctionPlace F) :=
  v.val.Completion

noncomputable def functionIntegers {F : Type*} [Field F] (v : FunctionPlace F) :
    Subring (FunctionCompletion v) :=
  (Valued.extensionValuation (K := WithVal v.val)).integer

abbrev FunctionAdeleRing (F : Type*) [Field F] :=
  RestrictedProduct (FunctionCompletion (F := F))
    (fun v => (functionIntegers v : Set (FunctionCompletion v))) cofinite

def FunctionFieldClassification (n : ℕ) (F : Type*) [Field F] : Prop :=
  Classifies (A := FunctionAdeleRing F) n
    (fun _ : Empty => ℚ) (FunctionCompletion (F := F)) functionIntegers
    (fun v => Empty.elim v) (fun v x => x v)

theorem main :
    (∀ (F : Type*) [Field F] [NumberField F] (n : ℕ),
      0 < n → NumberFieldClassification n F) ∧
    (∀ (k F : Type*) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ),
      0 < n → FunctionFieldClassification n F) := by
  sorry

end OMA.S_mo_81436
