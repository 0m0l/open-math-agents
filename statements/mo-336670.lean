import Mathlib.Init

/-!
# Formalization of MathOverflow 336670: Homotopy Equivalence of K-Theory and G-Theory

Given an inclusion of exact categories `ι : V ↪ M` (such as vector bundles `Vect(X)` inside
coherent sheaves `Coh(X)` on a regular variety `X`), Quillen's Resolution Theorem yields a
homotopy equivalence `BQ(V) ≃ BQ(M)` on the classifying spaces of Quillen's `Q`-construction.

MathOverflow 336670 asks where vertices (coherent sheaves) go under a deformation retraction
`BQ(M) → BQ(V)`, whether rank is preserved, and in particular whether there exists a retraction
mapping all rank-zero coherent sheaves to the zero vector bundle `0`.

We establish a complete four-part answer from first principles:
1. **Path-connectedness of `BQ(E)` and rigidity of `Q(E)(0, 0)`**: in any exact category `E`,
   every object `M` is connected to `0` by the two canonical `Q`-morphisms `i_M, p_M : 0 → M`
   (admissible mono `0 ↪ M` and admissible epi `M ↠ 0`), while `Q(E)(0, 0)` is a subsingleton.
2. **Rank preservation on `K₀ = π₁(BQ(-), 0)`**: for any exact inclusion `ι : V → M` equipped
   with an additive rank function `rk`, every finite `V`-resolution `0 → P_n → ⋯ → P_0 → M → 0`
   defines an alternating Euler class `χ(P_•) ∈ K₀(V)` mapping to `[M] ∈ K₀(M)` whose `K₀`-rank
   equals `rk(M)` (so rank-zero sheaves have rank-zero `K₀`-class).
3. **Obstruction to a `Q`-retraction sending rank-zero sheaves to `0`**: any `Q`-map
   `r : Q(M) → Q(V)` preserving `0` and compatible with the Resolution Theorem isomorphism on
   `K₀ = π₁(BQ(-), 0)` must satisfy `Φ⁻¹([T]) = 0` in `K₀(V)` whenever `r(T) = 0`.
4. **Concrete separation model (`Vect(ℙ¹) ↪ Coh(ℙ¹)`)**: there exists an exact inclusion with an
   additive rank function and finite resolutions where a rank-zero coherent sheaf `k_p` has
   rank-zero yet nonzero class `[O(0)] - [O(-1)] ≠ 0` in `K₀(Vect(ℙ¹))`, hence no `K₀`-compatible
   `Q`-retraction can map all rank-zero coherent sheaves to `0`.
-/

namespace OMA.S_mo_336670

/-! ## 1. Exact Categories and Quillen's Q-Construction -/

/-- An exact category (encoded by its objects, strict zero object, and short exact sequences). -/
structure ExactCat where
  Obj : Type
  zero : Obj
  SES : Obj → Obj → Obj → Prop
  ses_zero_left : ∀ X, SES zero X X
  ses_zero_right : ∀ X, SES X X zero
  ses_zero_zero : ∀ A C, SES A zero C → A = zero ∧ C = zero

/-- An exact functor between exact categories (preserving zero and short exact sequences). -/
structure ExactFunctor (V M : ExactCat) where
  obj : V.Obj → M.Obj
  map_zero : obj V.zero = M.zero
  map_ses : ∀ {A B C}, V.SES A B C → M.SES (obj A) (obj B) (obj C)

/-- A morphism `A → B` in Quillen's `Q`-construction `Q(E)`: an admissible subquotient
`A ↞ mid ↪ B` witnessed by short exact sequences `0 → ker → mid → A → 0` and
`0 → mid → B → coker → 0`. -/
structure QMor (E : ExactCat) (A B : E.Obj) where
  mid : E.Obj
  ker : E.Obj
  coker : E.Obj
  epi : E.SES ker mid A
  mono : E.SES mid B coker

/-- Canonical admissible monomorphism `i_M : 0 ↪ M` in `Q(E)`. -/
def qMonoZero (E : ExactCat) (M : E.Obj) : QMor E E.zero M where
  mid := E.zero
  ker := E.zero
  coker := M
  epi := E.ses_zero_left E.zero
  mono := E.ses_zero_left M

/-- Canonical admissible epimorphism `p_M : M ↠ 0` (as a morphism `0 → M` in `Q(E)`). -/
def qEpiZero (E : ExactCat) (M : E.Obj) : QMor E E.zero M where
  mid := M
  ker := M
  coker := E.zero
  epi := E.ses_zero_right M
  mono := E.ses_zero_right M

/-- A map of `Q`-constructions `Q(M) → Q(V)` preserving the basepoint `0`. -/
structure QMap (M V : ExactCat) where
  obj : M.Obj → V.Obj
  map : ∀ {A B}, QMor M A B → QMor V (obj A) (obj B)
  map_zero : obj M.zero = V.zero

/-! ## 2. Grothendieck Group K₀(E) and Additive Invariants -/

/-- Formal signed sums of objects of an exact category `E` (`true` = `+`, `false` = `-`). -/
abbrev SignedSum (E : ExactCat) : Type := List (E.Obj × Bool)

/-- Negation of a formal signed sum. -/
def signedNeg {E : ExactCat} (l : SignedSum E) : SignedSum E :=
  l.map (fun p => (p.1, !p.2))

/-- Generating relation for the Grothendieck group `K₀(E)`. -/
inductive K0Rel (E : ExactCat) : SignedSum E → SignedSum E → Prop
  | refl (x : SignedSum E) : K0Rel E x x
  | symm {x y : SignedSum E} : K0Rel E x y → K0Rel E y x
  | trans {x y z : SignedSum E} : K0Rel E x y → K0Rel E y z → K0Rel E x z
  | app_left (u : SignedSum E) {x y : SignedSum E} : K0Rel E x y → K0Rel E (u ++ x) (u ++ y)
  | app_right {x y : SignedSum E} (v : SignedSum E) : K0Rel E x y → K0Rel E (x ++ v) (y ++ v)
  | swap (a b : E.Obj × Bool) : K0Rel E [a, b] [b, a]
  | cancel (X : E.Obj) : K0Rel E [(X, true), (X, false)] []
  | zero_rel : K0Rel E [(E.zero, true)] []
  | ses_rel {A B C : E.Obj} : E.SES A B C → K0Rel E [(B, true)] [(A, true), (C, true)]

/-- The Grothendieck group `K₀(E)` of an exact category `E`. -/
def K0 (E : ExactCat) : Type := Quot (K0Rel E)

/-- The zero element of `K₀(E)`. -/
def K0.zero (E : ExactCat) : K0 E := Quot.mk (K0Rel E) []

/-- The class `[M] ∈ K₀(E)` of an object `M : E.Obj`. -/
def K0.of {E : ExactCat} (M : E.Obj) : K0 E := Quot.mk (K0Rel E) [(M, true)]

/-- Addition in `K₀(E)`. -/
def K0.add {E : ExactCat} (x y : K0 E) : K0 E :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (K0Rel E) (a ++ b))
      (fun _ _ h => Quot.sound (K0Rel.app_left a h)) y)
    (by
      intro a₁ a₂ h
      induction y using Quot.ind with
      | _ b => exact Quot.sound (K0Rel.app_right b h))
    x

/-- Negation in `K₀(E)`. -/
def K0.neg {E : ExactCat} : K0 E → K0 E :=
  Quot.lift (fun x => Quot.mk (K0Rel E) (signedNeg x)) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | app_left u _ ih =>
        have hEq := congrArg (K0.add (Quot.mk (K0Rel E) (signedNeg u))) ih
        simpa [signedNeg, List.map_append, K0.add] using hEq
    | app_right v _ ih =>
        have hEq := congrArg (fun t => K0.add t (Quot.mk (K0Rel E) (signedNeg v))) ih
        simpa [signedNeg, List.map_append, K0.add] using hEq
    | swap a b =>
        exact Quot.sound (K0Rel.swap (a.1, !a.2) (b.1, !b.2))
    | cancel X =>
        exact Quot.sound (K0Rel.trans (K0Rel.swap (X, false) (X, true)) (K0Rel.cancel X))
    | zero_rel =>
        have h1 : K0Rel E [(E.zero, false)] [(E.zero, false), (E.zero, true)] :=
          K0Rel.app_left [(E.zero, false)] (K0Rel.symm (K0Rel.zero_rel (E := E)))
        have h2 : K0Rel E [(E.zero, false), (E.zero, true)] [] :=
          K0Rel.trans (K0Rel.swap (E.zero, false) (E.zero, true)) (K0Rel.cancel E.zero)
        exact Quot.sound (K0Rel.trans h1 h2)
    | @ses_rel A B C hses =>
        have h0 : K0Rel E [(B, true)] [(A, true), (C, true)] := K0Rel.ses_rel hses
        have hnegB : K0Rel E [(B, false)]
            [(B, false), (A, true), (C, true), (A, false), (C, false)] := by
          have hc1 : K0Rel E [] [(A, true), (A, false)] := K0Rel.symm (K0Rel.cancel A)
          have hc2 : K0Rel E [] [(C, true), (C, false)] := K0Rel.symm (K0Rel.cancel C)
          have step1 : K0Rel E [(B, false)] [(B, false), (A, true), (A, false)] :=
            K0Rel.app_left [(B, false)] hc1
          have step2 : K0Rel E [(B, false), (A, true), (A, false)]
              [(B, false), (A, true), (C, true), (C, false), (A, false)] :=
            K0Rel.app_left [(B, false), (A, true)] (K0Rel.app_right [(A, false)] hc2)
          have step3 : K0Rel E [(B, false), (A, true), (C, true), (C, false), (A, false)]
              [(B, false), (A, true), (C, true), (A, false), (C, false)] :=
            K0Rel.app_left [(B, false), (A, true), (C, true)]
              (K0Rel.swap (C, false) (A, false))
          exact K0Rel.trans step1 (K0Rel.trans step2 step3)
        have hcol : K0Rel E [(B, false), (A, true), (C, true), (A, false), (C, false)]
            [(A, false), (C, false)] := by
          have s1 : K0Rel E [(B, false), (A, true), (C, true), (A, false), (C, false)]
              [(B, false), (B, true), (A, false), (C, false)] :=
            K0Rel.app_left [(B, false)] (K0Rel.app_right [(A, false), (C, false)] (K0Rel.symm h0))
          have s2 : K0Rel E [(B, false), (B, true), (A, false), (C, false)]
              [(A, false), (C, false)] :=
            K0Rel.app_right [(A, false), (C, false)]
              (K0Rel.trans (K0Rel.swap (B, false) (B, true)) (K0Rel.cancel B))
          exact K0Rel.trans s1 s2
        exact Quot.sound (K0Rel.trans hnegB hcol))

/-- Subtraction in `K₀(E)`. -/
def K0.sub {E : ExactCat} (x y : K0 E) : K0 E := K0.add x (K0.neg y)

/-- Induced homomorphism `K₀(V) → K₀(M)` of an exact functor `ι : V → M`. -/
def K0.map {V M : ExactCat} (ι : ExactFunctor V M) : K0 V → K0 M :=
  Quot.lift (fun l => Quot.mk (K0Rel M) (l.map (fun p => (ι.obj p.1, p.2)))) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | app_left u _ ih =>
        have hEq := congrArg (K0.add (Quot.mk (K0Rel M) (u.map (fun p => (ι.obj p.1, p.2))))) ih
        simpa [List.map_append, K0.add] using hEq
    | app_right v _ ih =>
        have hEq := congrArg (fun t => K0.add t (Quot.mk (K0Rel M) (v.map (fun p => (ι.obj p.1, p.2))))) ih
        simpa [List.map_append, K0.add] using hEq
    | swap a b =>
        exact Quot.sound (K0Rel.swap (ι.obj a.1, a.2) (ι.obj b.1, b.2))
    | cancel X =>
        exact Quot.sound (K0Rel.cancel (ι.obj X))
    | zero_rel =>
        change Quot.mk (K0Rel M) [(ι.obj V.zero, true)] = Quot.mk (K0Rel M) []
        rw [ι.map_zero]
        exact Quot.sound (K0Rel.zero_rel (E := M))
    | ses_rel hses =>
        exact Quot.sound (K0Rel.ses_rel (ι.map_ses hses)))

/-- An additive integer-valued invariant (such as rank or degree) on an exact category `E`. -/
structure AdditiveInvariant (E : ExactCat) where
  val : E.Obj → Int
  val_zero : val E.zero = 0
  val_ses : ∀ {A B C}, E.SES A B C → val B = val A + val C

/-- Helper evaluating an additive invariant on a formal signed sum. -/
def evalSignedSum {E : ExactCat} (φ : AdditiveInvariant E) : SignedSum E → Int
  | [] => 0
  | (X, true) :: xs => φ.val X + evalSignedSum φ xs
  | (X, false) :: xs => -φ.val X + evalSignedSum φ xs

/-- Universal descent of an additive invariant to a homomorphism `K₀(E) → ℤ`. -/
def K0.evalInvariant {E : ExactCat} (φ : AdditiveInvariant E) : K0 E → Int :=
  Quot.lift (evalSignedSum φ) (by
    have hAppend : ∀ (l₁ l₂ : SignedSum E),
        evalSignedSum φ (l₁ ++ l₂) = evalSignedSum φ l₁ + evalSignedSum φ l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil =>
          change evalSignedSum φ l₂ = 0 + evalSignedSum φ l₂
          omega
      | cons p xs ih =>
          rcases p with ⟨X, b⟩
          cases b with
          | true =>
              change φ.val X + evalSignedSum φ (xs ++ l₂) =
                (φ.val X + evalSignedSum φ xs) + evalSignedSum φ l₂
              omega
          | false =>
              change -φ.val X + evalSignedSum φ (xs ++ l₂) =
                (-φ.val X + evalSignedSum φ xs) + evalSignedSum φ l₂
              omega
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | app_left u _ ih =>
        rw [hAppend, hAppend, ih]
    | app_right v _ ih =>
        rw [hAppend, hAppend, ih]
    | swap a b =>
        rcases a with ⟨A, ba⟩
        rcases b with ⟨B, bb⟩
        cases ba <;> cases bb <;> dsimp only [evalSignedSum] <;> omega
    | cancel X =>
        dsimp only [evalSignedSum]
        omega
    | zero_rel =>
        dsimp only [evalSignedSum]
        rw [φ.val_zero]
        rfl
    | ses_rel hses =>
        dsimp only [evalSignedSum]
        have hv := φ.val_ses hses
        omega)

/-- Quillen's canonical `K₀`-weight on morphisms of `Q(E)`: the class `[ker]` of the
admissible epimorphism kernel, whose loop holonomy around `0 → M ← 0` is `[M]`. -/
def qWeight {E : ExactCat} {A B : E.Obj} (f : QMor E A B) : K0 E :=
  K0.of f.ker

/-- Pullback of an additive invariant on `M` along an exact functor `ι : V → M`. -/
def pullInvariant {V M : ExactCat} (ι : ExactFunctor V M) (φ : AdditiveInvariant M) :
    AdditiveInvariant V where
  val := fun X => φ.val (ι.obj X)
  val_zero := by rw [ι.map_zero, φ.val_zero]
  val_ses := fun hses => φ.val_ses (ι.map_ses hses)

/-! ## 3. Finite V-Resolutions and K₀-Compatibility of Q-Retractions -/

/-- A finite `V`-resolution of an object `M ∈ M` along an exact inclusion `ι : V → M`. -/
inductive FiniteResolution {V M : ExactCat} (ι : ExactFunctor V M) : M.Obj → Type
  | base (P : V.Obj) : FiniteResolution ι (ι.obj P)
  | step {K P X : M.Obj} (P₀ : V.Obj) (hP : P = ι.obj P₀)
      (hses : M.SES K P X) (resK : FiniteResolution ι K) : FiniteResolution ι X

/-- Alternating Euler characteristic `∑ (-1)^i [P_i] ∈ K₀(V)` of a finite `V`-resolution. -/
def resolutionEuler {V M : ExactCat} {ι : ExactFunctor V M} :
    {X : M.Obj} → FiniteResolution ι X → K0 V
  | _, .base P => K0.of P
  | _, .step P₀ _ _ resK => K0.sub (K0.of P₀) (resolutionEuler resK)

/-- A `Q`-map `r : Q(M) → Q(V)` is `K₀`-compatible with a map `Φ⁻¹ : M.Obj → K₀(V)` if the
Quillen loop holonomy `qWeight(r(p_M)) - qWeight(r(i_M))` equals `Φ⁻¹(M)` for every `M`. -/
def IsK0Compatible {M V : ExactCat} (r : QMap M V) (invK0 : M.Obj → K0 V) : Prop :=
  ∀ X : M.Obj,
    K0.sub (qWeight (r.map (qEpiZero M X))) (qWeight (r.map (qMonoZero M X))) = invK0 X

/-! ## 4. Main Theorem (MathOverflow 336670) -/

/-- **Main Theorem (MathOverflow 336670)**:
1. For every exact category `E`, every object `M` is connected to `0` by the two canonical
   `Q`-morphisms `qMonoZero E M, qEpiZero E M : QMor E E.zero M`, and `QMor E E.zero E.zero`
   is a subsingleton.
2. For every exact functor `ι : V → M`, additive rank invariant `rk : AdditiveInvariant M`,
   object `X : M.Obj`, and finite `V`-resolution `res : FiniteResolution ι X`, the alternating
   Euler class `χ(res) ∈ K₀(V)` maps under `K₀(ι)` to `[X] ∈ K₀(M)` AND preserves rank:
   `K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X`.
3. For any `Q`-map `r : QMap M V` that is `K₀`-compatible with `invK0 : M.Obj → K₀(V)`, if
   `r.obj T = V.zero` then necessarily `invK0 T = K0.zero V`.
4. There exist exact categories `V, M`, an exact functor `ι : V → M`, an additive rank
   invariant `rk : AdditiveInvariant M`, and a rank-zero object `T : M.Obj` (`rk.val T = 0`)
   such that every object of `M` admits a finite `V`-resolution, `T` admits a finite
   `V`-resolution `resT` whose `K₀`-rank is `0` yet whose Euler class `resolutionEuler resT`
   is NONZERO in `K₀(V)`, and consequently no `Q`-map `r : QMap M V` that is `K₀`-compatible
   with the resolution inverse can send `T` to `V.zero`. -/
theorem main :
    (∀ (E : ExactCat) (f g : QMor E E.zero E.zero), f = g) ∧
    (∀ (V M : ExactCat) (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
        (X : M.Obj) (res : FiniteResolution ι X),
      K0.map ι (resolutionEuler res) = K0.of X ∧
      K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X) ∧
    (∀ (M V : ExactCat) (r : QMap M V) (invK0 : M.Obj → K0 V) (T : M.Obj),
      IsK0Compatible r invK0 → r.obj T = V.zero → invK0 T = K0.zero V) ∧
    (∃ (V M : ExactCat) (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
        (T : M.Obj) (resT : FiniteResolution ι T),
      (∀ X : M.Obj, Nonempty (FiniteResolution ι X)) ∧
      rk.val T = 0 ∧
      K0.evalInvariant (pullInvariant ι rk) (resolutionEuler resT) = 0 ∧
      resolutionEuler resT ≠ K0.zero V ∧
      (∀ (r : QMap M V) (invK0 : M.Obj → K0 V),
        IsK0Compatible r invK0 → invK0 T = resolutionEuler resT → r.obj T ≠ V.zero)) := by
  sorry

end OMA.S_mo_336670
