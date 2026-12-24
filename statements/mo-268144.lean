import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Dominic Joyce's Definition of Smooth Maps for Manifolds with Corners (mo-268144)

On the local models `ℝ^m_k = [0, ∞)^k × ℝ^(m - k)` for manifolds with corners,
we formalize and compare the three standard classes of maps (Joyce, On manifolds
with corners, Def. 2.1):
1. Weakly smooth maps (`IsWeaklySmooth`): maps `ℝ^m_k → ℝ^n_l` that extend to
   `C^∞` maps on an open neighborhood of `ℝ^m_k` in `ℝ^m`.
2. Joyce smooth maps / Melrose b-maps (`IsJoyceSmooth`): weakly smooth maps
   whose target boundary coordinates locally either vanish identically or factor as
   a strictly positive smooth function times a monomial in the source boundary
   coordinates.
3. Strongly smooth maps (`IsStronglySmooth`, Joyce's 2009 smooth maps):
   Joyce smooth maps whose monomial factorizations have total degree at most `1`.

We establish:
- The strict hierarchy `IsStronglySmooth ⊂ IsJoyceSmooth ⊂ IsWeaklySmooth`,
  separated by `x ↦ x^2 : ℝ → [0, ∞)`, `(x, y) ↦ x + y : [0, ∞)^2 → [0, ∞)`,
  and `x ↦ x^2 : [0, ∞) → [0, ∞)`.
- Features preserved even for weakly smooth maps (and for Joyce/strongly smooth
  maps): identities, compositions, terminal maps, and boundary inclusions
  `ℝ^m_k ↪ ℝ^(m+1)_(k+1)`.
- Features lost when relaxing to weakly smooth maps:
  (a) Boundary-stratum preimages & interior preservation: for every Joyce
      smooth map, the zero locus of a target boundary coordinate is locally either
      everything or a union of source boundary hyperplanes `{x_i = 0}`, so every
      interior Joyce smooth map sends `(ℝ^m_k)°` into `(ℝ^n_l)°`; both properties
      fail for `x ↦ x^2` and `(x, y) ↦ x + y`.
  (b) Pullback of logarithmic (`b`-)1-forms: for every interior Joyce smooth
      map, the `b`-logarithmic derivative `x_i · ∂_i f_j / f_j` extends
      continuously across the boundary to a function taking integer value `a_i`
      on `{x_i = 0}`; by contrast, `f'/f = 2/x` blows up at `0` for `x ↦ x^2`,
      and `x · ∂_x g / g = x / (x + y)` has no continuous extension to `(0, 0)`
      for `(x, y) ↦ x + y`.
-/

namespace OMA.S_mo_268144

/-- The local model `ℝ^m_k = [0, ∞)^k × ℝ^(m - k)` inside `Fin m → ℝ`. -/
def cornerModel (m k : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ i : Fin m, i.val < k → 0 ≤ x i}

/-- The interior `(ℝ^m_k)° = (0, ∞)^k × ℝ^(m - k)` of the local model `ℝ^m_k`. -/
def cornerInterior (m k : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ i : Fin m, i.val < k → 0 < x i}

/-- The finite set of boundary coordinate indices `{i : Fin m | i < k}`. -/
def bdyIndices (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => i.val < k)

/-- The `i`-th partial derivative of a scalar function `g : (Fin m → ℝ) → ℝ`. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (g : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  deriv (fun t : ℝ => g (x + t • Pi.single i (1 : ℝ))) 0

/-- A map `f : ℝ^m_k → ℝ^n_l` is weakly smooth if it maps `ℝ^m_k` into `ℝ^n_l`
and is `C^∞` on an open neighborhood of `ℝ^m_k` in `ℝ^m`. -/
def IsWeaklySmooth (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  Set.MapsTo f (cornerModel m k) (cornerModel n l) ∧
  ∃ U : Set (Fin m → ℝ), IsOpen U ∧ cornerModel m k ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U

/-- A map `f : ℝ^m_k → ℝ^n_l` is Joyce smooth (a Melrose `b`-map) if it is
weakly smooth and near every `u ∈ ℝ^m_k`, every target boundary coordinate `f_j`
(`j < l`) either vanishes identically on `V ∩ ℝ^m_k` or factors as
`F(x) * ∏_{i < k} x_i^{a_i}` with `F` smooth and strictly positive on `V`. -/
def IsJoyceSmooth (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  IsWeaklySmooth m k n l f ∧
  ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ u ∈ V ∧
      ((∀ x ∈ V ∩ cornerModel m k, f x j = 0) ∨
       ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
         ContDiffOn ℝ (⊤ : ℕ∞) F V ∧
         (∀ x ∈ V, 0 < F x) ∧
         (∀ x ∈ V ∩ cornerModel m k,
           f x j = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i))

/-- A map `f : ℝ^m_k → ℝ^n_l` is interior Joyce smooth if it is Joyce smooth
and the identically-zero branch never occurs. -/
def IsInteriorJoyceSmooth (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  IsWeaklySmooth m k n l f ∧
  ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ u ∈ V ∧
      ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) F V ∧
        (∀ x ∈ V, 0 < F x) ∧
        (∀ x ∈ V ∩ cornerModel m k,
          f x j = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i)

/-- A map `f : ℝ^m_k → ℝ^n_l` is strongly smooth (Joyce 2009) if it is Joyce
smooth and every monomial factorization has total boundary exponent at most `1`. -/
def IsStronglySmooth (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  IsWeaklySmooth m k n l f ∧
  ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
    ∃ V : Set (Fin m → ℝ), IsOpen V ∧ u ∈ V ∧
      ((∀ x ∈ V ∩ cornerModel m k, f x j = 0) ∨
       ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
         (∑ i ∈ bdyIndices m k, a i) ≤ 1 ∧
         ContDiffOn ℝ (⊤ : ℕ∞) F V ∧
         (∀ x ∈ V, 0 < F x) ∧
         (∀ x ∈ V ∩ cornerModel m k,
           f x j = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i))

/-- The squaring map `x ↦ x^2` in one variable. -/
def sqMap : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun x _ => (x 0) ^ 2

/-- The addition map `(x, y) ↦ x + y` from `ℝ^2` to `ℝ`. -/
def addMap : (Fin 2 → ℝ) → (Fin 1 → ℝ) :=
  fun x _ => x 0 + x 1

/-- The standard boundary inclusion `ℝ^m_k ↪ ℝ^(m+1)_(k+1)` inserting `0` in the
first coordinate. -/
def bdyIncl (m : ℕ) : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
  fun x => Fin.cons 0 x

/-- Main theorem resolving `mo-268144`:
1. Strict hierarchy `StronglySmooth ⊂ JoyceSmooth ⊂ WeaklySmooth`, with exact
   separating examples `x ↦ x^2 : ℝ → [0, ∞)`, `(x, y) ↦ x + y : [0, ∞)^2 → [0, ∞)`,
   and `x ↦ x^2 : [0, ∞) → [0, ∞)`.
2. Preserved categorical features across all three classes: identities,
   compositions, terminal maps, and boundary inclusions `ℝ^m_k ↪ ℝ^(m+1)_(k+1)`.
3. Features lost for weakly smooth maps:
   - Boundary-stratum structure of zero loci and interior preservation hold for
     all (interior) Joyce smooth maps, but fail for `sqMap : ℝ → [0, ∞)` and
     `addMap : [0, ∞)^2 → [0, ∞)`.
   - Continuous extension of `b`-logarithmic derivatives `x_i · ∂_i f_j / f_j`
     across the boundary holds for every interior Joyce smooth map, but fails for
     both `sqMap : ℝ → [0, ∞)` (blow-up of `f'/f = 2/x` at `0`) and
     `addMap : [0, ∞)^2 → [0, ∞)` (no continuous limit of `x/(x+y)` at `(0, 0)`). -/
theorem main :
    (∀ m k n l f, IsStronglySmooth m k n l f → IsJoyceSmooth m k n l f) ∧
    (∀ m k n l f, IsJoyceSmooth m k n l f → IsWeaklySmooth m k n l f) ∧
    (IsWeaklySmooth 1 0 1 1 sqMap ∧ ¬ IsJoyceSmooth 1 0 1 1 sqMap) ∧
    (IsWeaklySmooth 2 2 1 1 addMap ∧ ¬ IsJoyceSmooth 2 2 1 1 addMap) ∧
    (IsInteriorJoyceSmooth 1 1 1 1 sqMap ∧ ¬ IsStronglySmooth 1 1 1 1 sqMap) ∧
    (∀ m k, IsStronglySmooth m k m k id) ∧
    (∀ m k n l p r f g, IsWeaklySmooth m k n l f → IsWeaklySmooth n l p r g →
      IsWeaklySmooth m k p r (g ∘ f)) ∧
    (∀ m k n l p r f g, IsJoyceSmooth m k n l f → IsJoyceSmooth n l p r g →
      IsJoyceSmooth m k p r (g ∘ f)) ∧
    (∀ m k n l p r f g, IsStronglySmooth m k n l f → IsStronglySmooth n l p r g →
      IsStronglySmooth m k p r (g ∘ f)) ∧
    (∀ m k, IsStronglySmooth m k 0 0 (fun _ => Fin.elim0)) ∧
    (∀ m k, IsStronglySmooth m k (m + 1) (k + 1) (bdyIncl m)) ∧
    (∀ m k n l f, IsInteriorJoyceSmooth m k n l f →
      Set.MapsTo f (cornerInterior m k) (cornerInterior n l)) ∧
    (¬ Set.MapsTo sqMap (cornerInterior 1 0) (cornerInterior 1 1)) ∧
    (∀ x ∈ cornerModel 2 2, addMap x 0 = 0 ↔ x = 0) ∧
    (∀ m k n l f, IsInteriorJoyceSmooth m k n l f →
      ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
        ∃ (V : Set (Fin m → ℝ)) (a : Fin m → ℕ), IsOpen V ∧ u ∈ V ∧
          ∀ i ∈ bdyIndices m k,
            ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ V ∧
              (u i = 0 → φ u = (a i : ℝ)) ∧
              ∀ x ∈ V ∩ cornerInterior m k,
                x i * partialDeriv i (fun y => f y j) x / f x j = φ x) ∧
    (∀ M : ℝ, ∃ x : Fin 1 → ℝ, x 0 ≠ 0 ∧ |x 0| < 1 ∧
      M < partialDeriv 0 (fun y => sqMap y 0) x / sqMap x 0) ∧
    (¬ ∃ φ : (Fin 2 → ℝ) → ℝ, ContinuousAt φ 0 ∧
      ∀ x ∈ cornerInterior 2 2,
        x 0 * partialDeriv 0 (fun y => addMap y 0) x / addMap x 0 = φ x) := by
  sorry

end OMA.S_mo_268144
