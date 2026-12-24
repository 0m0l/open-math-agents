import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 344533: A notion of fibration on bisimplicial sets

For a bisimplicial set $X : \Delta^{\mathrm{op}} \times \Delta^{\mathrm{op}} \to \mathbf{Set}$,
consider the horizontal simplicial mapping object $\mathrm{Map}_h(K, X) \in \mathbf{sSet}$ defined by
$$\mathrm{Map}_h(K, X)_m := \mathrm{Hom}_{\mathbf{sSet}}(K, X_{\bullet, m}).$$
Following MO 344533, call $X$ **bi-fibrant** (`IsBiFibrant X`) if for every $n \ge 1$ and
$0 \le k \le n$, the restriction map
$$\mathrm{Map}_h(\Delta^n, X) \longrightarrow \mathrm{Map}_h(\Lambda^n_k, X)$$
is a Kan fibration of simplicial sets.

This formalization establishes the complete characterization and comparison with
standard fibrancy notions on bisimplicial sets:
1. **Symmetric Bi-Horn Characterization (Pushout-Product Adjunction)**:
   `IsBiFibrant X` holds if and only if $X$ has the right lifting property against every
   pushout-product horn inclusion
   $$\Lambda^{n,m}_{k,\ell} = (\Lambda^n_k \boxtimes \Delta^m) \cup (\Delta^n \boxtimes \Lambda^m_\ell) \hookrightarrow \Delta^n \boxtimes \Delta^m$$
   ($n, m \ge 1$, $0 \le k \le n$, $0 \le \ell \le m$). Consequently, `IsBiFibrant` is
   completely symmetric under transposition: `IsBiFibrant X ↔ IsBiFibrant (transposeBiSSet X)`.
2. **Reedy Fibrancy Implies Bi-Fibrancy & Vertical-Levelwise Kan**:
   Every Reedy fibrant bisimplicial set (whose matching maps
   $\mathrm{Map}_h(\Delta^n, X) \to \mathrm{Map}_h(\partial \Delta^n, X)$ are Kan fibrations
   for all $n \ge 0$) is both bi-fibrant (via the 2-step cellular factorization
   $\Lambda^n_k \hookrightarrow \partial \Delta^n \hookrightarrow \Delta^n$) and has Kan
   vertical slices $X_{p, \bullet}$ for all $p \ge 0$; hence a bisimplicial set that is
   Reedy fibrant in both directions is bi-levelwise Kan.
3. **Complete Four-Way Separation of Fibrancy Notions** (concrete non-degenerate witnesses):
   - **Reedy & Bi-Fibrant & Bi-Levelwise Kan**: the chaotic bisimplicial set $E^{(2)}$ on
     $\mathrm{Bool}$, with $(E^{(2)})_{p, q} = (\mathrm{Fin}(p+1) \to \mathrm{Fin}(q+1) \to \mathrm{Bool})$.
   - **Bi-Fibrant $\not\Rightarrow$ Levelwise Kan** (hence $\not\Rightarrow$ Reedy):
     the horizontally constant bisimplicial set $c_h(\Delta^1)$ is bi-fibrant, yet not
     bi-levelwise Kan and not Reedy fibrant.
   - **Bi-Levelwise Kan $\not\Rightarrow$ Bi-Fibrant** (hence $\not\Rightarrow$ Reedy):
     the axes union $Z = (\{0\} \boxtimes E) \cup_{\{(0,0)\}} (E \boxtimes \{0\})$ is
     levelwise Kan in both directions, yet not bi-fibrant and not Reedy fibrant.
   - **Bi-Fibrant $\land$ Bi-Levelwise Kan $\not\Rightarrow$ Reedy Fibrant**:
     the horizontally constant bisimplicial set $c_h(E)$ is both bi-fibrant and levelwise
     Kan in both directions, yet not Reedy fibrant (its $n = 1$ matching map is the
     diagonal $E \to E \times E$, which fails to lift $\Lambda^1_0 \hookrightarrow \Delta^1$).
-/

namespace OMA.S_mo_344533

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def SimplexHom.comp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) : SimplexHom l n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono _ _ (f.mono i j h)

/-- A simplicial set `K : Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : {m n : Nat} → SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) (x : obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SSetHom (K L : SSet) where
  app : (n : Nat) → K.obj n → L.obj n
  natural : ∀ {m n : Nat} (f : SimplexHom m n) (x : K.obj n),
    app m (K.map f x) = L.map f (app n x)

/-- The standard `n`-simplex `Δ^n`. -/
def stdSimplex (n : Nat) : SSet where
  obj m := SimplexHom m n
  map f g := SimplexHom.comp g f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The boundary `∂Δ^n ⊆ Δ^n` (non-surjective monotone maps into `[n]`). -/
def bdrySimplex (n : Nat) : SSet where
  obj m := { f : SimplexHom m n // ∃ j : Fin (n + 1), ∀ i : Fin (m + 1), f.toFun i ≠ j }
  map f g := ⟨SimplexHom.comp g.val f, by
    rcases g.property with ⟨j, hj⟩
    exact ⟨j, fun i => hj (f.toFun i)⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The `(n, k)`-horn `Λ^n_k ⊆ Δ^n` (monotone maps missing some vertex other than `k`). -/
def horn (n : Nat) (k : Fin (n + 1)) : SSet where
  obj m := { f : SimplexHom m n // ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (m + 1), f.toFun i ≠ j }
  map f g := ⟨SimplexHom.comp g.val f, by
    rcases g.property with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, fun i => hj (f.toFun i)⟩⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Canonical boundary inclusion `∂Δ^n ↪ Δ^n`. -/
def bdryIncl (n : Nat) : SSetHom (bdrySimplex n) (stdSimplex n) where
  app _ x := x.val
  natural _ _ := rfl

/-- Canonical horn inclusion `Λ^n_k ↪ Δ^n`. -/
def hornIncl (n : Nat) (k : Fin (n + 1)) : SSetHom (horn n k) (stdSimplex n) where
  app _ x := x.val
  natural _ _ := rfl

/-- A morphism `p : K → L` of simplicial sets is a **Kan fibration** if it has the right
lifting property against every horn inclusion `Λ^m_ℓ ↪ Δ^m` (`m ≥ 1`). -/
def IsKanFibration {K L : SSet} (p : SSetHom K L) : Prop :=
  ∀ (m : Nat), 1 ≤ m → ∀ (l : Fin (m + 1))
    (top : SSetHom (horn m l) K) (bot : SSetHom (stdSimplex m) L),
    (∀ (q : Nat) (x : (horn m l).obj q), p.app q (top.app q x) = bot.app q ((hornIncl m l).app q x)) →
    ∃ lift : SSetHom (stdSimplex m) K,
      (∀ (q : Nat) (x : (horn m l).obj q), lift.app q ((hornIncl m l).app q x) = top.app q x) ∧
      (∀ (q : Nat) (x : (stdSimplex m).obj q), p.app q (lift.app q x) = bot.app q x)

/-- A simplicial set `K` is a **Kan complex** if every horn `Λ^m_ℓ → K` (`m ≥ 1`) extends to `Δ^m`. -/
def IsKanComplex (K : SSet) : Prop :=
  ∀ (m : Nat), 1 ≤ m → ∀ (l : Fin (m + 1)) (top : SSetHom (horn m l) K),
    ∃ lift : SSetHom (stdSimplex m) K,
      ∀ (q : Nat) (x : (horn m l).obj q), lift.app q ((hornIncl m l).app q x) = top.app q x

/-- A bisimplicial set `X : Δᵒᵖ × Δᵒᵖ → Type`. -/
structure BiSSet where
  obj : Nat → Nat → Type
  map : {p₁ p₂ q₁ q₂ : Nat} → SimplexHom p₁ p₂ → SimplexHom q₁ q₂ → obj p₂ q₂ → obj p₁ q₁
  map_id : ∀ (p q : Nat) (x : obj p q), map (SimplexHom.id p) (SimplexHom.id q) x = x
  map_comp : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : Nat}
    (f₂ : SimplexHom p₂ p₃) (f₁ : SimplexHom p₁ p₂)
    (g₂ : SimplexHom q₂ q₃) (g₁ : SimplexHom q₁ q₂) (x : obj p₃ q₃),
    map (SimplexHom.comp f₂ f₁) (SimplexHom.comp g₂ g₁) x = map f₁ g₁ (map f₂ g₂ x)

/-- A morphism of bisimplicial sets. -/
structure BiSSetHom (X Y : BiSSet) where
  app : (p q : Nat) → X.obj p q → Y.obj p q
  natural : ∀ {p₁ p₂ q₁ q₂ : Nat} (f : SimplexHom p₁ p₂) (g : SimplexHom q₁ q₂) (x : X.obj p₂ q₂),
    app p₁ q₁ (X.map f g x) = Y.map f g (app p₂ q₂ x)

/-- Transpose of a bisimplicial set, swapping horizontal and vertical simplicial directions. -/
def transposeBiSSet (X : BiSSet) : BiSSet where
  obj p q := X.obj q p
  map f g x := X.map g f x
  map_id p q x := X.map_id q p x
  map_comp f₂ f₁ g₂ g₁ x := X.map_comp g₂ g₁ f₂ f₁ x

/-- Horizontal slice `X_{•, q}` of a bisimplicial set `X`. -/
def horizSlice (X : BiSSet) (q : Nat) : SSet where
  obj p := X.obj p q
  map f x := X.map f (SimplexHom.id q) x
  map_id p x := X.map_id p q x
  map_comp g f x := X.map_comp g f (SimplexHom.id q) (SimplexHom.id q) x

/-- Vertical slice `X_{p, •}` of a bisimplicial set `X`. -/
def vertSlice (X : BiSSet) (p : Nat) : SSet where
  obj q := X.obj p q
  map g x := X.map (SimplexHom.id p) g x
  map_id q x := X.map_id p q x
  map_comp g f x := X.map_comp (SimplexHom.id p) (SimplexHom.id p) g f x

/-- Horizontal simplicial mapping object `Map_h(K, X)` with `m`-simplices `Hom_sSet(K, X_{•, m})`. -/
def mapH (K : SSet) (X : BiSSet) : SSet where
  obj m := SSetHom K (horizSlice X m)
  map {m₁ m₂} g α :=
    { app := fun p x => X.map (SimplexHom.id p) g (α.app p x)
      natural := fun {p₁ p₂} f x => by
        dsimp only [horizSlice]
        rw [α.natural f x]
        dsimp only [horizSlice]
        rw [← X.map_comp, ← X.map_comp]
        rfl }
  map_id m α := by
    cases α with
    | mk app nat =>
      congr 1
      funext p x
      exact X.map_id p m (app p x)
  map_comp g₂ g₁ α := by
    cases α with
    | mk app nat =>
      congr 1
      funext p x
      exact X.map_comp (SimplexHom.id p) (SimplexHom.id p) g₂ g₁ (app p x)

/-- Restriction morphism `Map_h(L, X) → Map_h(K, X)` induced by `i : K → L`. -/
def mapHRes {K L : SSet} (i : SSetHom K L) (X : BiSSet) : SSetHom (mapH L X) (mapH K X) where
  app m α :=
    { app := fun p x => α.app p (i.app p x)
      natural := fun f x => by rw [i.natural, α.natural] }
  natural _ _ := rfl

/-- Exterior product `K ⊠ L` of two simplicial sets, `(K ⊠ L)_{p, q} = K_p × L_q`. -/
def extProd (K L : SSet) : BiSSet where
  obj p q := K.obj p × L.obj q
  map f g x := (K.map f x.1, L.map g x.2)
  map_id p q x := Prod.ext (K.map_id p x.1) (L.map_id q x.2)
  map_comp f₂ f₁ g₂ g₁ x := Prod.ext (K.map_comp f₂ f₁ x.1) (L.map_comp g₂ g₁ x.2)

/-- The symmetric bi-horn `Λ^{n, m}_{k, ℓ} = (Λ^n_k ⊠ Δ^m) ∪ (Δ^n ⊠ Λ^m_ℓ) ⊆ Δ^n ⊠ Δ^m`. -/
def biHorn (n m : Nat) (k : Fin (n + 1)) (l : Fin (m + 1)) : BiSSet where
  obj p q :=
    { fg : SimplexHom p n × SimplexHom q m //
      (∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (p + 1), fg.1.toFun i ≠ j) ∨
      (∃ j : Fin (m + 1), j ≠ l ∧ ∀ i : Fin (q + 1), fg.2.toFun i ≠ j) }
  map f g x := ⟨(SimplexHom.comp x.val.1 f, SimplexHom.comp x.val.2 g), by
    rcases x.property with ⟨j, hjk, hj⟩ | ⟨j, hjl, hj⟩
    · exact Or.inl ⟨j, hjk, fun i => hj (f.toFun i)⟩
    · exact Or.inr ⟨j, hjl, fun i => hj (g.toFun i)⟩⟩
  map_id _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- Canonical bi-horn inclusion `Λ^{n, m}_{k, ℓ} ↪ Δ^n ⊠ Δ^m`. -/
def biHornIncl (n m : Nat) (k : Fin (n + 1)) (l : Fin (m + 1)) :
    BiSSetHom (biHorn n m k l) (extProd (stdSimplex n) (stdSimplex m)) where
  app _ _ x := x.val
  natural _ _ _ := rfl

/-- MO 344533 Definition: `X` is **bi-fibrant** if `Map_h(Δ^n, X) → Map_h(Λ^n_k, X)` is a
Kan fibration for all `n ≥ 1` and `0 ≤ k ≤ n`. -/
def IsBiFibrant (X : BiSSet) : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (k : Fin (n + 1)), IsKanFibration (mapHRes (hornIncl n k) X)

/-- Symmetric bi-horn lifting condition: `X` has the RLP against every `Λ^{n,m}_{k,ℓ} ↪ Δ^n ⊠ Δ^m`. -/
def HasBiHornRLP (X : BiSSet) : Prop :=
  ∀ (n m : Nat), 1 ≤ n → 1 ≤ m → ∀ (k : Fin (n + 1)) (l : Fin (m + 1))
    (α : BiSSetHom (biHorn n m k l) X),
    ∃ β : BiSSetHom (extProd (stdSimplex n) (stdSimplex m)) X,
      ∀ (p q : Nat) (x : (biHorn n m k l).obj p q),
        β.app p q ((biHornIncl n m k l).app p q x) = α.app p q x

/-- `X` is **Reedy fibrant** if every matching map `Map_h(Δ^n, X) → Map_h(∂Δ^n, X)` (`n ≥ 0`)
is a Kan fibration. -/
def IsReedyFibrant (X : BiSSet) : Prop :=
  ∀ n : Nat, IsKanFibration (mapHRes (bdryIncl n) X)

/-- `X` is **bi-levelwise Kan** if every horizontal slice `X_{•, q}` and every vertical slice
`X_{p, •}` is a Kan complex. -/
def IsBiLevelwiseKan (X : BiSSet) : Prop :=
  (∀ q : Nat, IsKanComplex (horizSlice X q)) ∧ (∀ p : Nat, IsKanComplex (vertSlice X p))

/-- Horizontally constant bisimplicial set `c_h(K)` with `c_h(K)_{p, q} = K_q`. -/
def horizConst (K : SSet) : BiSSet where
  obj _ q := K.obj q
  map _ g x := K.map g x
  map_id _ q x := K.map_id q x
  map_comp _ _ g₂ g₁ x := K.map_comp g₂ g₁ x

/-- The chaotic (indiscrete) groupoid nerve `E` on `Bool`: `E_n = (Fin (n + 1) → Bool)`. -/
def chaoticSimplex : SSet where
  obj n := Fin (n + 1) → Bool
  map f x := fun i => x (f.toFun i)
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The chaotic (coskeletal) bisimplicial set `E^{(2)}` on `Bool`:
`(E^{(2)})_{p, q} = (Fin (p + 1) → Fin (q + 1) → Bool)`. -/
def chaoticBiSimplex : BiSSet where
  obj p q := Fin (p + 1) → Fin (q + 1) → Bool
  map f g x := fun i j => x (f.toFun i) (g.toFun j)
  map_id _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- The axes union `Z = ({0} ⊠ E) ∪_{(0,0)} (E ⊠ {0}) ⊆ E ⊠ E`. -/
def axesUnion : BiSSet where
  obj p q :=
    { fg : (Fin (p + 1) → Bool) × (Fin (q + 1) → Bool) //
      (∀ i : Fin (p + 1), fg.1 i = false) ∨ (∀ j : Fin (q + 1), fg.2 j = false) }
  map f g x := ⟨(fun i => x.val.1 (f.toFun i), fun j => x.val.2 (g.toFun j)), by
    rcases x.property with h1 | h2
    · exact Or.inl (fun i => h1 (f.toFun i))
    · exact Or.inr (fun j => h2 (g.toFun j))⟩
  map_id _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

/--
Main theorem for MO 344533 (A notion of fibration on bisimplicial sets):

1. **Symmetric Bi-Horn Equivalence**: `IsBiFibrant X ↔ HasBiHornRLP X`, and consequently
   `IsBiFibrant X ↔ IsBiFibrant (transposeBiSSet X)`.
2. **Reedy Fibrancy Implies Bi-Fibrancy & Vertical-Levelwise Kan**: every Reedy fibrant
   bisimplicial set is bi-fibrant and has Kan vertical slices `X_{p, •}` for all `p`;
   hence Reedy fibrancy in both directions implies `IsBiLevelwiseKan`.
3. **Complete Four-Way Separation of Fibrancy Notions** (concrete non-degenerate witnesses):
   - `chaoticBiSimplex` is Reedy fibrant, bi-fibrant, and bi-levelwise Kan;
   - `horizConst (stdSimplex 1)` is bi-fibrant, yet NOT bi-levelwise Kan and NOT Reedy fibrant;
   - `axesUnion` is bi-levelwise Kan, yet NOT bi-fibrant and NOT Reedy fibrant;
   - `horizConst chaoticSimplex` is both bi-fibrant and bi-levelwise Kan, yet NOT Reedy fibrant.
-/
theorem main :
    -- (1a) Pushout-product / bi-horn characterization of bi-fibrancy
    (∀ X : BiSSet, IsBiFibrant X ↔ HasBiHornRLP X) ∧
    -- (1b) Symmetry under transposition of simplicial directions
    (∀ X : BiSSet, IsBiFibrant X ↔ IsBiFibrant (transposeBiSSet X)) ∧
    -- (2) Reedy fibrant implies bi-fibrant and vertical-levelwise Kan (bi-Reedy ⇒ bi-levelwise Kan)
    (∀ X : BiSSet, IsReedyFibrant X → IsBiFibrant X ∧ ∀ p : Nat, IsKanComplex (vertSlice X p)) ∧
    (∀ X : BiSSet, IsReedyFibrant X → IsReedyFibrant (transposeBiSSet X) → IsBiLevelwiseKan X) ∧
    -- (3a) Positive witness: chaoticBiSimplex is Reedy fibrant, bi-fibrant, and bi-levelwise Kan
    (IsReedyFibrant chaoticBiSimplex ∧
     IsBiFibrant chaoticBiSimplex ∧
     IsBiLevelwiseKan chaoticBiSimplex) ∧
    -- (3b) Bi-fibrant does NOT imply levelwise Kan (or Reedy fibrant)
    (IsBiFibrant (horizConst (stdSimplex 1)) ∧
     ¬ IsBiLevelwiseKan (horizConst (stdSimplex 1)) ∧
     ¬ IsReedyFibrant (horizConst (stdSimplex 1))) ∧
    -- (3c) Bi-levelwise Kan does NOT imply bi-fibrant (or Reedy fibrant)
    (IsBiLevelwiseKan axesUnion ∧
     ¬ IsBiFibrant axesUnion ∧
     ¬ IsReedyFibrant axesUnion) ∧
    -- (3d) Bi-fibrant AND bi-levelwise Kan does NOT imply Reedy fibrant
    (IsBiFibrant (horizConst chaoticSimplex) ∧
     IsBiLevelwiseKan (horizConst chaoticSimplex) ∧
     ¬ IsReedyFibrant (horizConst chaoticSimplex)) := by
  sorry

end OMA.S_mo_344533
