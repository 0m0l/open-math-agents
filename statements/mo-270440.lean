import Mathlib.Init

/-!
# Unaugmentable Cosimplicial Simplicial Sheaves and the Realization Functor (MO 270440)

We formalize from first principles the Morel–Voevodsky realization coend bifunctor
`⊗_{Δᵒᵖ} : sSet × sSet^Δ → sSet` (the point-site specialization `C = *` of
`sSh(C) × sSh(C)^Δ → sSh(C)`), together with unaugmentability, Reedy latching objects,
simplicial homotopy equivalences, and `π₀`, and prove that `⊗_{Δᵒᵖ}` is **NOT** a
left Quillen bifunctor (for the Kan–Quillen / `Δ¹`-local model structure on `sSet` and
the Reedy model structure on `sSet^Δ`):

1. **Unaugmentability Characterization**:
   A cosimplicial simplicial set `D•` is unaugmentable (`(d⁰, d¹) : D⁰ ⨿ D⁰ → D¹` is
   a monomorphism) if and only if the equalizer of `d⁰, d¹ : D⁰ ⇉ D¹` is empty.
2. **Representable & Boundary/Latching Identifications of `⊗_{Δᵒᵖ}`**:
   - `Δⁿ ⊗_{Δᵒᵖ} D• ≅ Dⁿ` naturally in `[n] ∈ Δ` and `D• ∈ sSet^Δ`.
   - `∂Δⁿ ⊗_{Δᵒᵖ} D• ≅ Lₙ(D•)` (the `n`-th Reedy latching object of `D•`), intertwining
     the pushout-product `(∂Δⁿ ↪ Δⁿ) □ (∅ → D•)` with the `n`-th latching map
     `Lₙ(D•) → Dⁿ`.
3. **Refutation (Not a Left Quillen Bifunctor)**:
   The discrete 0-skeleton cosimplicial simplicial set `sk0Simplex` (`(Dⁿ)ₖ = Fin (n + 1)`)
   is both **unaugmentable** and **Reedy cofibrant** (`Lₙ(D•) → Dⁿ` is a monomorphism for
   all `n`), and `d¹ : Δ⁰ ↪ Δ¹` is a **trivial cofibration** (monomorphism and simplicial
   homotopy equivalence). Yet their pushout-product `|d¹|_{sk0Simplex} : |Δ⁰| → |Δ¹|`
   is isomorphic to `{0} ↪ {0, 1}`, which fails to induce a bijection on `π₀` (and is not
   a simplicial homotopy equivalence).
4. **Homotopical-Constancy Obstruction & Positive Contrast with `Δ•`**:
   - If `- ⊗_{Δᵒᵖ} D•` sends every vertex inclusion `Δ⁰ ↪ Δⁿ` to a `π₀`-bijection, then
     every cosimplicial structure map `D^α : Dᵐ → Dⁿ` must be a `π₀`-bijection.
   - By contrast, the standard cosimplicial simplex `cosimpStdSimplex` (`Dⁿ = Δⁿ`) is
     unaugmentable and Reedy cofibrant, and `- ⊗_{Δᵒᵖ} Δ•` is naturally isomorphic to
     the identity functor on `sSet`.
-/

namespace OMA.S_mo_270440

/-- Bijectivity predicate for functions between types. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-! ## Section 1: The Simplex Category Δ -/

/-- Monotone maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) :
    SimplexMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Constant vertex `0` in `Δ¹` at level `n`. -/
def SimplexMap.constZero (n : Nat) : SimplexMap n 1 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- Constant vertex `1` in `Δ¹` at level `n`. -/
def SimplexMap.constOne (n : Nat) : SimplexMap n 1 where
  toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩
  mono := fun _ _ _ => Nat.le_refl 1

/-- Coface map `d^i : [n] → [n + 1]` skipping `i : Fin (n + 2)`. -/
def SimplexMap.face {n : Nat} (i : Fin (n + 2)) : SimplexMap n (n + 1) where
  toFun := fun j =>
    if h : j.val < i.val then
      ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩
    else
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  mono := fun j₁ j₂ hj => by
    by_cases h1 : j₁.val < i.val <;> by_cases h2 : j₂.val < i.val
    · simp only [h1, h2, ↓reduceDIte]; exact hj
    · simp only [h1, h2, ↓reduceDIte]; exact Nat.le_trans hj (Nat.le_succ _)
    · exfalso; exact h1 (Nat.lt_of_le_of_lt hj h2)
    · simp only [h1, h2, ↓reduceDIte]; exact Nat.succ_le_succ hj

/-- Vertex map `[0] → [n]` selecting `v : Fin (n + 1)`. -/
def SimplexMap.vertex {n : Nat} (v : Fin (n + 1)) : SimplexMap 0 n where
  toFun := fun _ => v
  mono := fun _ _ _ => Nat.le_refl v.val

/-- Strictly increasing predicate for a morphism in `Δ` (an injective / face morphism). -/
def SimplexMap.IsStrictMono {m n : Nat} (α : SimplexMap m n) : Prop :=
  ∀ i j : Fin (m + 1), i.val < j.val → (α.toFun i).val < (α.toFun j).val

/-! ## Section 2: Simplicial Sets, Homotopies, and `π₀` -/

/-- A simplicial set `Δᵒᵖ → Type`. -/
structure SimpSet where
  level : Nat → Type
  reindex : ∀ {m n : Nat}, SimplexMap m n → level n → level m
  reindex_id : ∀ {n : Nat} (x : level n), reindex (SimplexMap.id n) x = x
  reindex_comp : ∀ {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) (x : level n),
    reindex (SimplexMap.comp g f) x = reindex f (reindex g x)

/-- A morphism of simplicial sets. -/
structure SimpSetMap (X Y : SimpSet) where
  app : ∀ n : Nat, X.level n → Y.level n
  nat : ∀ {m n : Nat} (α : SimplexMap m n) (x : X.level n),
    app m (X.reindex α x) = Y.reindex α (app n x)

/-- Identity morphism of simplicial sets. -/
def SimpSetMap.id (X : SimpSet) : SimpSetMap X X where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of morphisms of simplicial sets. -/
def SimpSetMap.comp {X Y Z : SimpSet} (g : SimpSetMap Y Z) (f : SimpSetMap X Y) :
    SimpSetMap X Z where
  app := fun n x => g.app n (f.app n x)
  nat := fun α x => by rw [f.nat, g.nat]

/-- Strict isomorphism in `sSet`. -/
structure SimpSetIso (X Y : SimpSet) where
  toFun : SimpSetMap X Y
  invFun : SimpSetMap Y X
  left_inv : SimpSetMap.comp invFun toFun = SimpSetMap.id X
  right_inv : SimpSetMap.comp toFun invFun = SimpSetMap.id Y

/-- A monomorphism (cofibration in the Kan–Quillen / `I`-local model structure) of simplicial sets. -/
def IsMono {X Y : SimpSet} (f : SimpSetMap X Y) : Prop :=
  ∀ (n : Nat) (x y : X.level n), f.app n x = f.app n y → x = y

/-- Standard `n`-simplex `Δⁿ` as a simplicial set. -/
def stdSimplex (n : Nat) : SimpSet where
  level := fun k => SimplexMap k n
  reindex := fun α σ => SimplexMap.comp σ α
  reindex_id := fun _ => rfl
  reindex_comp := fun _ _ _ => rfl

/-- Functorial action `Δᵐ → Δⁿ` of `α : [m] → [n]`. -/
def stdSimplexMap {m n : Nat} (α : SimplexMap m n) :
    SimpSetMap (stdSimplex m) (stdSimplex n) where
  app := fun _ σ => SimplexMap.comp α σ
  nat := fun _ _ => rfl

/-- Boundary `∂Δⁿ` of the standard `n`-simplex: all non-surjective maps `[k] → [n]`. -/
def boundarySimplex (n : Nat) : SimpSet where
  level := fun k => { σ : SimplexMap k n // ¬ Function.Surjective σ.toFun }
  reindex := fun α σ =>
    ⟨SimplexMap.comp σ.1 α, fun hsurj =>
      σ.2 (fun y =>
        let ⟨i, hi⟩ := hsurj y
        ⟨α.toFun i, hi⟩)⟩
  reindex_id := fun _ => rfl
  reindex_comp := fun _ _ _ => rfl

/-- Canonical boundary inclusion `∂Δⁿ ↪ Δⁿ`. -/
def boundaryIncl (n : Nat) : SimpSetMap (boundarySimplex n) (stdSimplex n) where
  app := fun _ σ => σ.1
  nat := fun _ _ => rfl

/-- A simplicial homotopy `H : X × Δ¹ → Y` from `f` (at `0`) to `g` (at `1`). -/
structure SimpHomotopy {X Y : SimpSet} (f g : SimpSetMap X Y) where
  homotopy : ∀ n : Nat, X.level n → SimplexMap n 1 → Y.level n
  nat : ∀ {m n : Nat} (α : SimplexMap m n) (x : X.level n) (t : SimplexMap n 1),
    homotopy m (X.reindex α x) (SimplexMap.comp t α) = Y.reindex α (homotopy n x t)
  at_zero : ∀ (n : Nat) (x : X.level n), homotopy n x (SimplexMap.constZero n) = f.app n x
  at_one : ∀ (n : Nat) (x : X.level n), homotopy n x (SimplexMap.constOne n) = g.app n x

/-- A simplicial homotopy equivalence between simplicial sets. -/
structure SimpHomotopyEquiv (X Y : SimpSet) where
  toFun : SimpSetMap X Y
  invFun : SimpSetMap Y X
  left_homotopy : SimpHomotopy (SimpSetMap.comp invFun toFun) (SimpSetMap.id X)
  right_homotopy : SimpHomotopy (SimpSetMap.comp toFun invFun) (SimpSetMap.id Y)

/-- Elementary 1-simplex path relation on 0-simplices of `X`. -/
def SimpEdge (X : SimpSet) (x y : X.level 0) : Prop :=
  ∃ e : X.level 1,
    X.reindex (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩) e = x ∧
    X.reindex (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩) e = y

/-- Set of connected components `π₀(X)` of a simplicial set `X`. -/
def pi0 (X : SimpSet) : Type :=
  Quot (SimpEdge X)

/-- Functorial action `π₀(f) : π₀(X) → π₀(Y)` of a simplicial set map `f : X → Y`. -/
def pi0Map {X Y : SimpSet} (f : SimpSetMap X Y) : pi0 X → pi0 Y :=
  Quot.lift (fun x => Quot.mk (SimpEdge Y) (f.app 0 x)) (fun x y ⟨e, h1, h0⟩ =>
    Quot.sound ⟨f.app 1 e,
      by rw [← f.nat, h1],
      by rw [← f.nat, h0]⟩)

/-! ## Section 3: Cosimplicial Simplicial Sets & Unaugmentability -/

/-- A cosimplicial simplicial set `D• : Δ → sSet`. -/
structure CosimpSimpSet where
  obj : Nat → SimpSet
  map : ∀ {m n : Nat}, SimplexMap m n → SimpSetMap (obj m) (obj n)
  map_id : ∀ n : Nat, map (SimplexMap.id n) = SimpSetMap.id (obj n)
  map_comp : ∀ {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m),
    map (SimplexMap.comp g f) = SimpSetMap.comp (map g) (map f)

/-- A morphism of cosimplicial simplicial sets `A• → B•`. -/
structure CosimpSimpMap (A B : CosimpSimpSet) where
  app : ∀ n : Nat, SimpSetMap (A.obj n) (B.obj n)
  nat : ∀ {m n : Nat} (α : SimplexMap m n),
    SimpSetMap.comp (app n) (A.map α) = SimpSetMap.comp (B.map α) (app m)

/-- A cosimplicial simplicial set `D•` is unaugmentable if `(d⁰, d¹) : D⁰ ⨿ D⁰ → D¹`
    is a monomorphism in `sSet`. -/
def IsUnaugmentable (D : CosimpSimpSet) : Prop :=
  ∀ (k : Nat) (u v : Sum ((D.obj 0).level k) ((D.obj 0).level k)),
    Sum.elim
      ((D.map (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩)).app k)
      ((D.map (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)).app k) u =
    Sum.elim
      ((D.map (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩)).app k)
      ((D.map (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)).app k) v →
    u = v

/-- The equalizer of `d⁰, d¹ : D⁰ ⇉ D¹` is empty. -/
def EmptyEqualizer (D : CosimpSimpSet) : Prop :=
  ∀ (k : Nat) (x : (D.obj 0).level k),
    (D.map (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩)).app k x ≠
    (D.map (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)).app k x

/-! ## Section 4: The Realization Coend Bifunctor `X ⊗_{Δᵒᵖ} D•` -/

/-- Generators of the coend `(X ⊗_{Δᵒᵖ} D•)ₖ = ∫^{[n] ∈ Δ} Xₙ × (Dⁿ)ₖ`. -/
def RealizeGen (X : SimpSet) (D : CosimpSimpSet) (k : Nat) : Type :=
  Σ n : Nat, X.level n × (D.obj n).level k

/-- Coend equivalence relation on `RealizeGen X D k`. -/
inductive RealizeRel (X : SimpSet) (D : CosimpSimpSet) (k : Nat) :
    RealizeGen X D k → RealizeGen X D k → Prop where
  | step {m n : Nat} (α : SimplexMap m n) (x : X.level n) (u : (D.obj m).level k) :
      RealizeRel X D k ⟨m, (X.reindex α x, u)⟩ ⟨n, (x, (D.map α).app k u)⟩

/-- Realization `|X|_{D•} = X ⊗_{Δᵒᵖ} D•` of a simplicial set `X` with respect to
    a cosimplicial simplicial set `D•`. -/
def Realize (X : SimpSet) (D : CosimpSimpSet) : SimpSet where
  level := fun k => Quot (RealizeRel X D k)
  reindex := fun {j k} β =>
    Quot.lift
      (fun g => Quot.mk (RealizeRel X D j) ⟨g.1, (g.2.1, (D.obj g.1).reindex β g.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step α x u =>
          have hnat := (D.map α).nat β u
          rw [← hnat]
          exact Quot.sound (RealizeRel.step α x ((D.obj _).reindex β u)))
  reindex_id := fun q => by
    induction q using Quot.ind with
    | _ g =>
      change Quot.mk (RealizeRel X D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex (SimplexMap.id _) g.2.2)⟩ =
             Quot.mk (RealizeRel X D _) g
      rw [(D.obj g.1).reindex_id]; rfl
  reindex_comp := fun β₁ β₂ q => by
    induction q using Quot.ind with
    | _ g =>
      change Quot.mk (RealizeRel X D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex (SimplexMap.comp β₁ β₂) g.2.2)⟩ =
             Quot.mk (RealizeRel X D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex β₂ ((D.obj g.1).reindex β₁ g.2.2))⟩
      rw [(D.obj g.1).reindex_comp]

/-- Left functoriality of `⊗_{Δᵒᵖ}` in `X : sSet`. -/
def realizeMapLeft {X Y : SimpSet} (f : SimpSetMap X Y) (D : CosimpSimpSet) :
    SimpSetMap (Realize X D) (Realize Y D) where
  app := fun k =>
    Quot.lift
      (fun g => Quot.mk (RealizeRel Y D k) ⟨g.1, (f.app g.1 g.2.1, g.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step α x u =>
          change Quot.mk (RealizeRel Y D k) ⟨_, (f.app _ (X.reindex α x), u)⟩ =
                 Quot.mk (RealizeRel Y D k) ⟨_, (f.app _ x, (D.map α).app k u)⟩
          rw [f.nat α x]
          exact Quot.sound (RealizeRel.step α (f.app _ x) u))
  nat := fun _ q => by
    induction q using Quot.ind with
    | _ _ => rfl

/-- Right functoriality of `⊗_{Δᵒᵖ}` in `D• : sSet^Δ`. -/
def realizeMapRight (X : SimpSet) {A B : CosimpSimpSet} (g : CosimpSimpMap A B) :
    SimpSetMap (Realize X A) (Realize X B) where
  app := fun k =>
    Quot.lift
      (fun p => Quot.mk (RealizeRel X B k) ⟨p.1, (p.2.1, (g.app p.1).app k p.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step α x u =>
          change Quot.mk (RealizeRel X B k) ⟨_, (X.reindex α x, (g.app _).app k u)⟩ =
                 Quot.mk (RealizeRel X B k) ⟨_, (x, (g.app _).app k ((A.map α).app k u))⟩
          have hnat : (g.app _).app k ((A.map α).app k u) = (B.map α).app k ((g.app _).app k u) := by
            have hc := g.nat α
            exact congrFun (congrFun (congrArg SimpSetMap.app hc) k) u
          rw [hnat]
          exact Quot.sound (RealizeRel.step α x ((g.app _).app k u)))
  nat := fun β q => by
    induction q using Quot.ind with
    | _ p =>
      change Quot.mk (RealizeRel X B _) ⟨p.1, (p.2.1, (g.app p.1).app _ ((A.obj p.1).reindex β p.2.2))⟩ =
             Quot.mk (RealizeRel X B _) ⟨p.1, (p.2.1, (B.obj p.1).reindex β ((g.app p.1).app _ p.2.2))⟩
      rw [(g.app p.1).nat β p.2.2]

/-! ## Section 5: Reedy Latching Objects `Lₙ(D•)` and Reedy Cofibrancy -/

/-- Generators of the `n`-th Reedy latching object `Lₙ(D•) = colim_{∂(Δ₊ ↓ [n])} Dᵐ`. -/
def LatchingGen (n : Nat) (D : CosimpSimpSet) (k : Nat) : Type :=
  Σ m : Nat, { ι : SimplexMap m n // m < n ∧ ι.IsStrictMono } × (D.obj m).level k

/-- Colimit relation for the `n`-th Reedy latching object `Lₙ(D•)`. -/
inductive LatchingRel (n : Nat) (D : CosimpSimpSet) (k : Nat) :
    LatchingGen n D k → LatchingGen n D k → Prop where
  | step {m₁ m₂ : Nat}
      (ι₁ : { ι : SimplexMap m₁ n // m₁ < n ∧ ι.IsStrictMono })
      (ι₂ : { ι : SimplexMap m₂ n // m₂ < n ∧ ι.IsStrictMono })
      (α : SimplexMap m₁ m₂)
      (hα : α.IsStrictMono)
      (hcomp : SimplexMap.comp ι₂.1 α = ι₁.1)
      (u : (D.obj m₁).level k) :
      LatchingRel n D k ⟨m₁, (ι₁, u)⟩ ⟨m₂, (ι₂, (D.map α).app k u)⟩

/-- The `n`-th Reedy latching object `Lₙ(D•)` of a cosimplicial simplicial set `D•`. -/
def LatchingObj (n : Nat) (D : CosimpSimpSet) : SimpSet where
  level := fun k => Quot (LatchingRel n D k)
  reindex := fun {j k} β =>
    Quot.lift
      (fun g => Quot.mk (LatchingRel n D j) ⟨g.1, (g.2.1, (D.obj g.1).reindex β g.2.2)⟩)
      (fun _ _ h => by
        cases h with
        | step ι₁ ι₂ α hα hcomp u =>
          have hnat := (D.map α).nat β u
          rw [← hnat]
          exact Quot.sound (LatchingRel.step ι₁ ι₂ α hα hcomp ((D.obj _).reindex β u)))
  reindex_id := fun q => by
    induction q using Quot.ind with
    | _ g =>
      change Quot.mk (LatchingRel n D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex (SimplexMap.id _) g.2.2)⟩ =
             Quot.mk (LatchingRel n D _) g
      rw [(D.obj g.1).reindex_id]; rfl
  reindex_comp := fun β₁ β₂ q => by
    induction q using Quot.ind with
    | _ g =>
      change Quot.mk (LatchingRel n D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex (SimplexMap.comp β₁ β₂) g.2.2)⟩ =
             Quot.mk (LatchingRel n D _) ⟨g.1, (g.2.1, (D.obj g.1).reindex β₂ ((D.obj g.1).reindex β₁ g.2.2))⟩
      rw [(D.obj g.1).reindex_comp]

/-- The `n`-th Reedy latching map `Lₙ(D•) → Dⁿ`. -/
def latchingMap (n : Nat) (D : CosimpSimpSet) : SimpSetMap (LatchingObj n D) (D.obj n) where
  app := fun k =>
    Quot.lift
      (fun g => (D.map g.2.1.1).app k g.2.2)
      (fun _ _ h => by
        cases h with
        | step ι₁ ι₂ α _ hcomp u =>
          have hmc := D.map_comp ι₂.1 α
          rw [hcomp] at hmc
          exact congrFun (congrFun (congrArg SimpSetMap.app hmc) k) u)
  nat := fun β q => by
    induction q using Quot.ind with
    | _ g => exact (D.map g.2.1.1).nat β g.2.2

/-- A cosimplicial simplicial set `D•` is Reedy cofibrant (for the injective / `I`-local
    model structure where cofibrations are monomorphisms) if every latching map
    `Lₙ(D•) → Dⁿ` is a monomorphism. -/
def IsReedyCofibrant (D : CosimpSimpSet) : Prop :=
  ∀ n : Nat, IsMono (latchingMap n D)

/-! ## Section 6: Counterexample `sk0Simplex` & Positive Contrast `cosimpStdSimplex` -/

/-- The discrete 0-skeleton cosimplicial simplicial set `sk₀(Δ•)` with `(Dⁿ)ₖ = Fin (n + 1)`
    (constant in simplicial degree `k`, functorial in `[n]` via `α.toFun`). -/
def sk0Simplex : CosimpSimpSet where
  obj := fun n =>
    { level := fun _ => Fin (n + 1)
      reindex := fun _ i => i
      reindex_id := fun _ => rfl
      reindex_comp := fun _ _ _ => rfl }
  map := fun α =>
    { app := fun _ i => α.toFun i
      nat := fun _ _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The standard cosimplicial simplex `Δ• : [n] ↦ Δⁿ`. -/
def cosimpStdSimplex : CosimpSimpSet where
  obj := stdSimplex
  map := fun α => stdSimplexMap α
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## Section 7: Main Theorem (MO 270440) -/

/-- Main Theorem (MO 270440 — Unaugmentable Cosimplicial Simplicial Sheaves & Realization):
    1. **Unaugmentability Equivalence**: `D•` is unaugmentable iff `eq(d⁰, d¹) = ∅`.
    2. **Representable & Latching Identifications**:
       - `Δⁿ ⊗_{Δᵒᵖ} D• ≅ Dⁿ` naturally in `[n] ∈ Δ` and `D• ∈ sSet^Δ`.
       - `∂Δⁿ ⊗_{Δᵒᵖ} D• ≅ Lₙ(D•)` intertwining `|∂Δⁿ ↪ Δⁿ|_{D•}` with `Lₙ(D•) → Dⁿ`.
    3. **Refutation (`⊗_{Δᵒᵖ}` is NOT a Left Quillen Bifunctor)**:
       - `sk0Simplex` is unaugmentable and Reedy cofibrant.
       - `d¹ : Δ⁰ ↪ Δ¹` is a trivial cofibration (monomorphism and simplicial homotopy
         equivalence).
       - Yet `|d¹|_{sk0Simplex} : |Δ⁰|_{sk0Simplex} → |Δ¹|_{sk0Simplex}` fails to induce
         a bijection on `π₀` and is not a simplicial homotopy equivalence.
    4. **Homotopical-Constancy Obstruction & Positive Contrast with `Δ•`**:
       - If `- ⊗_{Δᵒᵖ} D•` sends every vertex inclusion `Δ⁰ ↪ Δⁿ` to a `π₀`-bijection,
         then every cosimplicial structure map `D^α : Dᵐ → Dⁿ` is a `π₀`-bijection.
       - `cosimpStdSimplex` (`Δ•`) is unaugmentable and Reedy cofibrant, and
         `- ⊗_{Δᵒᵖ} Δ•` is naturally isomorphic to the identity functor on `sSet`. -/
theorem main :
    -- (1) Unaugmentability iff empty equalizer of d⁰, d¹
    (∀ D : CosimpSimpSet, IsUnaugmentable D ↔ EmptyEqualizer D) ∧
    -- (2) Representable and Reedy latching identifications of the realization coend
    (∃ e : ∀ (D : CosimpSimpSet) (n : Nat), SimpSetIso (Realize (stdSimplex n) D) (D.obj n),
      (∀ (D : CosimpSimpSet) {m n : Nat} (α : SimplexMap m n),
        SimpSetMap.comp (e D n).toFun (realizeMapLeft (stdSimplexMap α) D) =
          SimpSetMap.comp (D.map α) (e D m).toFun) ∧
      (∀ {A B : CosimpSimpSet} (g : CosimpSimpMap A B) (n : Nat),
        SimpSetMap.comp (e B n).toFun (realizeMapRight (stdSimplex n) g) =
          SimpSetMap.comp (g.app n) (e A n).toFun) ∧
      (∀ (D : CosimpSimpSet) (n : Nat),
        ∃ b : SimpSetIso (Realize (boundarySimplex n) D) (LatchingObj n D),
          SimpSetMap.comp (latchingMap n D) b.toFun =
            SimpSetMap.comp (e D n).toFun (realizeMapLeft (boundaryIncl n) D))) ∧
    -- (3) Refutation: ⊗_{Δᵒᵖ} is NOT a left Quillen bifunctor
    (IsUnaugmentable sk0Simplex ∧
     IsReedyCofibrant sk0Simplex ∧
     IsMono (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) ∧
     (∃ h : SimpHomotopyEquiv (stdSimplex 0) (stdSimplex 1),
        h.toFun = stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) ∧
     ¬ IsBijective
        (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
                                sk0Simplex)) ∧
     ¬ ∃ h : SimpHomotopyEquiv (Realize (stdSimplex 0) sk0Simplex)
                               (Realize (stdSimplex 1) sk0Simplex),
        h.toFun = realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
                                 sk0Simplex) ∧
    -- (4) Necessity of π₀-constancy & positive contrast with cosimpStdSimplex
    ((∀ D : CosimpSimpSet,
        (∀ (n : Nat) (v : Fin (n + 1)),
          IsBijective (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D))) →
        ∀ {m n : Nat} (α : SimplexMap m n), IsBijective (pi0Map (D.map α))) ∧
     IsUnaugmentable cosimpStdSimplex ∧
     IsReedyCofibrant cosimpStdSimplex ∧
     (∃ idIso : ∀ X : SimpSet, SimpSetIso (Realize X cosimpStdSimplex) X,
        ∀ {X Y : SimpSet} (f : SimpSetMap X Y),
          SimpSetMap.comp (idIso Y).toFun (realizeMapLeft f cosimpStdSimplex) =
            SimpSetMap.comp f (idIso X).toFun)) := by
  sorry

end OMA.S_mo_270440
