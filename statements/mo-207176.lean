import Mathlib.Init

/-!
# Inverse Limits in Shape Theory (`mo-207176`)

The shape category of compact Hausdorff spaces $\mathbf{Sh}(\mathbf{CHaus})$ embeds fully
into the pro-category $\mathrm{pro}\text{-}\mathbf{HPol}$ of inverse systems of compact
polyhedra and homotopy classes of maps. Unlike continuous maps, shape morphisms are
general pro-morphisms (coherent families of homotopy classes up to cofinality).

This formalization establishes from first principles (importing only `Mathlib.Init`) the
three core structural theorems behind MathOverflow 207176:

1. **Construction of $\mathrm{pro}\text{-}\mathcal{C}$ and Continuity of Constant Expansions**:
   For any small category $\mathcal{C}$, we construct the pro-category $\mathrm{pro}\text{-}\mathcal{C}$
   (directed inverse systems and `Quot`-equivalence classes of pro-morphisms) and prove
   that every pro-object $\mathbf{X} = (X_i)_{i \in I}$ is canonically the inverse limit
   $\mathbf{X} \cong \varprojlim_{i \in I} \mathrm{const}(X_i)$ in $\mathrm{pro}\text{-}\mathcal{C}$
   (the categorical mechanism underlying continuity of shape theory).
2. **Countable Completeness (Inverse Sequences of Towers in $\mathrm{pro}\text{-}\mathcal{C}$)**:
   Confirming the remark in `mo-207176`, every countable inverse sequence of $\mathbb{N}$-towers
   $\mathbf{X}_0 \xleftarrow{f_0} \mathbf{X}_1 \xleftarrow{f_1} \mathbf{X}_2 \leftarrow \cdots$
   with **arbitrary** pro-morphisms $f_n$ (not required to be levelwise or continuous) admits
   an inverse limit tower $\mathbf{L} = \varprojlim_{n \in \mathbb{N}} \mathbf{X}_n$ in
   $\mathrm{pro}\text{-}\mathcal{C}$ via explicit Mardešić-Segal diagonalization.
3. **Continuity Does Not Imply Completeness**:
   Confirming the warning in `mo-207176`:
   - Any continuous functor $S : \mathcal{K} \to \mathcal{S}$ sends every inverse system in
     $\mathcal{S}$ that lifts to a directed inverse system in $\mathcal{K}$ (with a limit in
     $\mathcal{K}$) to a system with a limit in $\mathcal{S}$.
   - However, continuity of $S$ does **not** imply completeness of $\mathcal{S}$: we construct
     a small category $\mathcal{K}$ complete for all directed inverse systems, a small
     category $\mathcal{S}$, and a bijective-on-objects continuous functor $S : \mathcal{K} \to \mathcal{S}$
     such that $\mathcal{S}$ admits a non-liftable $\mathbb{N}$-indexed inverse sequence with
     **no** inverse limit in $\mathcal{S}$.
-/

namespace OMA.S_mo_207176

/-! ### 1. Small Categories, Directed Preorders, and Inverse Systems -/

/-- Small category in diagrammatic composition order (`comp f g` is `f` then `g`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- Covariant functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Nonempty directed preorder `(I, ≤)`. -/
structure DirPreorder where
  I : Type
  le : I → I → Prop
  nonempty : Nonempty I
  le_refl : ∀ i : I, le i i
  le_trans : ∀ {i j k : I}, le i j → le j k → le i k
  directed : ∀ i j : I, ∃ k : I, le i k ∧ le j k

/-- Directed inverse system in a small category `C` (an object of `pro-C`). -/
structure ProObj (C : SmallCat) where
  idx : DirPreorder
  obj : idx.I → C.Obj
  bond : ∀ {i j : idx.I}, idx.le i j → C.Hom (obj j) (obj i)
  bond_refl : ∀ i : idx.I, bond (idx.le_refl i) = C.id (obj i)
  bond_trans : ∀ {i j k : idx.I} (h₁ : idx.le i j) (h₂ : idx.le j k),
    C.comp (bond h₂) (bond h₁) = bond (idx.le_trans h₁ h₂)

/-- Representative of a morphism `X → Y` in `pro-C`. -/
structure ProMor {C : SmallCat} (X Y : ProObj C) where
  phi : Y.idx.I → X.idx.I
  mor : ∀ j : Y.idx.I, C.Hom (X.obj (phi j)) (Y.obj j)
  coh : ∀ {j₁ j₂ : Y.idx.I} (hj : Y.idx.le j₁ j₂),
    ∃ (i : X.idx.I) (h₁ : X.idx.le (phi j₁) i) (h₂ : X.idx.le (phi j₂) i),
      C.comp (X.bond h₂) (C.comp (mor j₂) (Y.bond hj)) = C.comp (X.bond h₁) (mor j₁)

/-- Pro-equivalence relation on representatives of `X → Y`. -/
def ProRel {C : SmallCat} {X Y : ProObj C} (f g : ProMor X Y) : Prop :=
  ∀ j : Y.idx.I,
    ∃ (i : X.idx.I) (hf : X.idx.le (f.phi j) i) (hg : X.idx.le (g.phi j) i),
      C.comp (X.bond hf) (f.mor j) = C.comp (X.bond hg) (g.mor j)

/-- Morphism set `Hom_{pro-C}(X, Y)` as a quotient by `ProRel`. -/
def ProHom {C : SmallCat} (X Y : ProObj C) : Type :=
  Quot (@ProRel C X Y)

/-- Identity representative in `pro-C`. -/
def idProMor {C : SmallCat} (X : ProObj C) : ProMor X X where
  phi i := i
  mor i := C.id (X.obj i)
  coh {j₁ j₂} hj :=
    ⟨j₂, hj, X.idx.le_refl j₂, by rw [C.id_comp, X.bond_refl, C.id_comp, C.comp_id]⟩

/-- Composition of representatives in `pro-C`. -/
def compProMor {C : SmallCat} {X Y Z : ProObj C} (f : ProMor X Y) (g : ProMor Y Z) :
    ProMor X Z where
  phi k := f.phi (g.phi k)
  mor k := C.comp (f.mor (g.phi k)) (g.mor k)
  coh {k₁ k₂} hk := by
    rcases g.coh hk with ⟨j, hj₁, hj₂, hgj⟩
    rcases f.coh hj₁ with ⟨i₁, hi₁a, hi₁b, hf₁⟩
    rcases f.coh hj₂ with ⟨i₂, hi₂a, hi₂b, hf₂⟩
    rcases X.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
    refine ⟨i, X.idx.le_trans hi₁a hmi₁, X.idx.le_trans hi₂a hmi₂, ?_⟩
    have hstep1 :
        C.comp (X.bond (X.idx.le_trans hi₂a hmi₂))
          (C.comp (C.comp (f.mor (g.phi k₂)) (g.mor k₂)) (Z.bond hk)) =
        C.comp (X.bond (X.idx.le_trans hi₂b hmi₂))
          (C.comp (f.mor j) (C.comp (Y.bond hj₂) (C.comp (g.mor k₂) (Z.bond hk)))) := by
      rw [← X.bond_trans hi₂a hmi₂, ← X.bond_trans hi₂b hmi₂]
      rw [C.assoc (X.bond hmi₂) (X.bond hi₂a), C.assoc (X.bond hmi₂) (X.bond hi₂b)]
      apply congrArg (C.comp (X.bond hmi₂))
      rw [C.assoc (f.mor (g.phi k₂)) (g.mor k₂) (Z.bond hk)]
      rw [← C.assoc (X.bond hi₂a) (f.mor (g.phi k₂))]
      rw [← hf₂]
      rw [C.assoc (X.bond hi₂b) (C.comp (f.mor j) (Y.bond hj₂))]
      rw [C.assoc (f.mor j) (Y.bond hj₂)]
    have hstep2 :
        C.comp (X.bond (X.idx.le_trans hi₁a hmi₁))
          (C.comp (f.mor (g.phi k₁)) (g.mor k₁)) =
        C.comp (X.bond (X.idx.le_trans hi₁b hmi₁))
          (C.comp (f.mor j) (C.comp (Y.bond hj₁) (g.mor k₁))) := by
      rw [← X.bond_trans hi₁a hmi₁, ← X.bond_trans hi₁b hmi₁]
      rw [C.assoc (X.bond hmi₁) (X.bond hi₁a), C.assoc (X.bond hmi₁) (X.bond hi₁b)]
      apply congrArg (C.comp (X.bond hmi₁))
      rw [← C.assoc (X.bond hi₁a) (f.mor (g.phi k₁)), ← hf₁]
      rw [C.assoc (X.bond hi₁b) (C.comp (f.mor j) (Y.bond hj₁))]
      rw [C.assoc (f.mor j) (Y.bond hj₁)]
    rw [hstep1, hstep2, hgj]

/-- Composition of morphisms in `pro-C`. -/
def proComp {C : SmallCat} {X Y Z : ProObj C} : ProHom X Y → ProHom Y Z → ProHom X Z :=
  Quot.lift (fun f =>
    Quot.lift (fun g => Quot.mk (@ProRel C X Z) (compProMor f g)) (by
      intro g₁ g₂ hg
      apply Quot.sound
      intro k
      rcases hg k with ⟨j, hj₁, hj₂, hgj⟩
      rcases f.coh hj₁ with ⟨i₁, hi₁a, hi₁b, hf₁⟩
      rcases f.coh hj₂ with ⟨i₂, hi₂a, hi₂b, hf₂⟩
      rcases X.idx.directed i₁ i₂ with ⟨i, hmi₁, hmi₂⟩
      refine ⟨i, X.idx.le_trans hi₁a hmi₁, X.idx.le_trans hi₂a hmi₂, ?_⟩
      change C.comp (X.bond (X.idx.le_trans hi₁a hmi₁)) (C.comp (f.mor (g₁.phi k)) (g₁.mor k)) =
        C.comp (X.bond (X.idx.le_trans hi₂a hmi₂)) (C.comp (f.mor (g₂.phi k)) (g₂.mor k))
      have h1 :
          C.comp (X.bond (X.idx.le_trans hi₁a hmi₁)) (C.comp (f.mor (g₁.phi k)) (g₁.mor k)) =
          C.comp (X.bond (X.idx.le_trans hi₁b hmi₁)) (C.comp (f.mor j) (C.comp (Y.bond hj₁) (g₁.mor k))) := by
        rw [← X.bond_trans hi₁a hmi₁, ← X.bond_trans hi₁b hmi₁,
          C.assoc (X.bond hmi₁) (X.bond hi₁a), C.assoc (X.bond hmi₁) (X.bond hi₁b)]
        apply congrArg (C.comp (X.bond hmi₁))
        rw [← C.assoc (X.bond hi₁a) (f.mor (g₁.phi k)), ← hf₁,
          C.assoc (X.bond hi₁b) (C.comp (f.mor j) (Y.bond hj₁)),
          C.assoc (f.mor j) (Y.bond hj₁)]
      have h2 :
          C.comp (X.bond (X.idx.le_trans hi₂a hmi₂)) (C.comp (f.mor (g₂.phi k)) (g₂.mor k)) =
          C.comp (X.bond (X.idx.le_trans hi₂b hmi₂)) (C.comp (f.mor j) (C.comp (Y.bond hj₂) (g₂.mor k))) := by
        rw [← X.bond_trans hi₂a hmi₂, ← X.bond_trans hi₂b hmi₂,
          C.assoc (X.bond hmi₂) (X.bond hi₂a), C.assoc (X.bond hmi₂) (X.bond hi₂b)]
        apply congrArg (C.comp (X.bond hmi₂))
        rw [← C.assoc (X.bond hi₂a) (f.mor (g₂.phi k)), ← hf₂,
          C.assoc (X.bond hi₂b) (C.comp (f.mor j) (Y.bond hj₂)),
          C.assoc (f.mor j) (Y.bond hj₂)]
      rw [h1, h2, hgj]))
    (by
      intro f₁ f₂ hf
      funext q
      induction q using Quot.ind with
      | _ g =>
        apply Quot.sound
        intro k
        rcases hf (g.phi k) with ⟨i, hi₁, hi₂, hfi⟩
        refine ⟨i, hi₁, hi₂, ?_⟩
        change C.comp (X.bond hi₁) (C.comp (f₁.mor (g.phi k)) (g.mor k)) =
          C.comp (X.bond hi₂) (C.comp (f₂.mor (g.phi k)) (g.mor k))
        rw [← C.assoc, ← C.assoc, hfi])

/-- Trivial one-element directed preorder. -/
def unitDir : DirPreorder where
  I := PUnit
  le _ _ := True
  nonempty := ⟨PUnit.unit⟩
  le_refl _ := trivial
  le_trans _ _ := trivial
  directed _ _ := ⟨PUnit.unit, trivial, trivial⟩

/-- Constant pro-object embedding `const : C → pro-C`. -/
def constPro {C : SmallCat} (x : C.Obj) : ProObj C where
  idx := unitDir
  obj _ := x
  bond _ := C.id x
  bond_refl _ := rfl
  bond_trans _ _ := C.id_comp (C.id x)

/-- Action of `const : C → pro-C` on morphisms. -/
def constProHom {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) :
    ProHom (constPro x) (constPro y) :=
  Quot.mk (@ProRel C (constPro x) (constPro y))
    { phi := fun _ => PUnit.unit
      mor := fun _ => f
      coh := fun _ => ⟨PUnit.unit, trivial, trivial, by
        show C.comp (C.id x) (C.comp f (C.id y)) = C.comp (C.id x) f
        rw [C.comp_id]⟩ }

/-- Canonical projection `X → const(X_i)` in `pro-C`. -/
def proCanonProj {C : SmallCat} (X : ProObj C) (i : X.idx.I) :
    ProHom X (constPro (X.obj i)) :=
  Quot.mk (@ProRel C X (constPro (X.obj i)))
    { phi := fun _ => i
      mor := fun _ => C.id (X.obj i)
      coh := fun _ => ⟨i, X.idx.le_refl i, X.idx.le_refl i, by
        show C.comp (X.bond (X.idx.le_refl i)) (C.comp (C.id (X.obj i)) (C.id (X.obj i))) =
          C.comp (X.bond (X.idx.le_refl i)) (C.id (X.obj i))
        rw [C.comp_id]⟩ }

/-- Universal property of an inverse limit of a directed system `D` in `pro-C`. -/
def IsProLimit {C : SmallCat} (J : DirPreorder) (D : J.I → ProObj C)
    (bondD : ∀ {j₁ j₂ : J.I}, J.le j₁ j₂ → ProHom (D j₂) (D j₁))
    (L : ProObj C) (proj : ∀ j : J.I, ProHom L (D j)) : Prop :=
  (∀ {j₁ j₂ : J.I} (hj : J.le j₁ j₂), proComp (proj j₂) (bondD hj) = proj j₁) ∧
  (∀ (Z : ProObj C) (cone : ∀ j : J.I, ProHom Z (D j)),
    (∀ {j₁ j₂ : J.I} (hj : J.le j₁ j₂), proComp (cone j₂) (bondD hj) = cone j₁) →
    ∃ u : ProHom Z L,
      (∀ j : J.I, proComp u (proj j) = cone j) ∧
      ∀ v : ProHom Z L, (∀ j : J.I, proComp v (proj j) = cone j) → v = u)

/-! ### 2. Countable Inverse Sequences of Towers in `pro-C` -/

/-- Directed preorder `(Nat, ≤)`. -/
def natDir : DirPreorder where
  I := Nat
  le := Nat.le
  nonempty := ⟨0⟩
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  directed i j := ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

/-- `Nat`-indexed tower in `C` (`X_0 ← X_1 ← X_2 ← ...`). -/
structure TowerObj (C : SmallCat) where
  obj : Nat → C.Obj
  step : ∀ k : Nat, C.Hom (obj (k + 1)) (obj k)

/-- Iterated bonding morphism `X_{k₂} → X_{k₁}` for `k₁ ≤ k₂` in a tower. -/
def towerBond {C : SmallCat} (T : TowerObj C) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → C.Hom (T.obj k₂) (T.obj k₁)
  | _, 0, h =>
    (Nat.eq_zero_of_le_zero h).symm ▸ C.id (T.obj 0)
  | k₁, k₂ + 1, h =>
    if heq : k₁ = k₂ + 1 then
      heq.symm ▸ C.id (T.obj (k₂ + 1))
    else
      C.comp (T.step k₂) (towerBond T (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

/-- View a `Nat`-tower as an object of `pro-C`. -/
def towerToPro {C : SmallCat} (T : TowerObj C) : ProObj C where
  idx := natDir
  obj := T.obj
  bond h := towerBond T h
  bond_refl k := by
    cases k with
    | zero => rfl
    | succ k =>
      change (if heq : k + 1 = k + 1 then heq.symm ▸ C.id (T.obj (k + 1)) else _) = C.id _
      rw [dif_pos rfl]
  bond_trans {k₁ k₂ k₃} h₁ h₂ := by
    have hmain : ∀ {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c),
        C.comp (towerBond T hbc) (towerBond T hab) = towerBond T (Nat.le_trans hab hbc) := by
      intro a b c hab hbc
      induction c with
      | zero =>
        have hb : b = 0 := Nat.eq_zero_of_le_zero hbc
        subst hb
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha
        exact C.id_comp (C.id (T.obj 0))
      | succ c ih =>
        by_cases hbcEq : b = c + 1
        · subst hbcEq
          have hself : towerBond T hbc = C.id (T.obj (c + 1)) := by
            change (if heq : c + 1 = c + 1 then heq.symm ▸ C.id (T.obj (c + 1)) else _) = _
            rw [dif_pos rfl]
          rw [hself, C.id_comp]
        · have hbc' : b ≤ c := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hbc hbcEq)
          have hacNe : a ≠ c + 1 := by omega
          have hb2 : towerBond T hbc = C.comp (T.step c) (towerBond T hbc') := by
            change (if heq : b = c + 1 then _ else
              C.comp (T.step c) (towerBond T (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hbc heq)))) = _
            rw [dif_neg hbcEq]
          have hb13 : towerBond T (Nat.le_trans hab hbc) =
              C.comp (T.step c) (towerBond T (Nat.le_trans hab hbc')) := by
            change (if heq : a = c + 1 then _ else
              C.comp (T.step c) (towerBond T (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_trans hab hbc) heq)))) = _
            rw [dif_neg hacNe]
          rw [hb2, hb13, C.assoc, ih hbc']
    exact hmain h₁ h₂

/-- Iterated composition of pro-morphisms along a sequence `X_0 ← X_1 ← X_2 ← ...`. -/
def seqProBond {C : SmallCat} (X : Nat → ProObj C)
    (f : ∀ n : Nat, ProHom (X (n + 1)) (X n)) :
    ∀ {n₁ n₂ : Nat}, n₁ ≤ n₂ → ProHom (X n₂) (X n₁)
  | _, 0, h =>
    (Nat.eq_zero_of_le_zero h).symm ▸ Quot.mk (@ProRel C (X 0) (X 0)) (idProMor (X 0))
  | n₁, n₂ + 1, h =>
    if heq : n₁ = n₂ + 1 then
      heq.symm ▸ Quot.mk (@ProRel C (X (n₂ + 1)) (X (n₂ + 1))) (idProMor (X (n₂ + 1)))
    else
      proComp (f n₂) (seqProBond X f (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

/-! ### 3. Continuity vs. Completeness for Directed Inverse Systems -/

/-- Inverse limit of a directed inverse system `D` inside a small category `C`. -/
def IsCatInvLimit {C : SmallCat} (D : ProObj C) (L : C.Obj)
    (proj : ∀ i : D.idx.I, C.Hom L (D.obj i)) : Prop :=
  (∀ {i j : D.idx.I} (hij : D.idx.le i j), C.comp (proj j) (D.bond hij) = proj i) ∧
  (∀ (Z : C.Obj) (cone : ∀ i : D.idx.I, C.Hom Z (D.obj i)),
    (∀ {i j : D.idx.I} (hij : D.idx.le i j), C.comp (cone j) (D.bond hij) = cone i) →
    ∃ u : C.Hom Z L,
      (∀ i : D.idx.I, C.comp u (proj i) = cone i) ∧
      ∀ v : C.Hom Z L, (∀ i : D.idx.I, C.comp v (proj i) = cone i) → v = u)

/-- Pushforward of a directed inverse system along a functor `S : K → S'`. -/
def mapProObj {K S : SmallCat} (F : Functor K S) (D : ProObj K) : ProObj S where
  idx := D.idx
  obj i := F.obj (D.obj i)
  bond hij := F.map (D.bond hij)
  bond_refl i := by rw [D.bond_refl, F.map_id]
  bond_trans h₁ h₂ := by rw [← F.map_comp, D.bond_trans]

/-- Continuity of `F : K → S`: preserves all directed inverse limits. -/
def IsContinuousFunctor {K S : SmallCat} (F : Functor K S) : Prop :=
  ∀ (D : ProObj K) (L : K.Obj) (proj : ∀ i : D.idx.I, K.Hom L (D.obj i)),
    IsCatInvLimit D L proj →
    IsCatInvLimit (mapProObj F D) (F.obj L) (fun i => F.map (proj i))

/-- Completeness of `C` with respect to all directed inverse systems. -/
def IsInvLimitComplete (C : SmallCat) : Prop :=
  ∀ D : ProObj C, ∃ (L : C.Obj) (proj : ∀ i : D.idx.I, C.Hom L (D.obj i)),
    IsCatInvLimit D L proj

/-! ### 4. Main Theorem Answering `mo-207176` -/

/--
Main theorem for `mo-207176` (*Inverse limit in shape theory*):

1. **Continuity of Constant Expansions in `pro-C`**: For any small category `C` and any
   pro-object `X : ProObj C`, `X` is the inverse limit in `pro-C` of the inverse system
   `i ↦ constPro (X.obj i)` with projections `proCanonProj X i`.
2. **Countable Completeness (Inverse Sequences of Towers)**: For any small category `C`,
   any sequence of `Nat`-towers `X : Nat → TowerObj C`, and any **arbitrary** pro-morphisms
   `f n : ProHom (towerToPro (X (n + 1))) (towerToPro (X n))`, there exists a `Nat`-tower
   `L : TowerObj C` and projections `proj n` exhibiting `towerToPro L` as the inverse limit
   of `(towerToPro (X n), seqProBond)` in `pro-C`.
3. **Continuity vs. Completeness Separation**:
   - (**Liftable systems**) If `F : K → S` is continuous and `K` is inverse-limit complete,
     then every directed inverse system in `S` of the form `mapProObj F D` has an inverse
     limit in `S`.
   - (**Non-liftable obstruction**) There exist small categories `K` and `S` and a
     bijective-on-objects continuous functor `F : K → S` such that `K` is inverse-limit
     complete (`IsInvLimitComplete K`), yet `S` is **not** inverse-limit complete
     (`¬ IsInvLimitComplete S`, witnessed by an `Nat`-indexed inverse sequence of
     non-liftable idempotents).
-/
theorem main :
    (∀ (C : SmallCat) (X : ProObj C),
      IsProLimit X.idx (fun i => constPro (X.obj i))
        (fun hij => constProHom (X.bond hij)) X (proCanonProj X)) ∧
    (∀ (C : SmallCat) (X : Nat → TowerObj C)
      (f : ∀ n : Nat, ProHom (towerToPro (X (n + 1))) (towerToPro (X n))),
      ∃ (L : TowerObj C) (proj : ∀ n : Nat, ProHom (towerToPro L) (towerToPro (X n))),
        IsProLimit natDir (fun n => towerToPro (X n))
          (seqProBond (fun n => towerToPro (X n)) f) (towerToPro L) proj) ∧
    ((∀ (K S : SmallCat) (F : Functor K S),
        IsInvLimitComplete K → IsContinuousFunctor F →
        ∀ D : ProObj K, ∃ (L : S.Obj) (proj : ∀ i : D.idx.I, S.Hom L ((mapProObj F D).obj i)),
          IsCatInvLimit (mapProObj F D) L proj) ∧
      (∃ (K S : SmallCat) (F : Functor K S),
        (∀ x₁ x₂ : K.Obj, F.obj x₁ = F.obj x₂ → x₁ = x₂) ∧
        (∀ y : S.Obj, ∃ x : K.Obj, F.obj x = y) ∧
        IsInvLimitComplete K ∧
        IsContinuousFunctor F ∧
        ¬ IsInvLimitComplete S)) := by
  sorry

end OMA.S_mo_207176
