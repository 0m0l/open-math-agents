import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 345634:
"Relative Ext of Avramov-Martsinkovsky as a derived Hom"
https://mathoverflow.net/questions/345634

Formalization of the relative (Gorenstein / Positselski) derived category `D_G(R)` in which
Avramov–Martsinkovsky relative Ext groups `Ext^n_G(M, N)` are realized as Hom sets
`Hom_{D_G(R)}(M, N[n])`, together with its strict separation from both the ordinary derived
category `D(R)` (absolute Ext) and the stable module category `G_underline` (Tate cohomology):
1. **Resolution Independence (Comparison Theorem)**: In any homotopy category `K` equipped with
   a class of `G`-quasi-isomorphisms, any two `G`-proper resolutions `P → X` and `P' → X`
   (where `P, P'` are `G`-K-projective, i.e., post-composition with any `G`-qis is an
   equivalence) are uniquely isomorphic over `X` and yield equivalent Hom sets
   `Equiv (K.HomK P Y) (K.HomK P' Y)`.
2. **Relative Derived Category & Localization Functor `Q : K(R) → D_G(R)`**: Given a choice of
   `G`-proper resolutions `R`, defining `RelDerivedHom K R X Y := K.HomK (R.res X) (R.res Y)`
   yields a localization functor `Q` that strictly preserves identities and composition and
   sends every `G`-quasi-isomorphism `s : X → Y` to a two-sided isomorphism in `D_G(R)`.
3. **Avramov–Martsinkovsky Relative Ext as Derived Hom**: For any `G`-proper resolution
   `s : P → M`, the relative Ext group `RelExt K P n N := K.HomK P (K.shift n N)` is
   canonically equivalent to `RelDerivedHom K R M (K.shift n N)`. In particular, if `G` itself
   is `G`-K-projective (e.g., totally reflexive), then
   `Equiv (RelDerivedHom K R G (K.shift n N)) (K.HomK G (K.shift n N))`.
4. **Non-Degenerate Positive & Negative Witnesses (`R = 𝔽₂[x]/(x²)`, simple module `k`)**:
   - `DualNumRelModel` (`D_G(R)`, relative Ext): `Ext^0_G(k, k) ≃ 𝔽₂` (≥ 2 elements), while
     `Ext^{n+1}_G(k, k) = 0` (subsingleton) for all `n`.
   - `DualNumAbsModel` (`D(R)`, absolute Ext): `Ext^n_R(k, k) ≃ 𝔽₂` (≥ 2 elements) for all
     `n ≥ 0`, while negative-degree Hom `Hom(k[n+1], k)` is subsingleton (`= 0`).
   - `DualNumTateModel` (`G_underline`, Tate cohomology): both non-negative degrees `n ≥ 0` and
     negative degrees `Hom(k[n+1], k)` are non-trivial (`≃ 𝔽₂`, ≥ 2 elements), strictly
     separating `D_G(R)`, `D(R)`, and `G_underline`.
-/

namespace OMA.S_mo_345634

/-- Homotopy category `K(R)` equipped with a shift functor and a class of
`G`-quasi-isomorphisms (closed under identities and composition). -/
structure HomotopyCatWithRel where
  Obj : Type
  HomK : Obj → Obj → Type
  idK : ∀ X, HomK X X
  compK : ∀ {X Y Z}, HomK X Y → HomK Y Z → HomK X Z
  idK_compK : ∀ {X Y} (f : HomK X Y), compK (idK X) f = f
  compK_idK : ∀ {X Y} (f : HomK X Y), compK f (idK Y) = f
  compK_assoc : ∀ {W X Y Z} (f : HomK W X) (g : HomK X Y) (h : HomK Y Z),
    compK (compK f g) h = compK f (compK g h)
  shift : Nat → Obj → Obj
  shift_zero : ∀ X, shift 0 X = X
  IsGQis : ∀ {X Y}, HomK X Y → Prop
  gqis_id : ∀ X, IsGQis (idK X)
  gqis_comp : ∀ {X Y Z} {f : HomK X Y} {g : HomK Y Z},
    IsGQis f → IsGQis g → IsGQis (compK f g)

/-- Constructive `G`-K-projectivity witness (`P ∈ ⊥ K_{G-ac}`): post-composition with any
`G`-quasi-isomorphism `s : X → Y` is an equivalence `HomK P X ≃ HomK P Y`. -/
structure GProjWitness (K : HomotopyCatWithRel) (P : K.Obj) where
  postCompEquiv : ∀ {X Y : K.Obj} (s : K.HomK X Y), K.IsGQis s →
    Equiv (K.HomK P X) (K.HomK P Y)
  postCompEquiv_toFun : ∀ {X Y : K.Obj} (s : K.HomK X Y) (hs : K.IsGQis s) (f : K.HomK P X),
    (postCompEquiv s hs).toFun f = K.compK f s

/-- A `G`-proper left resolution of `X` in `K`: a `G`-K-projective object `P` together with
a `G`-quasi-isomorphism `aug : P → X`. -/
structure GProperRes (K : HomotopyCatWithRel) (X : K.Obj) where
  obj : K.Obj
  gproj : GProjWitness K obj
  aug : K.HomK obj X
  aug_gqis : K.IsGQis aug

/-- Global assignment of `G`-proper resolutions for all objects of `K`. -/
structure GResAssignment (K : HomotopyCatWithRel) where
  res : ∀ X : K.Obj, GProperRes K X

/-- Morphisms in the relative derived category `D_G(R)` modeled via `G`-proper resolutions. -/
def RelDerivedHom (K : HomotopyCatWithRel) (R : GResAssignment K) (X Y : K.Obj) : Type :=
  K.HomK (R.res X).obj (R.res Y).obj

/-- Composition in `D_G(R)`. -/
def relDerivedComp (K : HomotopyCatWithRel) (R : GResAssignment K) {X Y Z : K.Obj}
    (u : RelDerivedHom K R X Y) (v : RelDerivedHom K R Y Z) : RelDerivedHom K R X Z :=
  K.compK u v

/-- Identity in `D_G(R)`. -/
def relDerivedId (K : HomotopyCatWithRel) (R : GResAssignment K) (X : K.Obj) :
    RelDerivedHom K R X X :=
  K.idK (R.res X).obj

/-- Localization functor `Q : K(R) → D_G(R)` on morphisms: the unique lift of
`aug_X ∘ f : res(X) → Y` across the `G`-quasi-isomorphism `aug_Y : res(Y) → Y`. -/
def relLocMap (K : HomotopyCatWithRel) (R : GResAssignment K) {X Y : K.Obj}
    (f : K.HomK X Y) : RelDerivedHom K R X Y :=
  ((R.res X).gproj.postCompEquiv (R.res Y).aug (R.res Y).aug_gqis).invFun
    (K.compK (R.res X).aug f)

/-- Avramov–Martsinkovsky relative Ext computed from a `G`-proper resolution `P` of `M`:
`Ext^n_G(M, N) := Hom_K(P, N[n])`. -/
def RelExt (K : HomotopyCatWithRel) {M : K.Obj} (P : GProperRes K M)
    (n : Nat) (N : K.Obj) : Type :=
  K.HomK P.obj (K.shift n N)

/-! ### Concrete Non-Degenerate Witnesses on `R = 𝔽₂[x]/(x²)` -/

/-- Relative derived model `D_G(R)` for `R = 𝔽₂[x]/(x²)` on shifted copies `k[m]` (`m : Nat`):
since `k` is totally reflexive (`k ∈ G`), `Ext^0_G(k, k) ≃ 𝔽₂` and `Ext^n_G(k, k) = 0` for `n ≥ 1`. -/
def DualNumRelModel : HomotopyCatWithRel where
  Obj := Nat
  HomK m n := { b : Bool // m = n ∨ b = false }
  idK m := ⟨true, Or.inl rfl⟩
  compK {m k n} f g :=
    ⟨f.val && g.val, by
      cases hf : f.val with
      | false => right; rfl
      | true =>
        cases hg : g.val with
        | false => right; rfl
        | true =>
          left
          have h1 : m = k := by
            rcases f.property with h | h
            · exact h
            · rw [hf] at h; cases h
          have h2 : k = n := by
            rcases g.property with h | h
            · exact h
            · rw [hg] at h; cases h
          exact h1.trans h2⟩
  idK_compK f := by
    apply Subtype.ext
    exact Bool.true_and f.val
  compK_idK f := by
    apply Subtype.ext
    exact Bool.and_true f.val
  compK_assoc f g h := by
    apply Subtype.ext
    exact Bool.and_assoc f.val g.val h.val
  shift n m := m + n
  shift_zero m := Nat.add_zero m
  IsGQis f := f.val = true
  gqis_id _ := rfl
  gqis_comp hf hg := by
    change (_ && _) = true
    rw [hf, hg]
    rfl

/-- Canonical 0-step `G`-proper resolution assignment on `DualNumRelModel` (every `k[m]` is
already in `G`). -/
def DualNumRelRes : GResAssignment DualNumRelModel where
  res m := {
    obj := m
    gproj := {
      postCompEquiv := fun {x y} s hs => {
        toFun := fun f => DualNumRelModel.compK f s
        invFun := fun g =>
          ⟨g.val, by
            have hxy : x = y := by
              rcases s.property with h | h
              · exact h
              · rw [hs] at h; cases h
            rcases g.property with h | h
            · left; exact h.trans hxy.symm
            · right; exact h⟩
        left_inv := fun f => by
          apply Subtype.ext
          change (f.val && s.val) = f.val
          rw [hs]
          exact Bool.and_true f.val
        right_inv := fun g => by
          apply Subtype.ext
          change (g.val && s.val) = g.val
          rw [hs]
          exact Bool.and_true g.val
      }
      postCompEquiv_toFun := fun _ _ _ => rfl
    }
    aug := DualNumRelModel.idK m
    aug_gqis := rfl
  }

/-- Ordinary (absolute) derived model `D(R)` for `R = 𝔽₂[x]/(x²)` on `k[m]`:
`Ext^{n-m}_R(k, k) ≃ 𝔽₂` for all `m ≤ n`, and `0` for `m > n`. -/
def DualNumAbsModel : HomotopyCatWithRel where
  Obj := Nat
  HomK m n := { b : Bool // m ≤ n ∨ b = false }
  idK m := ⟨true, Or.inl (Nat.le_refl m)⟩
  compK {m k n} f g :=
    ⟨f.val && g.val, by
      cases hf : f.val with
      | false => right; rfl
      | true =>
        cases hg : g.val with
        | false => right; rfl
        | true =>
          left
          have h1 : m ≤ k := by
            rcases f.property with h | h
            · exact h
            · rw [hf] at h; cases h
          have h2 : k ≤ n := by
            rcases g.property with h | h
            · exact h
            · rw [hg] at h; cases h
          exact Nat.le_trans h1 h2⟩
  idK_compK f := by
    apply Subtype.ext
    exact Bool.true_and f.val
  compK_idK f := by
    apply Subtype.ext
    exact Bool.and_true f.val
  compK_assoc f g h := by
    apply Subtype.ext
    exact Bool.and_assoc f.val g.val h.val
  shift n m := m + n
  shift_zero m := Nat.add_zero m
  IsGQis {m n} f := m = n ∧ f.val = true
  gqis_id _ := ⟨rfl, rfl⟩
  gqis_comp hf hg := ⟨hf.1.trans hg.1, by change (_ && _) = true; rw [hf.2, hg.2]; rfl⟩

/-- Stable module category / Tate cohomology model `G_underline` for `R = 𝔽₂[x]/(x²)` on `k[m]`:
`Ext_hat^{n-m}_R(k, k) ≃ 𝔽₂` in ALL degrees (positive, zero, and negative). -/
def DualNumTateModel : HomotopyCatWithRel where
  Obj := Nat
  HomK _ _ := Bool
  idK _ := true
  compK f g := f && g
  idK_compK f := Bool.true_and f
  compK_idK f := Bool.and_true f
  compK_assoc f g h := Bool.and_assoc f g h
  shift n m := m + n
  shift_zero m := Nat.add_zero m
  IsGQis {m n} f := m = n ∧ f = true
  gqis_id _ := ⟨rfl, rfl⟩
  gqis_comp hf hg := ⟨hf.1.trans hg.1, by rw [hf.2, hg.2]; rfl⟩

/--
Main theorem answering MathOverflow 345634 (*Relative Ext of Avramov-Martsinkovsky as a derived Hom*):
1. **Resolution Independence**: Any two `G`-proper resolutions `P, P'` of `X` yield canonically
   equivalent Hom sets `Equiv (K.HomK P.obj Y) (K.HomK P'.obj Y)`.
2. **Relative Derived Localization Functor `Q : K(R) → D_G(R)`**:
   - `Q` strictly preserves identities (`relLocMap K R (K.idK X) = relDerivedId K R X`) and
     composition (`relLocMap K R (K.compK f g) = relDerivedComp K R (relLocMap K R f) (relLocMap K R g)`);
   - `Q` inverts every `G`-quasi-isomorphism `s : X → Y` (there exists a two-sided inverse
     `v : RelDerivedHom K R Y X` in `D_G(R)`).
3. **Avramov–Martsinkovsky Relative Ext as Derived Hom**:
   For any `G`-proper resolution `P` of `M`, any `n : Nat`, and any `N : K.Obj`,
   `Nonempty (Equiv (RelExt K P n N) (RelDerivedHom K R M (K.shift n N)))`.
   Moreover, if `G` is itself `G`-K-projective (`GProjWitness K G`), then
   `Nonempty (Equiv (RelDerivedHom K R G (K.shift n N)) (K.HomK G (K.shift n N)))`.
4. **Non-Degenerate Separation of `D_G(R)`, `D(R)`, and `G_underline` on `R = 𝔽₂[x]/(x²)`**:
   - In `DualNumRelModel` (`D_G(R)`): degree-0 Hom `RelDerivedHom ... 0 (0 + 0)` has ≥ 2 distinct
     elements, while every positive-degree Hom `RelDerivedHom ... 0 (0 + (n + 1))` is subsingleton (`= 0`);
   - In `DualNumAbsModel` (`D(R)`): every non-negative degree `HomK 0 (0 + n)` has ≥ 2 distinct
     elements, while every negative degree `HomK (n + 1) 0` is subsingleton (`= 0`);
   - In `DualNumTateModel` (`G_underline`): both non-negative `HomK 0 (0 + n)` and negative
     `HomK (n + 1) 0` have ≥ 2 distinct elements.
-/
theorem main :
    (∀ (K : HomotopyCatWithRel) (X Y : K.Obj) (P P' : GProperRes K X),
       Nonempty (Equiv (K.HomK P.obj Y) (K.HomK P'.obj Y))) ∧
    (∀ (K : HomotopyCatWithRel) (R : GResAssignment K),
       (∀ X : K.Obj, relLocMap K R (K.idK X) = relDerivedId K R X) ∧
       (∀ {X Y Z : K.Obj} (f : K.HomK X Y) (g : K.HomK Y Z),
          relLocMap K R (K.compK f g) =
          relDerivedComp K R (relLocMap K R f) (relLocMap K R g)) ∧
       (∀ {X Y : K.Obj} (s : K.HomK X Y), K.IsGQis s →
          ∃ v : RelDerivedHom K R Y X,
            relDerivedComp K R (relLocMap K R s) v = relDerivedId K R X ∧
            relDerivedComp K R v (relLocMap K R s) = relDerivedId K R Y)) ∧
    (∀ (K : HomotopyCatWithRel) (R : GResAssignment K) (M N : K.Obj)
       (P : GProperRes K M) (n : Nat),
       Nonempty (Equiv (RelExt K P n N) (RelDerivedHom K R M (K.shift n N)))) ∧
    (∀ (K : HomotopyCatWithRel) (R : GResAssignment K) (G N : K.Obj)
       (_w : GProjWitness K G) (n : Nat),
       Nonempty (Equiv (RelDerivedHom K R G (K.shift n N)) (K.HomK G (K.shift n N)))) ∧
    ((∃ u v : RelDerivedHom DualNumRelModel DualNumRelRes (0 : Nat) (DualNumRelModel.shift 0 (0 : Nat)), u ≠ v) ∧
     (∀ (n : Nat) (u v : RelDerivedHom DualNumRelModel DualNumRelRes (0 : Nat)
        (DualNumRelModel.shift (n + 1) (0 : Nat))), u = v) ∧
     (∀ n : Nat, ∃ u v : DualNumAbsModel.HomK (0 : Nat) (DualNumAbsModel.shift n (0 : Nat)), u ≠ v) ∧
     (∀ (n : Nat) (u v : DualNumAbsModel.HomK ((n + 1 : Nat)) (0 : Nat)), u = v) ∧
     (∀ n : Nat, ∃ u v : DualNumTateModel.HomK (0 : Nat) (DualNumTateModel.shift n (0 : Nat)), u ≠ v) ∧
     (∀ n : Nat, ∃ u v : DualNumTateModel.HomK ((n + 1 : Nat)) (0 : Nat), u ≠ v)) := by
  sorry

end OMA.S_mo_345634
