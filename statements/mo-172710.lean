import Mathlib.Logic.Basic

/-!
# MathOverflow 172710: Preservation of Čech-Nerve Colimits of Fibration Covers under Localization of a Category of Fibrant Objects

We formalize from first principles (following K. S. Brown, *Abstract Homotopy Theory
and Generalized Sheaf Cohomology*, Trans. AMS 1973, and Dugger–Hollander–Isaksen,
*Hypercovers and Simplicial Presheaves*, 2004):

1. **Ken Brown's Factorization Lemma** in any category of fibrant objects `(C, W, F)`:
   every morphism `u : A → B` factors as `u = p ∘ i` where `p ∈ F`, `i ∈ W`, and `i`
   is a section of an acyclic fibration `r ∈ F ∩ W` (`r ∘ i = id_A`), with `p ∈ F ∩ W`
   whenever `u ∈ W`.
2. **Untruncated Čech Nerve of a Fibration Cover**: for any fibration `f : U → B`
   (`f ∈ F`) in a category of fibrant objects `C`, the iterated fiber products
   `Č_n(f) = U ×_B ⋯ ×_B U` (`n + 1` factors) assemble into an augmented simplicial
   object `Č_•(f) → B` whose face maps `d_i` and degeneracy maps `s_j` satisfy all
   five simplicial identities strictly in all degrees `n ∈ ℕ`.
3. **Preservation Conditions under Localization**: for any functor `L : C → D`:
   - *(Split / sectioned fibration cover)*: if `f : U → B` admits a section `s : B → U`
     in `C`, then `Č_•(f) → B` admits a strict extra degeneracy `s_{-1}` and `L(B)` is
     strictly the colimit of `L(Č_•(f))` in `D` (absolute preservation).
   - *(Acyclic fibration cover)*: if `f ∈ F ∩ W`, then every augmentation `ε_n`, face
     map `d_i`, and degeneracy map `s_j` lies in `W`, and for every functor `L : C → D`
     inverting `W`, `L(B)` is strictly the colimit of `L(Č_•(f))` in `D`.
   - *(Homotopy-split cover)*: if `f` admits a section up to a weak equivalence
     `w : B' → B` (`w ∈ W`, `f ∘ g = w`) and `L : C → D` inverts `W` and preserves the
     Čech pullbacks, then `L(B)` is strictly the colimit of `L(Č_•(f))` in `D`.
4. **Sharpness Counterexample**: there exists a category of fibrant objects `(C, W, F)`,
   a fibration `f : U → B` whose Čech nerve has colimit `B` strictly in `C`
   (subcanonical cover), and a pullback-preserving functor `L : C → D` inverting `W`
   such that `L(B)` is *not* the colimit of `L(Č_•(f))` in `D`.
-/

namespace OMA.S_mo_172710

/-- A (locally small) category with objects in `Type 1` and hom-sets in `Type 0`. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Predicate that a morphism `f : X → Y` is an isomorphism in `C`. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Universal property of a pullback square `f ∘ fst = g ∘ snd` in `C`. -/
def IsPullback (C : Cat) {P X Y Z : C.Obj}
    (f : C.Hom X Z) (g : C.Hom Y Z) (fst : C.Hom P X) (snd : C.Hom P Y) : Prop :=
  C.comp f fst = C.comp g snd ∧
  ∀ (W : C.Obj) (u : C.Hom W X) (v : C.Hom W Y),
    C.comp f u = C.comp g v →
    ∃ h : C.Hom W P, C.comp fst h = u ∧ C.comp snd h = v ∧
      ∀ h' : C.Hom W P, C.comp fst h' = u → C.comp snd h' = v → h' = h

/-- Chosen pullback data for a cospan `X -f-> Z <-g- Y` in `C`. -/
structure PullbackData (C : Cat) {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) where
  P : C.Obj
  fst : C.Hom P X
  snd : C.Hom P Y
  comm : C.comp f fst = C.comp g snd
  lift : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y),
    C.comp f u = C.comp g v → C.Hom W P
  fst_lift : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp f u = C.comp g v),
    C.comp fst (lift u v h) = u
  snd_lift : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp f u = C.comp g v),
    C.comp snd (lift u v h) = v
  uniq : ∀ {W : C.Obj} {h₁ h₂ : C.Hom W P},
    C.comp fst h₁ = C.comp fst h₂ → C.comp snd h₁ = C.comp snd h₂ → h₁ = h₂

/-- Chosen binary product data for `X` and `Y` in `C`. -/
structure ProdData (C : Cat) (X Y : C.Obj) where
  P : C.Obj
  fst : C.Hom P X
  snd : C.Hom P Y
  pair : ∀ {W : C.Obj}, C.Hom W X → C.Hom W Y → C.Hom W P
  fst_pair : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y), C.comp fst (pair u v) = u
  snd_pair : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y), C.comp snd (pair u v) = v
  uniq : ∀ {W : C.Obj} {h₁ h₂ : C.Hom W P},
    C.comp fst h₁ = C.comp fst h₂ → C.comp snd h₁ = C.comp snd h₂ → h₁ = h₂

/-- A Category of Fibrant Objects (K. S. Brown, 1973): a category with terminal object,
    finite products, weak equivalences `W`, fibrations `F`, pullbacks along fibrations
    preserving `F` and `F ∩ W`, and path object factorizations of diagonals. -/
structure CFO where
  cat : Cat
  W : ∀ {X Y : cat.Obj}, cat.Hom X Y → Prop
  F : ∀ {X Y : cat.Obj}, cat.Hom X Y → Prop
  term : cat.Obj
  toTerm : ∀ X : cat.Obj, cat.Hom X term
  toTerm_uniq : ∀ {X : cat.Obj} (f : cat.Hom X term), f = toTerm X
  toTerm_fib : ∀ X : cat.Obj, F (toTerm X)
  prod : ∀ X Y : cat.Obj, ProdData cat X Y
  iso_W : ∀ {X Y : cat.Obj} (f : cat.Hom X Y), IsIso cat f → W f
  iso_F : ∀ {X Y : cat.Obj} (f : cat.Hom X Y), IsIso cat f → F f
  W_id : ∀ X : cat.Obj, W (cat.id X)
  W_comp : ∀ {X Y Z : cat.Obj} {g : cat.Hom Y Z} {f : cat.Hom X Y},
    W g → W f → W (cat.comp g f)
  W_of_comp_left : ∀ {X Y Z : cat.Obj} {g : cat.Hom Y Z} {f : cat.Hom X Y},
    W (cat.comp g f) → W g → W f
  W_of_comp_right : ∀ {X Y Z : cat.Obj} {g : cat.Hom Y Z} {f : cat.Hom X Y},
    W (cat.comp g f) → W f → W g
  F_id : ∀ X : cat.Obj, F (cat.id X)
  F_comp : ∀ {X Y Z : cat.Obj} {g : cat.Hom Y Z} {f : cat.Hom X Y},
    F g → F f → F (cat.comp g f)
  pb : ∀ {X Y Z : cat.Obj} (f : cat.Hom X Z) (g : cat.Hom Y Z),
    F f → PullbackData cat f g
  F_pb : ∀ {X Y Z : cat.Obj} (f : cat.Hom X Z) (g : cat.Hom Y Z) (hf : F f),
    F (pb f g hf).snd
  AF_pb : ∀ {X Y Z : cat.Obj} (f : cat.Hom X Z) (g : cat.Hom Y Z) (hf : F f),
    W f → W (pb f g hf).snd
  pathObj : cat.Obj → cat.Obj
  pathConst : ∀ X : cat.Obj, cat.Hom X (pathObj X)
  pathEv : ∀ X : cat.Obj, cat.Hom (pathObj X) (prod X X).P
  pathConst_W : ∀ X : cat.Obj, W (pathConst X)
  pathEv_F : ∀ X : cat.Obj, F (pathEv X)
  pathEv_const : ∀ X : cat.Obj,
    cat.comp (pathEv X) (pathConst X) = (prod X X).pair (cat.id X) (cat.id X)

/-- Predicate that a functor `L : C → D` inverts all weak equivalences in `C`. -/
def InvertsW (C : CFO) {D : Cat} (L : Functor C.cat D) : Prop :=
  ∀ {X Y : C.cat.Obj} (w : C.cat.Hom X Y), C.W w → IsIso D (L.map w)

/-- Predicate that a functor `L : C → D` preserves all pullbacks in `C`. -/
def PreservesPullbacks {C D : Cat} (L : Functor C D) : Prop :=
  ∀ {P X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) (fst : C.Hom P X) (snd : C.Hom P Y),
    IsPullback C f g fst snd →
    IsPullback D (L.map f) (L.map g) (L.map fst) (L.map snd)

/-- Degree-`n` data of the Čech nerve of a fibration `f : U → B`: the object `Č_n(f)`
    together with its fibration augmentation `ε_n : Č_n(f) → B`. -/
structure CechLevel (C : CFO) (B : C.cat.Obj) where
  obj : C.cat.Obj
  aug : C.cat.Hom obj B
  aug_fib : C.F aug

/-- Recursive construction of the Čech nerve levels `Č_n(f) = U ×_B ⋯ ×_B U`. -/
def cechLevel (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    Nat → CechLevel C B
  | 0 => ⟨U, f, hf⟩
  | n + 1 =>
      let prev := cechLevel C hf n
      let pb := C.pb f prev.aug hf
      ⟨pb.P, C.cat.comp prev.aug pb.snd, C.F_comp prev.aug_fib (C.F_pb f prev.aug hf)⟩

/-- Degree-`n` object `Č_n(f)` of the Čech nerve of `f : U → B`. -/
def cechObj (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Obj :=
  (cechLevel C hf n).obj

/-- Augmentation morphism `ε_n : Č_n(f) → B`. -/
def cechAug (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Hom (cechObj C hf n) B :=
  (cechLevel C hf n).aug

/-- Bundled face map `d_i : Č_{n+1}(f) → Č_n(f)` together with augmentation compatibility. -/
def cechFacePack (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    (n i : Nat) → i ≤ n + 1 →
    { d : C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf n) //
      C.cat.comp (cechAug C hf n) d = cechAug C hf (n + 1) }
  | n, 0, _ =>
      ⟨(C.pb f (cechAug C hf n) hf).snd, rfl⟩
  | 0, 1, _ =>
      ⟨(C.pb f f hf).fst, (C.pb f f hf).comm⟩
  | 0, _ + 2, hi =>
      False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hi))
  | n + 1, i + 1, hi =>
      let pb1 := C.pb f (cechAug C hf (n + 1)) hf
      let pb0 := C.pb f (cechAug C hf n) hf
      let prev := cechFacePack C hf n i (Nat.le_of_succ_le_succ hi)
      let hcomm : C.cat.comp f pb1.fst =
          C.cat.comp (cechAug C hf n) (C.cat.comp prev.1 pb1.snd) := by
        rw [← C.cat.assoc, prev.2]
        exact pb1.comm
      let d := pb0.lift pb1.fst (C.cat.comp prev.1 pb1.snd) hcomm
      ⟨d, by
        change C.cat.comp (C.cat.comp (cechAug C hf n) pb0.snd) d =
          C.cat.comp (cechAug C hf (n + 1)) pb1.snd
        rw [C.cat.assoc, pb0.snd_lift, ← C.cat.assoc, prev.2]⟩

/-- Face map `d_i : Č_{n+1}(f) → Č_n(f)` (`0 ≤ i ≤ n + 1`). -/
def cechFace (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i ≤ n + 1) :
    C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf n) :=
  (cechFacePack C hf n i hi).1

/-- Bundled degeneracy map `s_j : Č_n(f) → Č_{n+1}(f)` together with augmentation compatibility. -/
def cechDegenPack (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    (n j : Nat) → j ≤ n →
    { s : C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)) //
      C.cat.comp (cechAug C hf (n + 1)) s = cechAug C hf n }
  | 0, 0, _ =>
      let pb := C.pb f f hf
      let s := pb.lift (C.cat.id U) (C.cat.id U) rfl
      ⟨s, by
        change C.cat.comp (C.cat.comp f pb.snd) s = f
        rw [C.cat.assoc, pb.snd_lift, C.cat.comp_id]⟩
  | 0, _ + 1, hj =>
      False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _ =>
      let pb0 := C.pb f (cechAug C hf n) hf
      let pb1 := C.pb f (cechAug C hf (n + 1)) hf
      let hcomm : C.cat.comp f pb0.fst =
          C.cat.comp (cechAug C hf (n + 1)) (C.cat.id (cechObj C hf (n + 1))) :=
        pb0.comm.trans (C.cat.comp_id (cechAug C hf (n + 1))).symm
      let s := pb1.lift pb0.fst (C.cat.id (cechObj C hf (n + 1))) hcomm
      ⟨s, (C.cat.assoc (cechAug C hf (n + 1)) pb1.snd s).trans
        ((congrArg (C.cat.comp (cechAug C hf (n + 1))) (pb1.snd_lift _ _ _)).trans
          (C.cat.comp_id (cechAug C hf (n + 1))))⟩
  | n + 1, j + 1, hj =>
      let pb0 := C.pb f (cechAug C hf n) hf
      let pb1 := C.pb f (cechAug C hf (n + 1)) hf
      let prev := cechDegenPack C hf n j (Nat.le_of_succ_le_succ hj)
      let hcomm : C.cat.comp f pb0.fst =
          C.cat.comp (cechAug C hf (n + 1)) (C.cat.comp prev.1 pb0.snd) := by
        rw [← C.cat.assoc, prev.2]
        exact pb0.comm
      let s := pb1.lift pb0.fst (C.cat.comp prev.1 pb0.snd) hcomm
      ⟨s, by
        change C.cat.comp (C.cat.comp (cechAug C hf (n + 1)) pb1.snd) s =
          C.cat.comp (cechAug C hf n) pb0.snd
        rw [C.cat.assoc, pb1.snd_lift, ← C.cat.assoc, prev.2]⟩

/-- Degeneracy map `s_j : Č_n(f) → Č_{n+1}(f)` (`0 ≤ j ≤ n`). -/
def cechDegen (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j ≤ n) :
    C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)) :=
  (cechDegenPack C hf n j hj).1

/-- Universal property that an augmented simplicial diagram `X_• → B` has `B` as its
    colimit in `D`: every cocone `(h_n : X_n → Z)` compatible with all face maps `d_i`
    factors uniquely through the augmentation `(ε_n : X_n → B)`. -/
def IsAugSimpColimit (D : Cat) (X : Nat → D.Obj) (B : D.Obj)
    (aug : ∀ n : Nat, D.Hom (X n) B)
    (face : ∀ (n i : Nat), i ≤ n + 1 → D.Hom (X (n + 1)) (X n)) : Prop :=
  (∀ (n i : Nat) (hi : i ≤ n + 1), D.comp (aug n) (face n i hi) = aug (n + 1)) ∧
  ∀ (Z : D.Obj) (h : ∀ n : Nat, D.Hom (X n) Z),
    (∀ (n i : Nat) (hi : i ≤ n + 1), D.comp (h n) (face n i hi) = h (n + 1)) →
    ∃ u : D.Hom B Z,
      (∀ n : Nat, D.comp u (aug n) = h n) ∧
      ∀ u' : D.Hom B Z, (∀ n : Nat, D.comp u' (aug n) = h n) → u' = u

/-- Main theorem for MathOverflow 172710:
    1. Ken Brown's Factorization Lemma in any category of fibrant objects `(C, W, F)`.
    2. Strict simplicial identities for the untruncated Čech nerve `Č_•(f) → B` of any
       fibration `f : U → B` in `(C, W, F)`.
    3. Exact preservation theorems for `B = colim Č_•(f)` under localization functors
       `L : C → D`:
       (a) split fibration covers (absolute preservation via extra degeneracy `s_{-1}`),
       (b) acyclic fibration covers (`f ∈ F ∩ W`, preserved by every `W`-inverting `L`),
       (c) homotopy-split fibration covers (`f ∘ g = w ∈ W`, preserved by every
           pullback-preserving `W`-inverting `L`).
    4. Sharpness counterexample: a genuine category of fibrant objects `(C, W, F)`, a
       subcanonical fibration cover `f : U → B` (`B = colim Č_•(f)` in `C`), and a
       pullback-preserving `W`-inverting functor `L : C → D` such that `L(B)` is *not*
       the colimit of `L(Č_•(f))` in `D`. -/
theorem main :
    (∀ (C : CFO) {A B : C.cat.Obj} (u : C.cat.Hom A B),
      ∃ (P : C.cat.Obj) (i : C.cat.Hom A P) (r : C.cat.Hom P A) (p : C.cat.Hom P B),
        C.cat.comp p i = u ∧
        C.cat.comp r i = C.cat.id A ∧
        C.F r ∧ C.W r ∧ C.W i ∧ C.F p ∧
        (C.W u → C.W p)) ∧
    (∀ (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f),
      (∀ (n i j : Nat) (hj : j ≤ n + 1) (hij : i ≤ j),
        C.cat.comp (cechFace C hf n i (Nat.le_trans hij hj))
          (cechFace C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        C.cat.comp (cechFace C hf n j hj)
          (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))) ∧
      (∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n), i ≤ j →
        C.cat.comp (cechDegen C hf (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
          (cechDegen C hf n j hj) =
        C.cat.comp (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj))
          (cechDegen C hf n i hi)) ∧
      (∀ (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j),
        C.cat.comp (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
          (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        C.cat.comp (cechDegen C hf n j hj)
          (cechFace C hf n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))) ∧
      (∀ (n j : Nat) (hj : j ≤ n),
        C.cat.comp (cechFace C hf n j (Nat.le_trans hj (Nat.le_succ _)))
          (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n) ∧
        C.cat.comp (cechFace C hf n (j + 1) (Nat.succ_le_succ hj))
          (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n)) ∧
      (∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n), j < i →
        C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi))
          (cechDegen C hf (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
        C.cat.comp (cechDegen C hf n j hj)
          (cechFace C hf n i hi))) ∧
    (∀ (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f),
      (∀ (s : C.cat.Hom B U), C.cat.comp f s = C.cat.id B →
        (∃ ext : ∀ n : Nat, C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)),
          (∀ n : Nat, C.cat.comp (cechFace C hf n 0 (Nat.zero_le _)) (ext n) = C.cat.id (cechObj C hf n)) ∧
          (∀ (n i : Nat) (hi : i ≤ n + 1),
            C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ext (n + 1)) =
            C.cat.comp (ext n) (cechFace C hf n i hi))) ∧
        (∀ (D : Cat) (L : Functor C.cat D),
          IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
            (fun n => L.map (cechAug C hf n))
            (fun n i hi => L.map (cechFace C hf n i hi)))) ∧
      (C.W f →
        (∀ n : Nat, C.W (cechAug C hf n)) ∧
        (∀ (n i : Nat) (hi : i ≤ n + 1), C.W (cechFace C hf n i hi)) ∧
        (∀ (n j : Nat) (hj : j ≤ n), C.W (cechDegen C hf n j hj)) ∧
        (∀ (D : Cat) (L : Functor C.cat D), InvertsW C L →
          IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
            (fun n => L.map (cechAug C hf n))
            (fun n i hi => L.map (cechFace C hf n i hi)))) ∧
      (∀ {B' : C.cat.Obj} (w : C.cat.Hom B' B) (g : C.cat.Hom B' U),
        C.W w → C.cat.comp f g = w →
        ∀ (D : Cat) (L : Functor C.cat D),
          InvertsW C L → PreservesPullbacks L →
          IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
            (fun n => L.map (cechAug C hf n))
            (fun n i hi => L.map (cechFace C hf n i hi)))) ∧
    (∃ (C : CFO) (U B : C.cat.Obj) (f : C.cat.Hom U B) (hf : C.F f)
       (D : Cat) (L : Functor C.cat D),
      InvertsW C L ∧
      PreservesPullbacks L ∧
      IsAugSimpColimit C.cat (cechObj C hf) B (cechAug C hf) (cechFace C hf) ∧
      ¬ IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
          (fun n => L.map (cechAug C hf n))
          (fun n i hi => L.map (cechFace C hf n i hi))) := by
  sorry

end OMA.S_mo_172710
