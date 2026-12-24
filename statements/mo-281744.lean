import Mathlib.Order.Zorn

namespace OMA.S_mo_281744

noncomputable section

/-!
# K-flat, K-flabby resolutions of unbounded complexes of sheaves (MO 281744)

On a topological space `X` of finite flabby dimension `≤ d`, the functorial
truncated Godement resolution `res K` of any unbounded cochain complex `K` of
sheaves of abelian groups on `X` provides:
1. A functorial quasi-isomorphism `aug K : K → res K`.
2. Every term of `res K` is flabby, and `res K` is K-flabby (acyclic complexes
   of flabby sheaves have acyclic sections on every open set `U`, and
   quasi-isomorphisms between them induce quasi-isomorphisms on `Γ(U, -)`).
3. For every complex `A`, the induced morphism `id_A ⊗ aug K : A ⊗ K → A ⊗ res K`
   is a quasi-isomorphism; consequently, whenever `K` is K-flat in Spaltenstein's
   sense, `res K` is both K-flabby and K-flat.
4. Whenever `K` is degreewise stalkwise torsion-free (i.e. flat over `ℤ`),
   every term of `res K` is simultaneously flabby and stalkwise torsion-free.
-/

/-! ### 1. Abelian Groups, Direct Sums, and Tensor Products -/

/-- An abelian group in `Type 0`. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of an abelian group. -/
def abId (A : AbGroup) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms. -/
def abComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

/-- Zero homomorphism of abelian groups. -/
def abZero (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

/-- Exactness of `A --f--> B --g--> C` at `B`. -/
def AbExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- Natural-number scalar multiplication in an abelian group. -/
def abNsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (abNsmul A n x) x

/-- An abelian group is torsion-free (equivalent to `ℤ`-flat). -/
def AbTorsionFree (A : AbGroup) : Prop :=
  ∀ (n : Nat) (x : A.Carrier), n ≠ 0 → abNsmul A n x = A.zero → x = A.zero

/-- Relation defining the tensor product `A ⊗_ℤ B` as a quotient of formal
    signed finite sums of pure tensors `(s, a, b)` with `s : Bool`. -/
inductive TensorRel (A B : AbGroup) :
    List (Bool × A.Carrier × B.Carrier) → List (Bool × A.Carrier × B.Carrier) → Prop
  | refl l : TensorRel A B l l
  | symm {l₁ l₂} : TensorRel A B l₁ l₂ → TensorRel A B l₂ l₁
  | trans {l₁ l₂ l₃} : TensorRel A B l₁ l₂ → TensorRel A B l₂ l₃ → TensorRel A B l₁ l₃
  | app {l₁ l₂ r₁ r₂} : TensorRel A B l₁ l₂ → TensorRel A B r₁ r₂ →
      TensorRel A B (l₁ ++ r₁) (l₂ ++ r₂)
  | comm l₁ l₂ : TensorRel A B (l₁ ++ l₂) (l₂ ++ l₁)
  | cancel s a b : TensorRel A B [(s, a, b), (!s, a, b)] []
  | add_left s a₁ a₂ b :
      TensorRel A B [(s, A.add a₁ a₂, b)] [(s, a₁, b), (s, a₂, b)]
  | add_right s a b₁ b₂ :
      TensorRel A B [(s, a, B.add b₁ b₂)] [(s, a, b₁), (s, a, b₂)]
  | neg_left s a b : TensorRel A B [(s, A.neg a, b)] [(!s, a, b)]
  | neg_right s a b : TensorRel A B [(s, a, B.neg b)] [(!s, a, b)]
  | zero_left s b : TensorRel A B [(s, A.zero, b)] []
  | zero_right s a : TensorRel A B [(s, a, B.zero)] []

/-- Negation of a formal signed list of pure tensors. -/
def tensorListNeg {A B : AbGroup} :
    List (Bool × A.Carrier × B.Carrier) → List (Bool × A.Carrier × B.Carrier)
  | [] => []
  | (s, a, b) :: xs => (!s, a, b) :: tensorListNeg xs

/-- Tensor product `A ⊗_ℤ B` of abelian groups. -/
def tensorAb (A B : AbGroup) : AbGroup where
  Carrier := Quot (TensorRel A B)
  zero := Quot.mk (TensorRel A B) []
  add := Quot.lift₂
    (fun l₁ l₂ => Quot.mk (TensorRel A B) (l₁ ++ l₂))
    (fun _ _ _ h => Quot.sound (TensorRel.app (TensorRel.refl _) h))
    (fun _ _ _ h => Quot.sound (TensorRel.app h (TensorRel.refl _)))
  neg := Quot.lift
    (fun l => Quot.mk (TensorRel A B) (tensorListNeg l))
    (fun _ _ h => Quot.sound (by
      have happ : ∀ xs ys : List (Bool × A.Carrier × B.Carrier),
          tensorListNeg (xs ++ ys) = tensorListNeg xs ++ tensorListNeg ys := by
        intro xs ys; induction xs with
        | nil => rfl
        | cons p xs ih => rcases p with ⟨s, a, b⟩; simp [tensorListNeg, ih]
      induction h with
      | refl _ => exact TensorRel.refl _
      | symm _ ih => exact TensorRel.symm ih
      | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
      | app _ _ ih1 ih2 => rw [happ, happ]; exact TensorRel.app ih1 ih2
      | comm _ _ => rw [happ, happ]; exact TensorRel.comm _ _
      | cancel s a b => exact TensorRel.cancel (!s) a b
      | add_left s a₁ a₂ b => exact TensorRel.add_left (!s) a₁ a₂ b
      | add_right s a b₁ b₂ => exact TensorRel.add_right (!s) a b₁ b₂
      | neg_left s a b => exact TensorRel.neg_left (!s) a b
      | neg_right s a b => exact TensorRel.neg_right (!s) a b
      | zero_left s b => exact TensorRel.zero_left (!s) b
      | zero_right s a => exact TensorRel.zero_right (!s) a))
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ l₁ => induction b using Quot.ind with
      | _ l₂ => induction c using Quot.ind with
        | _ l₃ =>
          change Quot.mk (TensorRel A B) ((l₁ ++ l₂) ++ l₃) =
            Quot.mk (TensorRel A B) (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  zero_add a := by
    induction a using Quot.ind with
    | _ l => rfl
  add_comm a b := by
    induction a using Quot.ind with
    | _ l₁ => induction b using Quot.ind with
      | _ l₂ => exact Quot.sound (TensorRel.comm l₁ l₂)
  add_neg a := by
    induction a using Quot.ind with
    | _ l =>
      apply Quot.sound
      induction l with
      | nil => exact TensorRel.refl []
      | cons p xs ih =>
          rcases p with ⟨s, a, b⟩
          have h1 : TensorRel A B (((s, a, b) :: xs) ++ ((!s, a, b) :: tensorListNeg xs))
              (([(s, a, b)] ++ [(!s, a, b)]) ++ (xs ++ tensorListNeg xs)) := by
            have ha : ((s, a, b) :: xs) ++ ((!s, a, b) :: tensorListNeg xs) =
                [(s, a, b)] ++ (xs ++ ([(!s, a, b)] ++ tensorListNeg xs)) := by simp
            have hb : ([(s, a, b)] ++ [(!s, a, b)]) ++ (xs ++ tensorListNeg xs) =
                [(s, a, b)] ++ (([(!s, a, b)] ++ xs) ++ tensorListNeg xs) := by simp
            rw [ha, hb]
            apply TensorRel.app (TensorRel.refl _)
            have hc : xs ++ ([(!s, a, b)] ++ tensorListNeg xs) =
                (xs ++ [(!s, a, b)]) ++ tensorListNeg xs := by simp
            rw [hc]
            exact TensorRel.app (TensorRel.comm xs [(!s, a, b)]) (TensorRel.refl _)
          exact TensorRel.trans h1 (TensorRel.app (TensorRel.cancel s a b) ih)

/-- Map on tensor products induced by `f : A₁ → A₂` and `g : B₁ → B₂`. -/
def tensorAbMap {A₁ A₂ B₁ B₂ : AbGroup} (f : AbHom A₁ A₂) (g : AbHom B₁ B₂) :
    AbHom (tensorAb A₁ B₁) (tensorAb A₂ B₂) where
  toFun := Quot.lift
    (fun l => Quot.mk (TensorRel A₂ B₂) (l.map fun p => (p.1, f.toFun p.2.1, g.toFun p.2.2)))
    (by
      intro l₁ l₂ h
      have hmap_zero : ∀ {X Y : AbGroup} (u : AbHom X Y), u.toFun X.zero = Y.zero := by
        intro X Y u
        have h1 : Y.add (u.toFun X.zero) (u.toFun X.zero) = u.toFun X.zero := by
          rw [← u.map_add, X.zero_add]
        have h2 := congrArg (fun z => Y.add z (Y.neg (u.toFun X.zero))) h1
        rw [Y.add_assoc, Y.add_neg, Y.add_comm (u.toFun X.zero) Y.zero, Y.zero_add] at h2
        exact h2
      have hmap_neg : ∀ {X Y : AbGroup} (u : AbHom X Y) (x : X.Carrier),
          u.toFun (X.neg x) = Y.neg (u.toFun x) := by
        intro X Y u x
        have h1 : Y.add (u.toFun x) (u.toFun (X.neg x)) = Y.zero := by
          rw [← u.map_add, X.add_neg, hmap_zero]
        have h2 := congrArg (fun z => Y.add (Y.neg (u.toFun x)) z) h1
        rw [← Y.add_assoc, Y.add_comm (Y.neg (u.toFun x)) (u.toFun x), Y.add_neg,
          Y.zero_add, Y.add_comm _ Y.zero, Y.zero_add] at h2
        exact h2
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
          simp only [List.map_append]
          exact congrArg₂ (tensorAb A₂ B₂).add ih1 ih2
      | comm _ _ =>
          simp only [List.map_append]
          exact Quot.sound (TensorRel.comm _ _)
      | cancel s a b => exact Quot.sound (TensorRel.cancel s (f.toFun a) (g.toFun b))
      | add_left s a₁ a₂ b =>
          simp only [List.map_cons, List.map_nil, f.map_add]
          exact Quot.sound (TensorRel.add_left s (f.toFun a₁) (f.toFun a₂) (g.toFun b))
      | add_right s a b₁ b₂ =>
          simp only [List.map_cons, List.map_nil, g.map_add]
          exact Quot.sound (TensorRel.add_right s (f.toFun a) (g.toFun b₁) (g.toFun b₂))
      | neg_left s a b =>
          simp only [List.map_cons, List.map_nil, hmap_neg f]
          exact Quot.sound (TensorRel.neg_left s (f.toFun a) (g.toFun b))
      | neg_right s a b =>
          simp only [List.map_cons, List.map_nil, hmap_neg g]
          exact Quot.sound (TensorRel.neg_right s (f.toFun a) (g.toFun b))
      | zero_left s b =>
          simp only [List.map_cons, List.map_nil, hmap_zero f]
          exact Quot.sound (TensorRel.zero_left s (g.toFun b))
      | zero_right s a =>
          simp only [List.map_cons, List.map_nil, hmap_zero g]
          exact Quot.sound (TensorRel.zero_right s (f.toFun a)))
  map_add x y := by
    induction x using Quot.ind with
    | _ l₁ => induction y using Quot.ind with
      | _ l₂ =>
        change Quot.mk (TensorRel A₂ B₂) ((l₁ ++ l₂).map _) =
          Quot.mk (TensorRel A₂ B₂) (l₁.map _ ++ l₂.map _)
        rw [List.map_append]

/-- Direct sum `⨁_{i : I} G i` of abelian groups as finitely supported functions. -/
def directSumAb (I : Type) (G : I → AbGroup) : AbGroup where
  Carrier := { f : ∀ i, (G i).Carrier // ∃ l : List I, ∀ i, i ∉ l → f i = (G i).zero }
  zero := ⟨fun i => (G i).zero, ⟨[], fun _ _ => rfl⟩⟩
  add f g := ⟨fun i => (G i).add (f.1 i) (g.1 i), by
    rcases f.2 with ⟨l₁, hl₁⟩
    rcases g.2 with ⟨l₂, hl₂⟩
    refine ⟨l₁ ++ l₂, fun i hi => ?_⟩
    have h1 : i ∉ l₁ := fun h => hi (List.mem_append_left l₂ h)
    have h2 : i ∉ l₂ := fun h => hi (List.mem_append_right l₁ h)
    dsimp only
    rw [hl₁ i h1, hl₂ i h2, (G i).zero_add]⟩
  neg f := ⟨fun i => (G i).neg (f.1 i), by
    rcases f.2 with ⟨l, hl⟩
    refine ⟨l, fun i hi => ?_⟩
    dsimp only
    rw [hl i hi]
    have h0 := (G i).add_neg (G i).zero
    rw [(G i).zero_add] at h0
    exact h0⟩
  add_assoc a b c := Subtype.ext (funext fun i => (G i).add_assoc (a.1 i) (b.1 i) (c.1 i))
  zero_add a := Subtype.ext (funext fun i => (G i).zero_add (a.1 i))
  add_comm a b := Subtype.ext (funext fun i => (G i).add_comm (a.1 i) (b.1 i))
  add_neg a := Subtype.ext (funext fun i => (G i).add_neg (a.1 i))

/-- Unbounded cochain complex of abelian groups. -/
structure AbComplex where
  obj : Int → AbGroup
  d : ∀ n, AbHom (obj n) (obj (n + 1))
  d_comp : ∀ n, abComp (d (n + 1)) (d n) = abZero (obj n) (obj (n + 1 + 1))

/-- Cochain map between abelian group complexes. -/
structure AbComplexMor (K L : AbComplex) where
  f : ∀ n, AbHom (K.obj n) (L.obj n)
  comm : ∀ n, abComp (L.d n) (f n) = abComp (f (n + 1)) (K.d n)

/-- An abelian group complex is acyclic if it is exact at every degree `n`. -/
def AbComplexAcyclic (K : AbComplex) : Prop :=
  ∀ n : Int, ∀ z : (K.obj n).Carrier,
    (K.d n).toFun z = (K.obj (n + 1)).zero →
    ∃ y : (K.obj (n - 1)).Carrier, (K.d (n - 1)).toFun y = (Int.sub_add_cancel n 1).symm ▸ z

/-- A cochain map of abelian group complexes is a quasi-isomorphism if it induces
    an isomorphism on cohomology in every degree `n : Int`. -/
def AbComplexQuasiIso {K L : AbComplex} (φ : AbComplexMor K L) : Prop :=
  (∀ (n : Int) (z : (K.obj n).Carrier),
    (K.d n).toFun z = (K.obj (n + 1)).zero →
    (∃ y : (L.obj (n - 1)).Carrier,
      (L.d (n - 1)).toFun y = (Int.sub_add_cancel n 1).symm ▸ (φ.f n).toFun z) →
    ∃ x : (K.obj (n - 1)).Carrier,
      (K.d (n - 1)).toFun x = (Int.sub_add_cancel n 1).symm ▸ z) ∧
  (∀ (n : Int) (w : (L.obj n).Carrier),
    (L.d n).toFun w = (L.obj (n + 1)).zero →
    ∃ (z : (K.obj n).Carrier) (y : (L.obj (n - 1)).Carrier),
      (K.d n).toFun z = (K.obj (n + 1)).zero ∧
      (L.obj n).add ((φ.f n).toFun z)
        ((Int.sub_add_cancel n 1) ▸ (L.d (n - 1)).toFun y) = w)

/-! ### 2. Topological Spaces, Presheaves, Sheaves, Stalks, and Sheafification -/

/-- A topological space in `Type 0`. -/
structure TopSpace where
  Pt : Type
  IsOpen : (Pt → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ {S : (Pt → Prop) → Prop},
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- Open subsets of `X`. -/
abbrev OpenSet (X : TopSpace) := { U : X.Pt → Prop // X.IsOpen U }

/-- Inclusion of open subsets. -/
def OpenLe {X : TopSpace} (V U : OpenSet X) : Prop := ∀ x, V.1 x → U.1 x

/-- Intersection of two open subsets. -/
def openInter {X : TopSpace} (U V : OpenSet X) : OpenSet X :=
  ⟨fun x => U.1 x ∧ V.1 x, X.isOpen_inter U.2 V.2⟩

/-- Presheaf of abelian groups on `X`. -/
structure Presheaf (X : TopSpace) where
  sec : OpenSet X → AbGroup
  res : ∀ {U V : OpenSet X}, OpenLe V U → AbHom (sec U) (sec V)
  res_id : ∀ U, res (fun _ h => h) = abId (sec U)
  res_comp : ∀ {U V W : OpenSet X} (hVU : OpenLe V U) (hWV : OpenLe W V),
    abComp (res hWV) (res hVU) = res (fun x hx => hVU x (hWV x hx))

/-- Morphism of presheaves of abelian groups on `X`. -/
structure PresheafHom {X : TopSpace} (P Q : Presheaf X) where
  app : ∀ U : OpenSet X, AbHom (P.sec U) (Q.sec U)
  nat : ∀ {U V : OpenSet X} (h : OpenLe V U),
    abComp (Q.res h) (app U) = abComp (app V) (P.res h)

/-- Sheaf of abelian groups on `X` (presheaf satisfying locality and gluing on all open covers). -/
structure Sheaf (X : TopSpace) extends Presheaf X where
  locality : ∀ {U : OpenSet X} {I : Type} (cov : I → OpenSet X)
    (hle : ∀ i, OpenLe (cov i) U),
    (∀ x, U.1 x → ∃ i, (cov i).1 x) →
    ∀ (s t : (sec U).Carrier),
    (∀ i, (res (hle i)).toFun s = (res (hle i)).toFun t) → s = t
  gluing : ∀ {U : OpenSet X} {I : Type} (cov : I → OpenSet X)
    (hle : ∀ i, OpenLe (cov i) U),
    (∀ x, U.1 x → ∃ i, (cov i).1 x) →
    ∀ (fam : ∀ i, (sec (cov i)).Carrier),
    (∀ i j,
      (res (show OpenLe (openInter (cov i) (cov j)) (cov i) from fun _ h => h.1)).toFun (fam i) =
      (res (show OpenLe (openInter (cov i) (cov j)) (cov j) from fun _ h => h.2)).toFun (fam j)) →
    ∃ s : (sec U).Carrier, ∀ i, (res (hle i)).toFun s = fam i

/-- Morphism of sheaves on `X`. -/
abbrev SheafHom {X : TopSpace} (F G : Sheaf X) := PresheafHom F.toPresheaf G.toPresheaf

/-- Identity sheaf morphism. -/
def sheafId {X : TopSpace} (F : Sheaf X) : SheafHom F F where
  app U := abId (F.sec U)
  nat _ := rfl

/-- Composition of sheaf morphisms. -/
def sheafComp {X : TopSpace} {F G H : Sheaf X} (g : SheafHom G H) (f : SheafHom F G) :
    SheafHom F H where
  app U := abComp (g.app U) (f.app U)
  nat {U V} h := AbHom.mk.injEq .. |>.mpr (funext fun x => by
    have h1 := congrArg (fun m => m.toFun ((f.app U).toFun x)) (g.nat h)
    have h2 := congrArg (fun m => (g.app V).toFun (m.toFun x)) (f.nat h)
    exact h1.trans h2)

/-- Zero sheaf morphism. -/
def sheafZero {X : TopSpace} (F G : Sheaf X) : SheafHom F G where
  app U := abZero (F.sec U) (G.sec U)
  nat {U V} h := AbHom.mk.injEq .. |>.mpr (funext fun _ => by
    have k1 : (G.sec V).add ((G.res h).toFun (G.sec U).zero) ((G.res h).toFun (G.sec U).zero) =
        (G.res h).toFun (G.sec U).zero := by
      rw [← (G.res h).map_add, (G.sec U).zero_add]
    have k2 := congrArg (fun z => (G.sec V).add z ((G.sec V).neg ((G.res h).toFun (G.sec U).zero))) k1
    rw [(G.sec V).add_assoc, (G.sec V).add_neg,
      (G.sec V).add_comm ((G.res h).toFun (G.sec U).zero) (G.sec V).zero, (G.sec V).zero_add] at k2
    exact k2)

/-- Representative of a germ of a presheaf `P` at `x : X.Pt`. -/
structure GermRep {X : TopSpace} (P : Presheaf X) (x : X.Pt) where
  U : OpenSet X
  hx : U.1 x
  s : (P.sec U).Carrier

/-- Equivalence relation defining the stalk of a presheaf `P` at `x : X.Pt`. -/
def StalkRel {X : TopSpace} (P : Presheaf X) (x : X.Pt) (a b : GermRep P x) : Prop :=
  ∃ (W : OpenSet X) (_ : W.1 x) (h₁ : OpenLe W a.U) (h₂ : OpenLe W b.U),
    (P.res h₁).toFun a.s = (P.res h₂).toFun b.s

/-- Stalk of a presheaf `P` at `x : X.Pt`, as an abelian group. -/
def stalkAb {X : TopSpace} (P : Presheaf X) (x : X.Pt) : AbGroup where
  Carrier := Quot (StalkRel P x)
  zero := Quot.mk (StalkRel P x) ⟨⟨fun _ => True, X.isOpen_univ⟩, trivial, (P.sec _).zero⟩
  add := Quot.lift₂
    (fun a b =>
      let W := openInter a.U b.U
      Quot.mk (StalkRel P x) ⟨W, ⟨a.hx, b.hx⟩,
        (P.sec W).add ((P.res (show OpenLe W a.U from fun _ h => h.1)).toFun a.s)
          ((P.res (show OpenLe W b.U from fun _ h => h.2)).toFun b.s)⟩)
    (by
      intro a b₁ b₂ hb
      rcases hb with ⟨W₀, hx0, h1, h2, heq⟩
      let W := openInter a.U W₀
      apply Quot.sound
      refine ⟨W, ⟨a.hx, hx0⟩, fun y hy => ⟨hy.1, h1 y hy.2⟩, fun y hy => ⟨hy.1, h2 y hy.2⟩, ?_⟩
      dsimp only
      rw [AbHom.map_add, AbHom.map_add]
      have ea1 := congrArg (fun m => m.toFun a.s)
        (P.res_comp (show OpenLe (openInter a.U b₁.U) a.U from fun _ h => h.1)
          (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
      have ea2 := congrArg (fun m => m.toFun a.s)
        (P.res_comp (show OpenLe (openInter a.U b₂.U) a.U from fun _ h => h.1)
          (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
      have eb1 := congrArg (fun m => m.toFun b₁.s)
        (P.res_comp (show OpenLe (openInter a.U b₁.U) b₁.U from fun _ h => h.2)
          (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
      have eb2 := congrArg (fun m => m.toFun b₂.s)
        (P.res_comp (show OpenLe (openInter a.U b₂.U) b₂.U from fun _ h => h.2)
          (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
      have eb1' := congrArg (fun m => m.toFun b₁.s)
        (P.res_comp h1 (show OpenLe W W₀ from fun _ h => h.2))
      have eb2' := congrArg (fun m => m.toFun b₂.s)
        (P.res_comp h2 (show OpenLe W W₀ from fun _ h => h.2))
      have hA : (P.res (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a.U b₁.U) a.U from fun _ h => h.1)).toFun a.s) =
          (P.res (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a.U b₂.U) a.U from fun _ h => h.1)).toFun a.s) := ea1.trans ea2.symm
      have hB : (P.res (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a.U b₁.U) b₁.U from fun _ h => h.2)).toFun b₁.s) =
          (P.res (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a.U b₂.U) b₂.U from fun _ h => h.2)).toFun b₂.s) :=
        eb1.trans (eb1'.symm.trans ((congrArg (P.res (show OpenLe W W₀ from fun _ h => h.2)).toFun heq).trans
          (eb2'.trans eb2.symm)))
      rw [hA, hB])
    (by
      intro a₁ a₂ b ha
      rcases ha with ⟨W₀, hx0, h1, h2, heq⟩
      let W := openInter W₀ b.U
      apply Quot.sound
      refine ⟨W, ⟨hx0, b.hx⟩, fun y hy => ⟨h1 y hy.1, hy.2⟩, fun y hy => ⟨h2 y hy.1, hy.2⟩, ?_⟩
      dsimp only
      rw [AbHom.map_add, AbHom.map_add]
      have ea1 := congrArg (fun m => m.toFun a₁.s)
        (P.res_comp (show OpenLe (openInter a₁.U b.U) a₁.U from fun _ h => h.1)
          (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
      have ea2 := congrArg (fun m => m.toFun a₂.s)
        (P.res_comp (show OpenLe (openInter a₂.U b.U) a₂.U from fun _ h => h.1)
          (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
      have ea1' := congrArg (fun m => m.toFun a₁.s)
        (P.res_comp h1 (show OpenLe W W₀ from fun _ h => h.1))
      have ea2' := congrArg (fun m => m.toFun a₂.s)
        (P.res_comp h2 (show OpenLe W W₀ from fun _ h => h.1))
      have eb1 := congrArg (fun m => m.toFun b.s)
        (P.res_comp (show OpenLe (openInter a₁.U b.U) b.U from fun _ h => h.2)
          (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
      have eb2 := congrArg (fun m => m.toFun b.s)
        (P.res_comp (show OpenLe (openInter a₂.U b.U) b.U from fun _ h => h.2)
          (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
      have hA : (P.res (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a₁.U b.U) a₁.U from fun _ h => h.1)).toFun a₁.s) =
          (P.res (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a₂.U b.U) a₂.U from fun _ h => h.1)).toFun a₂.s) :=
        ea1.trans (ea1'.symm.trans ((congrArg (P.res (show OpenLe W W₀ from fun _ h => h.1)).toFun heq).trans
          (ea2'.trans ea2.symm)))
      have hB : (P.res (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a₁.U b.U) b.U from fun _ h => h.2)).toFun b.s) =
          (P.res (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩)).toFun
          ((P.res (show OpenLe (openInter a₂.U b.U) b.U from fun _ h => h.2)).toFun b.s) := eb1.trans eb2.symm
      rw [hA, hB])
  neg := Quot.lift
    (fun a => Quot.mk (StalkRel P x) ⟨a.U, a.hx, (P.sec a.U).neg a.s⟩)
    (by
      intro a b h
      rcases h with ⟨W, hxW, h1, h2, heq⟩
      have hmap_neg : ∀ {A B : AbGroup} (u : AbHom A B) (z : A.Carrier),
          u.toFun (A.neg z) = B.neg (u.toFun z) := by
        intro A B u z
        have hz : u.toFun A.zero = B.zero := by
          have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
            rw [← u.map_add, A.zero_add]
          have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
          rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
          exact k2
        have k1 : B.add (u.toFun z) (u.toFun (A.neg z)) = B.zero := by
          rw [← u.map_add, A.add_neg, hz]
        have k2 := congrArg (fun t => B.add (B.neg (u.toFun z)) t) k1
        rw [← B.add_assoc, B.add_comm (B.neg (u.toFun z)) (u.toFun z), B.add_neg,
          B.zero_add, B.add_comm _ B.zero, B.zero_add] at k2
        exact k2
      exact Quot.sound ⟨W, hxW, h1, h2, by dsimp only; rw [hmap_neg, hmap_neg, heq]⟩)
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb => induction c using Quot.ind with
        | _ pc =>
          let W := openInter (openInter pa.U pb.U) pc.U
          apply Quot.sound
          refine ⟨W, ⟨⟨pa.hx, pb.hx⟩, pc.hx⟩,
            fun _ h => h, fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩, ?_⟩
          dsimp only
          rw [AbHom.map_add, AbHom.map_add, AbHom.map_add, AbHom.map_add, AbHom.map_add, AbHom.map_add]
          have ea1 := congrArg (fun m => m.toFun pa.s)
            (P.res_comp (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)
              (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1))
          have ea2 := congrArg (fun m => m.toFun pa.s)
            (P.res_comp (show OpenLe (openInter pa.U (openInter pb.U pc.U)) pa.U from fun _ h => h.1)
              (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩))
          have eb1 := congrArg (fun m => m.toFun pb.s)
            (P.res_comp (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)
              (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1))
          have eb2 := congrArg (fun m => m.toFun pb.s)
            (P.res_comp (show OpenLe (openInter pb.U pc.U) pb.U from fun _ h => h.1)
              (show OpenLe (openInter pa.U (openInter pb.U pc.U)) (openInter pb.U pc.U) from fun _ h => h.2))
          have eb3 := congrArg (fun m => m.toFun pb.s)
            (P.res_comp (show OpenLe (openInter pa.U (openInter pb.U pc.U)) pb.U from fun _ h => h.2.1)
              (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩))
          have ec1 := congrArg (fun m => m.toFun pc.s)
            (P.res_comp (show OpenLe (openInter pb.U pc.U) pc.U from fun _ h => h.2)
              (show OpenLe (openInter pa.U (openInter pb.U pc.U)) (openInter pb.U pc.U) from fun _ h => h.2))
          have ec2 := congrArg (fun m => m.toFun pc.s)
            (P.res_comp (show OpenLe (openInter pa.U (openInter pb.U pc.U)) pc.U from fun _ h => h.2.2)
              (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩))
          dsimp only [abComp] at ea1 ea2 eb1 eb2 eb3 ec1 ec2
          have h1 : (P.res (show OpenLe W W from fun _ h => h)).toFun
              ((P.res (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1)).toFun
                ((P.res (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)).toFun pa.s)) =
              (P.res (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)).toFun
                ((P.res (show OpenLe (openInter pa.U (openInter pb.U pc.U)) pa.U from fun _ h => h.1)).toFun pa.s) := by
            have hr := congrArg (fun m => m.toFun ((P.res (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1)).toFun ((P.res (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)).toFun pa.s))) (P.res_id W); exact hr.trans (ea1.trans ea2.symm)
          have h2 : (P.res (show OpenLe W W from fun _ h => h)).toFun
              ((P.res (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1)).toFun
                ((P.res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)) =
              (P.res (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)).toFun
                ((P.res (show OpenLe (openInter pa.U (openInter pb.U pc.U)) (openInter pb.U pc.U) from fun _ h => h.2)).toFun
                  ((P.res (show OpenLe (openInter pb.U pc.U) pb.U from fun _ h => h.1)).toFun pb.s)) := by
            have hr := congrArg (fun m => m.toFun ((P.res (show OpenLe W (openInter pa.U pb.U) from fun _ h => h.1)).toFun ((P.res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s))) (P.res_id W)
            exact hr.trans (eb1.trans (eb3.symm.trans (congrArg (P.res (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)).toFun eb2.symm)))
          have h3 : (P.res (show OpenLe W W from fun _ h => h)).toFun
              ((P.res (show OpenLe W pc.U from fun _ h => h.2)).toFun pc.s) =
              (P.res (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)).toFun
                ((P.res (show OpenLe (openInter pa.U (openInter pb.U pc.U)) (openInter pb.U pc.U) from fun _ h => h.2)).toFun
                  ((P.res (show OpenLe (openInter pb.U pc.U) pc.U from fun _ h => h.2)).toFun pc.s)) := by
            have hr := congrArg (fun m => m.toFun ((P.res (show OpenLe W pc.U from fun _ h => h.2)).toFun pc.s)) (P.res_id W)
            exact hr.trans (ec2.symm.trans (congrArg (P.res (show OpenLe W (openInter pa.U (openInter pb.U pc.U)) from fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)).toFun ec1.symm))
          rw [h1, h2, h3, (P.sec W).add_assoc]
  zero_add a := by
    induction a using Quot.ind with
    | _ pa =>
      apply Quot.sound
      refine ⟨pa.U, pa.hx, fun _ h => ⟨trivial, h⟩, fun _ h => h, ?_⟩
      dsimp only
      rw [AbHom.map_add]
      have hz : ∀ {A B : AbGroup} (u : AbHom A B), u.toFun A.zero = B.zero := by
        intro A B u
        have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
          rw [← u.map_add, A.zero_add]
        have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
        rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
        exact k2
      rw [hz, hz, (P.sec pa.U).zero_add]
      exact congrArg (fun m => m.toFun pa.s)
        (P.res_comp (show OpenLe (openInter ⟨fun _ => True, X.isOpen_univ⟩ pa.U) pa.U from fun _ h => h.2)
          (show OpenLe pa.U (openInter ⟨fun _ => True, X.isOpen_univ⟩ pa.U) from fun _ h => ⟨trivial, h⟩))
  add_comm a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb =>
        let W := openInter pa.U pb.U
        apply Quot.sound
        refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => h, fun _ h => ⟨h.2, h.1⟩, ?_⟩
        dsimp only
        rw [AbHom.map_add, AbHom.map_add]
        have h1 := congrArg (fun m => m.toFun pa.s)
          (P.res_comp (show OpenLe (openInter pb.U pa.U) pa.U from fun _ h => h.2)
            (show OpenLe W (openInter pb.U pa.U) from fun _ h => ⟨h.2, h.1⟩))
        have h2 := congrArg (fun m => m.toFun pb.s)
          (P.res_comp (show OpenLe (openInter pb.U pa.U) pb.U from fun _ h => h.1)
            (show OpenLe W (openInter pb.U pa.U) from fun _ h => ⟨h.2, h.1⟩))
        dsimp only [abComp] at h1 h2
        have hr1 := congrArg (fun m => m.toFun ((P.res (show OpenLe W pa.U from fun _ h => h.1)).toFun pa.s)) (P.res_id W)
        have hr2 := congrArg (fun m => m.toFun ((P.res (show OpenLe W pb.U from fun _ h => h.2)).toFun pb.s)) (P.res_id W)
        dsimp only [abId] at hr1 hr2
        rw [hr1, hr2, h1, h2, (P.sec W).add_comm]
  add_neg a := by
    induction a using Quot.ind with
    | _ pa =>
      apply Quot.sound
      refine ⟨pa.U, pa.hx, fun _ h => ⟨h, h⟩, fun _ _ => trivial, ?_⟩
      dsimp only
      rw [AbHom.map_add]
      have h1 := congrArg (fun m => m.toFun pa.s)
        (P.res_comp (show OpenLe (openInter pa.U pa.U) pa.U from fun _ h => h.1)
          (show OpenLe pa.U (openInter pa.U pa.U) from fun _ h => ⟨h, h⟩))
      have h2 := congrArg (fun m => m.toFun ((P.sec pa.U).neg pa.s))
        (P.res_comp (show OpenLe (openInter pa.U pa.U) pa.U from fun _ h => h.2)
          (show OpenLe pa.U (openInter pa.U pa.U) from fun _ h => ⟨h, h⟩))
      have hrid := congrArg (fun m => m.toFun pa.s) (P.res_id pa.U)
      have hrid2 := congrArg (fun m => m.toFun ((P.sec pa.U).neg pa.s)) (P.res_id pa.U)
      have hz : ∀ {A B : AbGroup} (u : AbHom A B), u.toFun A.zero = B.zero := by
        intro A B u
        have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
          rw [← u.map_add, A.zero_add]
        have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
        rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
        exact k2
      dsimp only [abComp, abId] at h1 h2 hrid hrid2
      rw [h1, h2, hrid, hrid2, (P.sec pa.U).add_neg, hz]

/-- Canonical germ map `P(U) → P_x` for `x ∈ U`. -/
def germ {X : TopSpace} (P : Presheaf X) {U : OpenSet X} (x : X.Pt) (hx : U.1 x) :
    AbHom (P.sec U) (stalkAb P x) where
  toFun s := Quot.mk (StalkRel P x) ⟨U, hx, s⟩
  map_add s t := by
    apply Quot.sound
    refine ⟨U, hx, fun _ h => h, fun _ h => ⟨h, h⟩, ?_⟩
    dsimp only
    rw [AbHom.map_add, AbHom.map_add]
    have h1 := congrArg (fun m => m.toFun s)
      (P.res_comp (show OpenLe (openInter U U) U from fun _ h => h.1)
        (show OpenLe U (openInter U U) from fun _ h => ⟨h, h⟩))
    have h2 := congrArg (fun m => m.toFun t)
      (P.res_comp (show OpenLe (openInter U U) U from fun _ h => h.2)
        (show OpenLe U (openInter U U) from fun _ h => ⟨h, h⟩))
    dsimp only [abComp] at h1 h2
    rw [h1, h2]

/-- Map on stalks induced by a presheaf morphism. -/
def stalkMap {X : TopSpace} {P Q : Presheaf X} (f : PresheafHom P Q) (x : X.Pt) :
    AbHom (stalkAb P x) (stalkAb Q x) where
  toFun := Quot.lift
    (fun a => Quot.mk (StalkRel Q x) ⟨a.U, a.hx, (f.app a.U).toFun a.s⟩)
    (by
      intro a b h
      rcases h with ⟨W, hxW, h1, h2, heq⟩
      apply Quot.sound
      refine ⟨W, hxW, h1, h2, ?_⟩
      dsimp only
      have n1 := congrArg (fun m => m.toFun a.s) (f.nat h1)
      have n2 := congrArg (fun m => m.toFun b.s) (f.nat h2)
      dsimp only [abComp] at n1 n2
      rw [n1, n2, heq])
  map_add a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb =>
        let W := openInter pa.U pb.U
        apply Quot.sound
        refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => h, fun _ h => h, ?_⟩
        dsimp only
        rw [(f.app W).map_add]
        have n1 := congrArg (fun m => m.toFun pa.s)
          (f.nat (show OpenLe W pa.U from fun _ h => h.1))
        have n2 := congrArg (fun m => m.toFun pb.s)
          (f.nat (show OpenLe W pb.U from fun _ h => h.2))
        dsimp only [abComp] at n1 n2
        rw [n1, n2]

/-- Local compatibility predicate for sheafification of a presheaf `P` over `U`. -/
def IsLocallySection {X : TopSpace} (P : Presheaf X) (U : OpenSet X)
    (s : ∀ x : X.Pt, U.1 x → (stalkAb P x).Carrier) : Prop :=
  ∀ x, U.1 x → ∃ (V : OpenSet X) (_ : V.1 x) (hVU : OpenLe V U) (t : (P.sec V).Carrier),
    ∀ y (hy : V.1 y), s y (hVU y hy) = (germ P y hy).toFun t

/-- Sections abelian group of the sheafification of `P` over `U`. -/
def sheafifySec {X : TopSpace} (P : Presheaf X) (U : OpenSet X) : AbGroup where
  Carrier := { s : ∀ x, U.1 x → (stalkAb P x).Carrier // IsLocallySection P U s }
  zero := ⟨fun x _ => (stalkAb P x).zero, fun x hx =>
    ⟨U, hx, fun _ h => h, (P.sec U).zero, fun y hy => by
      apply Quot.sound
      refine ⟨U, hy, fun _ _ => trivial, fun _ h => h, ?_⟩
      dsimp only
      have hz : ∀ {A B : AbGroup} (u : AbHom A B), u.toFun A.zero = B.zero := by
        intro A B u
        have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
          rw [← u.map_add, A.zero_add]
        have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
        rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
        exact k2
      rw [hz, hz]⟩⟩
  add s₁ s₂ := ⟨fun x hx => (stalkAb P x).add (s₁.1 x hx) (s₂.1 x hx), fun x hx => by
    rcases s₁.2 x hx with ⟨V₁, hx1, h1, t₁, ht₁⟩
    rcases s₂.2 x hx with ⟨V₂, hx2, h2, t₂, ht₂⟩
    let W := openInter V₁ V₂
    let a₁ := (P.res (show OpenLe W V₁ from fun _ h => h.1)).toFun t₁
    let a₂ := (P.res (show OpenLe W V₂ from fun _ h => h.2)).toFun t₂
    refine ⟨W, ⟨hx1, hx2⟩, fun y hy => h1 y hy.1, (P.sec W).add a₁ a₂, fun y hy => ?_⟩
    have h1' : s₁.1 y (h1 y hy.1) = (germ P y hy).toFun a₁ :=
      (ht₁ y hy.1).trans (Quot.sound ⟨W, hy, fun _ h => h.1, fun _ h => h,
        (congrArg (fun m => m.toFun a₁) (P.res_id W)).symm⟩)
    have h2' : s₂.1 y (h1 y hy.1) = (germ P y hy).toFun a₂ :=
      (ht₂ y hy.2).trans (Quot.sound ⟨W, hy, fun _ h => h.2, fun _ h => h,
        (congrArg (fun m => m.toFun a₂) (P.res_id W)).symm⟩)
    exact (congrArg₂ (stalkAb P y).add h1' h2').trans ((germ P y hy).map_add a₁ a₂).symm⟩
  neg s := ⟨fun x hx => (stalkAb P x).neg (s.1 x hx), fun x hx => by
    rcases s.2 x hx with ⟨V, hxV, hVU, t, ht⟩
    refine ⟨V, hxV, hVU, (P.sec V).neg t, fun y hy => ?_⟩
    dsimp only; rw [ht y hy]; rfl⟩
  add_assoc a b c := Subtype.ext (funext fun x => funext fun hx =>
    (stalkAb P x).add_assoc (a.1 x hx) (b.1 x hx) (c.1 x hx))
  zero_add a := Subtype.ext (funext fun x => funext fun hx =>
    (stalkAb P x).zero_add (a.1 x hx))
  add_comm a b := Subtype.ext (funext fun x => funext fun hx =>
    (stalkAb P x).add_comm (a.1 x hx) (b.1 x hx))
  add_neg a := Subtype.ext (funext fun x => funext fun hx =>
    (stalkAb P x).add_neg (a.1 x hx))

/-- Sheafification of a presheaf `P` of abelian groups on `X`. -/
def sheafify {X : TopSpace} (P : Presheaf X) : Sheaf X where
  sec := sheafifySec P
  res {U V} hVU := {
    toFun s := ⟨fun x hx => s.1 x (hVU x hx), fun x hx => by
      rcases s.2 x (hVU x hx) with ⟨W, hxW, hWU, t, ht⟩
      let W' := openInter W V
      refine ⟨W', ⟨hxW, hx⟩, fun _ h => h.2, (P.res (show OpenLe W' W from fun _ h => h.1)).toFun t, fun y hy => ?_⟩
      exact (ht y hy.1).trans (Quot.sound ⟨W', hy, fun _ h => h.1, fun _ h => h,
        (congrArg (fun m => m.toFun ((P.res (show OpenLe W' W from fun _ h => h.1)).toFun t)) (P.res_id W')).symm⟩)⟩
    map_add _ _ := Subtype.ext rfl
  }
  res_id _ := AbHom.mk.injEq .. |>.mpr (funext fun _ => Subtype.ext rfl)
  res_comp _ _ := AbHom.mk.injEq .. |>.mpr (funext fun _ => Subtype.ext rfl)
  locality cov hle hcov s t hagree := by
    apply Subtype.ext
    funext x hx
    rcases hcov x hx with ⟨i, hxi⟩
    exact congrArg (fun m => m.1 x hxi) (hagree i)
  gluing cov hle hcov fam hcompat := by
    let g : ∀ x, _ → (stalkAb P x).Carrier := fun x hx =>
      let i := Classical.choose (hcov x hx)
      (fam i).1 x (Classical.choose_spec (hcov x hx))
    have hg_eq : ∀ i x (hxi : (cov i).1 x), g x (hle i x hxi) = (fam i).1 x hxi := by
      intro i x hxi
      let j := Classical.choose (hcov x (hle i x hxi))
      have hxj : (cov j).1 x := Classical.choose_spec (hcov x (hle i x hxi))
      exact congrArg (fun m => m.1 x ⟨hxj, hxi⟩) (hcompat j i)
    refine ⟨⟨g, fun x hx => ?_⟩, fun i => Subtype.ext (funext fun x => funext fun hxi => hg_eq i x hxi)⟩
    rcases hcov x hx with ⟨i, hxi⟩
    rcases (fam i).2 x hxi with ⟨V, hxV, hVi, t, ht⟩
    refine ⟨V, hxV, fun y hy => hle i y (hVi y hy), t, fun y hy => ?_⟩
    rw [hg_eq i y (hVi y hy), ht y hy]

/-- Functoriality of sheafification on presheaf morphisms. -/
def sheafifyMap {X : TopSpace} {P Q : Presheaf X} (f : PresheafHom P Q) :
    SheafHom (sheafify P) (sheafify Q) where
  app U := {
    toFun s := ⟨fun x hx => (stalkMap f x).toFun (s.1 x hx), fun x hx => by
      rcases s.2 x hx with ⟨V, hxV, hVU, t, ht⟩
      refine ⟨V, hxV, hVU, (f.app V).toFun t, fun y hy => ?_⟩
      dsimp only; rw [ht y hy]; rfl⟩
    map_add s₁ s₂ := Subtype.ext (funext fun x => funext fun hx =>
      (stalkMap f x).map_add (s₁.1 x hx) (s₂.1 x hx))
  }
  nat _ := AbHom.mk.injEq .. |>.mpr (funext fun _ => Subtype.ext rfl)

/-! ### 3. Tensor Product and Direct Sum of Sheaves, Flabbiness, and Flabby Dimension -/

/-- Presheaf tensor product `U ↦ F(U) ⊗_ℤ G(U)`. -/
def tensorPresheaf {X : TopSpace} (F G : Sheaf X) : Presheaf X where
  sec U := tensorAb (F.sec U) (G.sec U)
  res h := tensorAbMap (F.res h) (G.res h)
  res_id U := by
    apply AbHom.mk.injEq .. |>.mpr
    funext z
    induction z using Quot.ind with
    | _ l =>
      change Quot.mk (TensorRel _ _) (l.map _) = Quot.mk (TensorRel _ _) l
      have hmap : l.map (fun p => (p.1, (F.res (fun _ h => h)).toFun p.2.1,
          (G.res (fun _ h => h)).toFun p.2.2)) = l := by
        rw [F.res_id U, G.res_id U]
        induction l with
        | nil => rfl
        | cons p xs ih => rcases p with ⟨s, a, b⟩; simp [abId]
      rw [hmap]
  res_comp hVU hWV := by
    apply AbHom.mk.injEq .. |>.mpr
    funext z
    induction z using Quot.ind with
    | _ l =>
      change Quot.mk (TensorRel _ _) ((l.map _).map _) = Quot.mk (TensorRel _ _) (l.map _)
      rw [List.map_map]
      have hF := F.res_comp hVU hWV
      have hG := G.res_comp hVU hWV
      have hfun : (fun p : Bool × (F.sec _).Carrier × (G.sec _).Carrier =>
          (p.1, (F.res hWV).toFun ((F.res hVU).toFun p.2.1),
            (G.res hWV).toFun ((G.res hVU).toFun p.2.2))) =
          (fun p => (p.1, (F.res (fun x hx => hVU x (hWV x hx))).toFun p.2.1,
            (G.res (fun x hx => hVU x (hWV x hx))).toFun p.2.2)) := by
        funext p
        have hF' := congrArg (fun m => m.toFun p.2.1) hF
        have hG' := congrArg (fun m => m.toFun p.2.2) hG
        dsimp only [abComp] at hF' hG'
        rw [hF', hG']
      congr 1
      exact congrArg (fun fn => l.map fn) hfun

/-- Sheaf tensor product `F ⊗_ℤ G`. -/
def sheafTensor {X : TopSpace} (F G : Sheaf X) : Sheaf X :=
  sheafify (tensorPresheaf F G)

/-- Functoriality of sheaf tensor product. -/
def sheafTensorMap {X : TopSpace} {F₁ F₂ G₁ G₂ : Sheaf X}
    (f : SheafHom F₁ F₂) (g : SheafHom G₁ G₂) :
    SheafHom (sheafTensor F₁ G₁) (sheafTensor F₂ G₂) :=
  sheafifyMap {
    app := fun U => tensorAbMap (f.app U) (g.app U)
    nat := fun h => by
      apply AbHom.mk.injEq .. |>.mpr
      funext z
      induction z using Quot.ind with
      | _ l =>
        change Quot.mk (TensorRel _ _) ((l.map _).map _) =
          Quot.mk (TensorRel _ _) ((l.map _).map _)
        rw [List.map_map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        have nf := congrArg (fun m => m.toFun p.2.1) (f.nat h)
        have ng := congrArg (fun m => m.toFun p.2.2) (g.nat h)
        dsimp only [abComp] at nf ng
        dsimp only [Function.comp_apply]
        rw [nf, ng]
  }

/-- Presheaf direct sum `U ↦ ⨁_{i : I} F_i(U)`. -/
def directSumPresheaf {X : TopSpace} (I : Type) (F : I → Sheaf X) : Presheaf X where
  sec U := directSumAb I (fun i => (F i).sec U)
  res h := {
    toFun f := ⟨fun i => ((F i).res h).toFun (f.1 i), by
      rcases f.2 with ⟨l, hl⟩
      refine ⟨l, fun i hi => ?_⟩
      dsimp only
      rw [hl i hi]
      have hz : ∀ {A B : AbGroup} (u : AbHom A B), u.toFun A.zero = B.zero := by
        intro A B u
        have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
          rw [← u.map_add, A.zero_add]
        have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
        rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
        exact k2
      exact hz ((F i).res h)⟩
    map_add f g := Subtype.ext (funext fun i => ((F i).res h).map_add (f.1 i) (g.1 i))
  }
  res_id U := AbHom.mk.injEq .. |>.mpr (funext fun f => Subtype.ext (funext fun i => by
    exact congrArg (fun m => m.toFun (f.1 i)) ((F i).res_id U)))
  res_comp hVU hWV := AbHom.mk.injEq .. |>.mpr (funext fun f => Subtype.ext (funext fun i => by
    exact congrArg (fun m => m.toFun (f.1 i)) ((F i).res_comp hVU hWV)))

/-- Sheaf direct sum `⨁_{i : I} F_i`. -/
def sheafDirectSum {X : TopSpace} (I : Type) (F : I → Sheaf X) : Sheaf X :=
  sheafify (directSumPresheaf I F)

/-- Exactness of `F --f--> G --g--> H` in `Sh(X, Ab)` (checked on all stalks). -/
def SheafExact {X : TopSpace} {F G H : Sheaf X} (f : SheafHom F G) (g : SheafHom G H) : Prop :=
  ∀ x : X.Pt, AbExact (stalkMap f x) (stalkMap g x)

/-- Injectivity of a sheaf morphism (checked on all stalks). -/
def SheafInjective {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) : Prop :=
  ∀ x : X.Pt, ∀ a b : (stalkAb F.toPresheaf x).Carrier,
    (stalkMap f x).toFun a = (stalkMap f x).toFun b → a = b

/-- Surjectivity of a sheaf morphism (checked on all stalks). -/
def SheafSurjective {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) : Prop :=
  ∀ x : X.Pt, ∀ b : (stalkAb G.toPresheaf x).Carrier,
    ∃ a : (stalkAb F.toPresheaf x).Carrier, (stalkMap f x).toFun a = b

/-- A sheaf `F` on `X` is flabby (flasque) if every restriction `F(U) → F(V)` is surjective. -/
def Flabby {X : TopSpace} (F : Sheaf X) : Prop :=
  ∀ (U V : OpenSet X) (h : OpenLe V U) (s : (F.sec V).Carrier),
    ∃ t : (F.sec U).Carrier, (F.res h).toFun t = s

/-- A sheaf `F` on `X` is stalkwise torsion-free (flat over `ℤ`). -/
def StalkTorsionFree {X : TopSpace} (F : Sheaf X) : Prop :=
  ∀ x : X.Pt, AbTorsionFree (stalkAb F.toPresheaf x)

/-- A topological space `X` has flabby dimension `≤ d` if in every exact sequence
    `0 → F₀ → M₀ → M₁ → ⋯ → M_{d-1} → F_d → 0` with `M_0, ..., M_{d-1}` flabby,
    the final cokernel sheaf `F_d` is flabby. -/
def HasFlabbyDim (X : TopSpace) (d : Nat) : Prop :=
  ∀ (objs : Fin (d + 2) → Sheaf X)
    (maps : ∀ i : Fin (d + 1), SheafHom (objs i.castSucc) (objs i.succ)),
    SheafInjective (maps ⟨0, Nat.zero_lt_succ d⟩) →
    SheafSurjective (maps ⟨d, Nat.lt_succ_self d⟩) →
    (∀ i : Fin d, SheafExact (maps i.castSucc) (maps i.succ)) →
    (∀ i : Fin d, Flabby (objs ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩)) →
    Flabby (objs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩)

/-! ### 4. Unbounded Cochain Complexes of Sheaves, Tensor Products, K-flat, and K-flabby -/

/-- Unbounded cochain complex of sheaves of abelian groups on `X`. -/
structure SheafComplex (X : TopSpace) where
  obj : Int → Sheaf X
  d : ∀ n : Int, SheafHom (obj n) (obj (n + 1))
  d_comp : ∀ n : Int, sheafComp (d (n + 1)) (d n) = sheafZero (obj n) (obj (n + 1 + 1))

/-- Morphism of unbounded cochain complexes of sheaves on `X`. -/
structure ComplexMor {X : TopSpace} (K L : SheafComplex X) where
  f : ∀ n : Int, SheafHom (K.obj n) (L.obj n)
  comm : ∀ n : Int, sheafComp (L.d n) (f n) = sheafComp (f (n + 1)) (K.d n)

/-- Stalk cochain complex `K_x` at a point `x : X.Pt`. -/
def stalkComplex {X : TopSpace} (K : SheafComplex X) (x : X.Pt) : AbComplex where
  obj n := stalkAb (K.obj n).toPresheaf x
  d n := stalkMap (K.d n) x
  d_comp n := by
    apply AbHom.mk.injEq .. |>.mpr
    funext z
    induction z using Quot.ind with
    | _ p =>
      have h0 := congrArg (fun m => (m.app p.U).toFun p.s) (K.d_comp n)
      dsimp only [sheafComp, sheafZero, abComp, abZero] at h0
      change Quot.mk (StalkRel _ x)
        ⟨p.U, p.hx, ((K.d (n + 1)).app p.U).toFun (((K.d n).app p.U).toFun p.s)⟩ =
        (stalkAb (K.obj (n + 1 + 1)).toPresheaf x).zero
      rw [h0]
      apply Quot.sound
      refine ⟨p.U, p.hx, fun _ h => h, fun _ _ => trivial, ?_⟩
      dsimp only
      have hz : ∀ {A B : AbGroup} (u : AbHom A B), u.toFun A.zero = B.zero := by
        intro A B u
        have k1 : B.add (u.toFun A.zero) (u.toFun A.zero) = u.toFun A.zero := by
          rw [← u.map_add, A.zero_add]
        have k2 := congrArg (fun t => B.add t (B.neg (u.toFun A.zero))) k1
        rw [B.add_assoc, B.add_neg, B.add_comm (u.toFun A.zero) B.zero, B.zero_add] at k2
        exact k2
      rw [hz, hz]

/-- Cochain map on stalks induced by `φ : ComplexMor K L`. -/
def stalkComplexMor {X : TopSpace} {K L : SheafComplex X} (φ : ComplexMor K L) (x : X.Pt) :
    AbComplexMor (stalkComplex K x) (stalkComplex L x) where
  f n := stalkMap (φ.f n) x
  comm n := by
    apply AbHom.mk.injEq .. |>.mpr
    funext z
    induction z using Quot.ind with
    | _ p =>
      have hc := congrArg (fun m => (m.app p.U).toFun p.s) (φ.comm n)
      dsimp only [sheafComp, abComp] at hc
      exact congrArg (fun s => Quot.mk (StalkRel _ x) ⟨p.U, p.hx, s⟩) hc

/-- Sections cochain complex `Γ(U, K)` on an open subset `U`. -/
def sectionsComplex {X : TopSpace} (K : SheafComplex X) (U : OpenSet X) : AbComplex where
  obj n := (K.obj n).sec U
  d n := (K.d n).app U
  d_comp n := congrArg (fun m => m.app U) (K.d_comp n)

/-- Induced cochain map `Γ(U, φ) : Γ(U, K) → Γ(U, L)`. -/
def sectionsComplexMor {X : TopSpace} {K L : SheafComplex X}
    (φ : ComplexMor K L) (U : OpenSet X) :
    AbComplexMor (sectionsComplex K U) (sectionsComplex L U) where
  f n := (φ.f n).app U
  comm n := congrArg (fun m => m.app U) (φ.comm n)

/-- A complex of sheaves is acyclic if every stalk complex `K_x` is acyclic. -/
def Acyclic {X : TopSpace} (K : SheafComplex X) : Prop :=
  ∀ x : X.Pt, AbComplexAcyclic (stalkComplex K x)

/-- A morphism of complexes of sheaves is a quasi-isomorphism if it induces a
    quasi-isomorphism on every stalk complex `K_x → L_x`. -/
def QuasiIso {X : TopSpace} {K L : SheafComplex X} (φ : ComplexMor K L) : Prop :=
  ∀ x : X.Pt, AbComplexQuasiIso (stalkComplexMor φ x)

/-- Sign `(-1)^r` acting on an abelian group. -/
def intSignAction (A : AbGroup) (r : Int) (x : A.Carrier) : A.Carrier :=
  if r % 2 = 0 then x else A.neg x

/-- Homomorphism `x ↦ (-1)^r x` on an abelian group. -/
def intSignHom (A : AbGroup) (r : Int) : AbHom A A where
  toFun := intSignAction A r
  map_add x y := by
    dsimp only [intSignAction]
    by_cases h : r % 2 = 0
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      have h1 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
        rw [A.add_assoc x y, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
          A.add_assoc (A.neg x), A.add_neg, A.add_comm (A.neg x) A.zero, A.zero_add, A.add_neg]
      have h2 := congrArg (fun z => A.add (A.neg (A.add x y)) z) h1
      rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)) (A.add x y), A.add_neg,
        A.zero_add, A.add_comm _ A.zero, A.zero_add] at h2
      exact h2.symm

/-- Cast along an index equality in the left factor of a sheaf tensor product. -/
def castTensorLeft {X : TopSpace} (A : Int → Sheaf X) (G : Sheaf X) (U : OpenSet X)
    {k₁ k₂ : Int} (h : k₁ = k₂) (x : ((sheafTensor (A k₁) G).sec U).Carrier) :
    ((sheafTensor (A k₂) G).sec U).Carrier := h ▸ x

/-- Presheaf-level differential for the total tensor product `A ⊗ B` at degree `n`. -/
def complexTensorPreD {X : TopSpace} (A B : SheafComplex X) (n : Int) :
    PresheafHom
      (directSumPresheaf Int fun r => sheafTensor (A.obj r) (B.obj (n - r)))
      (directSumPresheaf Int fun r => sheafTensor (A.obj r) (B.obj (n + 1 - r))) where
  app U := {
    toFun := fun f => ⟨fun r =>
      let t1 : ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U).Carrier :=
        castTensorLeft A.obj (B.obj (n + 1 - r)) U (Int.sub_add_cancel r 1)
          (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (n + 1 - r)))).app U).toFun
            ((show n - (r - 1) = n + 1 - r by omega) ▸ f.1 (r - 1)))
      let t2 : ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U).Carrier :=
        (intSignHom ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U) r).toFun
          ((show n - r + 1 = n + 1 - r by omega) ▸
            ((sheafTensorMap (sheafId (A.obj r)) (B.d (n - r))).app U).toFun (f.1 r))
      ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U).add t1 t2, by
      rcases f.2 with ⟨l, hl⟩
      refine ⟨l ++ l.map (· + 1), fun r hr => ?_⟩
      have hr1 : r ∉ l := fun h => hr (List.mem_append_left _ h)
      have hr2 : r - 1 ∉ l := fun h => hr (List.mem_append_right _ (List.mem_map.mpr ⟨r - 1, h, by omega⟩))
      have hmap_zero : ∀ {P Q : AbGroup} (u : AbHom P Q), u.toFun P.zero = Q.zero := by
        intro P Q u
        have k1 : Q.add (u.toFun P.zero) (u.toFun P.zero) = u.toFun P.zero := by
          rw [← u.map_add, P.zero_add]
        have k2 := congrArg (fun t => Q.add t (Q.neg (u.toFun P.zero))) k1
        rw [Q.add_assoc, Q.add_neg, Q.add_comm (u.toFun P.zero) Q.zero, Q.zero_add] at k2
        exact k2
      have hcast_zB : ∀ {F : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂),
          (hk ▸ ((sheafTensor F (B.obj k₁)).sec U).zero :
            ((sheafTensor F (B.obj k₂)).sec U).Carrier) =
          ((sheafTensor F (B.obj k₂)).sec U).zero := by
        intro _ _ _ hk; cases hk; rfl
      have hcast_zA : ∀ {G : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂),
          castTensorLeft A.obj G U hk ((sheafTensor (A.obj k₁) G).sec U).zero =
          ((sheafTensor (A.obj k₂) G).sec U).zero := by
        intro _ _ _ hk; cases hk; rfl
      dsimp only
      rw [hl (r - 1) hr2, hl r hr1, hcast_zB, hmap_zero, hcast_zA, hmap_zero, hcast_zB, hmap_zero,
        ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U).zero_add]⟩
    map_add := fun f g => Subtype.ext (funext fun r => by
      dsimp only [directSumPresheaf, directSumAb]
      have hcast_aB : ∀ {F : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
          (x y : ((sheafTensor F (B.obj k₁)).sec U).Carrier),
          (hk ▸ ((sheafTensor F (B.obj k₁)).sec U).add x y :
            ((sheafTensor F (B.obj k₂)).sec U).Carrier) =
          ((sheafTensor F (B.obj k₂)).sec U).add (hk ▸ x) (hk ▸ y) := by
        intro _ _ _ hk _ _; cases hk; rfl
      have hcast_aA : ∀ {G : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
          (x y : ((sheafTensor (A.obj k₁) G).sec U).Carrier),
          castTensorLeft A.obj G U hk (((sheafTensor (A.obj k₁) G).sec U).add x y) =
          ((sheafTensor (A.obj k₂) G).sec U).add (castTensorLeft A.obj G U hk x) (castTensorLeft A.obj G U hk y) := by
        intro _ _ _ hk _ _; cases hk; rfl
      rw [hcast_aB, ((sheafTensorMap _ _).app U).map_add, hcast_aA,
        ((sheafTensorMap _ _).app U).map_add, hcast_aB, (intSignHom _ r).map_add]
      let G := (sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec U
      have h4 : ∀ a b c d : G.Carrier,
          G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
        intro a b c d
        rw [G.add_assoc a b, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc a c]
      exact h4 _ _ _ _)
  }
  nat {U V} h := AbHom.mk.injEq .. |>.mpr (funext fun f => Subtype.ext (funext fun r => by
    dsimp only [directSumPresheaf, abComp]
    rw [((sheafTensor (A.obj r) (B.obj (n + 1 - r))).res h).map_add]
    have hn1 := congrArg (fun m => m.toFun ((show n - (r - 1) = n + 1 - r by omega) ▸ f.1 (r - 1)))
      ((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (n + 1 - r)))).nat h)
    have hn2 := congrArg (fun m => m.toFun (f.1 r))
      ((sheafTensorMap (sheafId (A.obj r)) (B.d (n - r))).nat h)
    have hcast_rB : ∀ {F : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
        (x : ((sheafTensor F (B.obj k₁)).sec U).Carrier),
        ((sheafTensor F (B.obj k₂)).res h).toFun (hk ▸ x) =
        hk ▸ ((sheafTensor F (B.obj k₁)).res h).toFun x := by
      intro _ _ _ hk _; cases hk; rfl
    have hcast_rA : ∀ {G : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
        (x : ((sheafTensor (A.obj k₁) G).sec U).Carrier),
        ((sheafTensor (A.obj k₂) G).res h).toFun (castTensorLeft A.obj G U hk x) =
        castTensorLeft A.obj G V hk (((sheafTensor (A.obj k₁) G).res h).toFun x) := by
      intro _ _ _ hk _; cases hk; rfl
    have hsign_res : ∀ {P Q : AbGroup} (u : AbHom P Q) (x : P.Carrier),
        u.toFun (intSignAction P r x) = intSignAction Q r (u.toFun x) := by
      intro P Q u x
      dsimp only [intSignAction]
      by_cases hpar : r % 2 = 0
      · simp only [hpar, ↓reduceIte]
      · simp only [hpar, ↓reduceIte]
        have hz : u.toFun P.zero = Q.zero := by
          have k1 : Q.add (u.toFun P.zero) (u.toFun P.zero) = u.toFun P.zero := by
            rw [← u.map_add, P.zero_add]
          have k2 := congrArg (fun t => Q.add t (Q.neg (u.toFun P.zero))) k1
          rw [Q.add_assoc, Q.add_neg, Q.add_comm (u.toFun P.zero) Q.zero, Q.zero_add] at k2
          exact k2
        have k1 : Q.add (u.toFun x) (u.toFun (P.neg x)) = Q.zero := by
          rw [← u.map_add, P.add_neg, hz]
        have k2 := congrArg (fun t => Q.add (Q.neg (u.toFun x)) t) k1
        rw [← Q.add_assoc, Q.add_comm (Q.neg (u.toFun x)) (u.toFun x), Q.add_neg,
          Q.zero_add, Q.add_comm _ Q.zero, Q.zero_add] at k2
        exact k2
    dsimp only [abComp, intSignHom] at hn1 hn2 ⊢
    rw [hcast_rA, hn1, hcast_rB, hsign_res, hcast_rB, hn2]))

/-- Total tensor product `A ⊗ B` of unbounded complexes of sheaves of abelian groups. -/
def complexTensor {X : TopSpace} (A B : SheafComplex X) : SheafComplex X where
  obj n := sheafDirectSum Int (fun r => sheafTensor (A.obj r) (B.obj (n - r)))
  d n := sheafifyMap (complexTensorPreD A B n)
  d_comp n := by
    have hcomp_eq : ∀ U
        (s : ((sheafDirectSum Int fun r => sheafTensor (A.obj r) (B.obj (n - r))).sec U).Carrier)
        (x : X.Pt) (hx : U.1 x),
        (((sheafComp (sheafifyMap (complexTensorPreD A B (n + 1)))
          (sheafifyMap (complexTensorPreD A B n))).app U).toFun s).1 x hx =
        (stalkAb (directSumPresheaf Int fun r => sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))) x).zero := by
      intro U s x hx
      rcases s.2 x hx with ⟨V, hxV, _, t, ht⟩
      change (stalkMap (complexTensorPreD A B (n + 1)) x).toFun
        ((stalkMap (complexTensorPreD A B n) x).toFun (s.1 x hx)) = _
      rw [ht x hxV]
      change Quot.mk (StalkRel _ x)
        ⟨V, hxV, ((complexTensorPreD A B (n + 1)).app V).toFun (((complexTensorPreD A B n).app V).toFun t)⟩ = _
      have hzero_sec : ∀ r : Int,
          (((complexTensorPreD A B (n + 1)).app V).toFun (((complexTensorPreD A B n).app V).toFun t)).1 r =
          ((sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))).sec V).zero := by
        intro r
        have hcomp_ten : ∀ {F₁ F₂ F₃ G₁ G₂ G₃ : Sheaf X}
            (f₁ : SheafHom F₁ F₂) (f₂ : SheafHom F₂ F₃)
            (g₁ : SheafHom G₁ G₂) (g₂ : SheafHom G₂ G₃),
            sheafComp (sheafTensorMap f₂ g₂) (sheafTensorMap f₁ g₁) =
            sheafTensorMap (sheafComp f₂ f₁) (sheafComp g₂ g₁) := by
          intro F₁ F₂ F₃ G₁ G₂ G₃ f₁ f₂ g₁ g₂
          have happ : ∀ W, abComp ((sheafTensorMap f₂ g₂).app W) ((sheafTensorMap f₁ g₁).app W) =
              (sheafTensorMap (sheafComp f₂ f₁) (sheafComp g₂ g₁)).app W := by
            intro W
            apply AbHom.mk.injEq .. |>.mpr
            funext u
            apply Subtype.ext
            funext y hy
            rcases u.2 y hy with ⟨W₀, hy0, _, q, hq⟩
            change (stalkMap _ y).toFun ((stalkMap _ y).toFun (u.1 y hy)) =
              (stalkMap _ y).toFun (u.1 y hy)
            rw [hq y hy0]
            induction q using Quot.ind with
            | _ l =>
              apply congrArg (fun z => Quot.mk (StalkRel (tensorPresheaf F₃ G₃) y) ⟨W₀, hy0, z⟩)
              change Quot.mk (TensorRel (F₃.sec W₀) (G₃.sec W₀)) ((l.map _).map _) =
                Quot.mk (TensorRel (F₃.sec W₀) (G₃.sec W₀)) (l.map _)
              rw [List.map_map]; rfl
          exact PresheafHom.mk.injEq .. |>.mpr (funext happ)
        have hzero_ten_l : ∀ {F₁ F₂ G₁ G₂ : Sheaf X} (g : SheafHom G₁ G₂),
            sheafTensorMap (sheafZero F₁ F₂) g = sheafZero (sheafTensor F₁ G₁) (sheafTensor F₂ G₂) := by
          intro F₁ F₂ G₁ G₂ g
          have happ : ∀ W, (sheafTensorMap (sheafZero F₁ F₂) g).app W =
              (sheafZero (sheafTensor F₁ G₁) (sheafTensor F₂ G₂)).app W := by
            intro W
            apply AbHom.mk.injEq .. |>.mpr
            funext u
            apply Subtype.ext
            funext y hy
            rcases u.2 y hy with ⟨W₀, hy0, _, q, hq⟩
            change (stalkMap _ y).toFun (u.1 y hy) = (stalkAb (tensorPresheaf F₂ G₂) y).zero
            rw [hq y hy0]
            induction q using Quot.ind with
            | _ l =>
              have hnil : TensorRel (F₂.sec W₀) (G₂.sec W₀)
                  (l.map fun p => (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2)) [] := by
                clear hq; induction l with
                | nil => exact TensorRel.refl []
                | cons p xs ih =>
                  have hc : (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2) ::
                      xs.map (fun p => (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2)) =
                      [(p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2)] ++
                      xs.map (fun p => (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2)) := rfl
                  rw [List.map_cons, hc]
                  exact TensorRel.app (TensorRel.zero_left p.1 _) ih
              have hq0 : Quot.mk (TensorRel (F₂.sec W₀) (G₂.sec W₀))
                  (l.map fun p => (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2)) =
                  (tensorAb (F₂.sec W₀) (G₂.sec W₀)).zero := Quot.sound hnil
              have hstep : Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y)
                  ⟨W₀, hy0, Quot.mk (TensorRel (F₂.sec W₀) (G₂.sec W₀))
                    (l.map fun p => (p.1, (F₂.sec W₀).zero, (g.app W₀).toFun p.2.2))⟩ =
                  Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y)
                    ⟨W₀, hy0, (tensorAb (F₂.sec W₀) (G₂.sec W₀)).zero⟩ :=
                congrArg (fun z => Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y) ⟨W₀, hy0, z⟩) hq0
              exact hstep.trans (Quot.sound ⟨W₀, hy0, fun _ h => h, fun _ _ => trivial, rfl⟩)
          exact PresheafHom.mk.injEq .. |>.mpr (funext happ)
        have hzero_ten_r : ∀ {F₁ F₂ G₁ G₂ : Sheaf X} (f : SheafHom F₁ F₂),
            sheafTensorMap f (sheafZero G₁ G₂) = sheafZero (sheafTensor F₁ G₁) (sheafTensor F₂ G₂) := by
          intro F₁ F₂ G₁ G₂ f
          have happ : ∀ W, (sheafTensorMap f (sheafZero G₁ G₂)).app W =
              (sheafZero (sheafTensor F₁ G₁) (sheafTensor F₂ G₂)).app W := by
            intro W
            apply AbHom.mk.injEq .. |>.mpr
            funext u
            apply Subtype.ext
            funext y hy
            rcases u.2 y hy with ⟨W₀, hy0, _, q, hq⟩
            change (stalkMap _ y).toFun (u.1 y hy) = (stalkAb (tensorPresheaf F₂ G₂) y).zero
            rw [hq y hy0]
            induction q using Quot.ind with
            | _ l =>
              have hnil : TensorRel (F₂.sec W₀) (G₂.sec W₀)
                  (l.map fun p => (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero)) [] := by
                clear hq; induction l with
                | nil => exact TensorRel.refl []
                | cons p xs ih =>
                  have hc : (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero) ::
                      xs.map (fun p => (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero)) =
                      [(p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero)] ++
                      xs.map (fun p => (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero)) := rfl
                  rw [List.map_cons, hc]
                  exact TensorRel.app (TensorRel.zero_right p.1 _) ih
              have hq0 : Quot.mk (TensorRel (F₂.sec W₀) (G₂.sec W₀))
                  (l.map fun p => (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero)) =
                  (tensorAb (F₂.sec W₀) (G₂.sec W₀)).zero := Quot.sound hnil
              have hstep : Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y)
                  ⟨W₀, hy0, Quot.mk (TensorRel (F₂.sec W₀) (G₂.sec W₀))
                    (l.map fun p => (p.1, (f.app W₀).toFun p.2.1, (G₂.sec W₀).zero))⟩ =
                  Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y)
                    ⟨W₀, hy0, (tensorAb (F₂.sec W₀) (G₂.sec W₀)).zero⟩ :=
                congrArg (fun z => Quot.mk (StalkRel (tensorPresheaf F₂ G₂) y) ⟨W₀, hy0, z⟩) hq0
              exact hstep.trans (Quot.sound ⟨W₀, hy0, fun _ h => h, fun _ _ => trivial, rfl⟩)
          exact PresheafHom.mk.injEq .. |>.mpr (funext happ)
        have hcast_aB : ∀ {F : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
            (x y : ((sheafTensor F (B.obj k₁)).sec V).Carrier),
            (hk ▸ ((sheafTensor F (B.obj k₁)).sec V).add x y :
              ((sheafTensor F (B.obj k₂)).sec V).Carrier) =
            ((sheafTensor F (B.obj k₂)).sec V).add (hk ▸ x) (hk ▸ y) := by
          intro _ _ _ hk _ _; cases hk; rfl
        have hcast_aA : ∀ {G : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂)
            (x y : ((sheafTensor (A.obj k₁) G).sec V).Carrier),
            castTensorLeft A.obj G V hk (((sheafTensor (A.obj k₁) G).sec V).add x y) =
            ((sheafTensor (A.obj k₂) G).sec V).add (castTensorLeft A.obj G V hk x) (castTensorLeft A.obj G V hk y) := by
          intro _ _ _ hk _ _; cases hk; rfl
        have hsign_hom : ∀ {P Q : AbGroup} (u : AbHom P Q) (k : Int) (x : P.Carrier),
            u.toFun (intSignAction P k x) = intSignAction Q k (u.toFun x) := by
          intro P Q u k x
          dsimp only [intSignAction]
          by_cases hpar : k % 2 = 0
          · simp only [hpar, ↓reduceIte]
          · simp only [hpar, ↓reduceIte]
            have hz : u.toFun P.zero = Q.zero := by
              have k1 : Q.add (u.toFun P.zero) (u.toFun P.zero) = u.toFun P.zero := by
                rw [← u.map_add, P.zero_add]
              have k2 := congrArg (fun t => Q.add t (Q.neg (u.toFun P.zero))) k1
              rw [Q.add_assoc, Q.add_neg, Q.add_comm (u.toFun P.zero) Q.zero, Q.zero_add] at k2
              exact k2
            have k1 : Q.add (u.toFun x) (u.toFun (P.neg x)) = Q.zero := by
              rw [← u.map_add, P.add_neg, hz]
            have k2 := congrArg (fun t => Q.add (Q.neg (u.toFun x)) t) k1
            rw [← Q.add_assoc, Q.add_comm (Q.neg (u.toFun x)) (u.toFun x), Q.add_neg,
              Q.zero_add, Q.add_comm _ Q.zero, Q.zero_add] at k2
            exact k2
        have hcast_sB : ∀ {F : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂) (m : Int)
            (x : ((sheafTensor F (B.obj k₁)).sec V).Carrier),
            (hk ▸ intSignAction ((sheafTensor F (B.obj k₁)).sec V) m x :
              ((sheafTensor F (B.obj k₂)).sec V).Carrier) =
            intSignAction ((sheafTensor F (B.obj k₂)).sec V) m (hk ▸ x) := by
          intro _ _ _ hk _ _; cases hk; rfl
        have hcast_sA : ∀ {G : Sheaf X} {k₁ k₂ : Int} (hk : k₁ = k₂) (m : Int)
            (x : ((sheafTensor (A.obj k₁) G).sec V).Carrier),
            castTensorLeft A.obj G V hk (intSignAction ((sheafTensor (A.obj k₁) G).sec V) m x) =
            intSignAction ((sheafTensor (A.obj k₂) G).sec V) m (castTensorLeft A.obj G V hk x) := by
          intro _ _ _ hk _ _; cases hk; rfl
        dsimp only [complexTensorPreD]
        let G := (sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))).sec V
        rw [hcast_aB, ((sheafTensorMap _ _).app V).map_add, hcast_aA,
          ((sheafTensorMap _ _).app V).map_add, hcast_aB, (intSignHom _ r).map_add]
        have hT1 : castTensorLeft A.obj (B.obj (n + 1 + 1 - r)) V (Int.sub_add_cancel r 1)
            (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (n + 1 + 1 - r)))).app V).toFun
              ((show n + 1 - (r - 1) = n + 1 + 1 - r by omega) ▸
                (castTensorLeft A.obj (B.obj (n + 1 - (r - 1))) V (Int.sub_add_cancel (r - 1) 1)
                  (((sheafTensorMap (A.d (r - 1 - 1)) (sheafId (B.obj (n + 1 - (r - 1))))).app V).toFun
                    ((show n - (r - 1 - 1) = n + 1 - (r - 1) by omega) ▸ t.1 (r - 1 - 1)))))) = G.zero := by
          have hk1 : n + 1 - (r - 1) = n + 1 + 1 - r := by omega
          have hk2 : n - (r - 1 - 1) = n + 1 - (r - 1) := by omega
          have hcomp : ∀ (k : Int) (x : ((sheafTensor (A.obj (r - 1 - 1)) (B.obj k)).sec V).Carrier),
              castTensorLeft A.obj (B.obj k) V (Int.sub_add_cancel r 1)
                (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj k))).app V).toFun
                  (castTensorLeft A.obj (B.obj k) V (Int.sub_add_cancel (r - 1) 1)
                    (((sheafTensorMap (A.d (r - 1 - 1)) (sheafId (B.obj k))).app V).toFun x))) =
              ((sheafTensor (A.obj r) (B.obj k)).sec V).zero := by
            intro k x
            have hda := A.d_comp (r - 1 - 1)
            have hc : sheafComp (sheafTensorMap (A.d (r - 1 - 1 + 1)) (sheafId (B.obj k)))
                (sheafTensorMap (A.d (r - 1 - 1)) (sheafId (B.obj k))) =
                sheafZero (sheafTensor (A.obj (r - 1 - 1)) (B.obj k))
                  (sheafTensor (A.obj (r - 1 - 1 + 1 + 1)) (B.obj k)) := by
              rw [hcomp_ten, hda, hzero_ten_l]
            have happ := congrArg (fun m => (m.app V).toFun x) hc
            dsimp only [sheafComp, sheafZero, abComp, abZero] at happ
            have hr1 : r - 1 - 1 + 1 = r - 1 := Int.sub_add_cancel (r - 1) 1
            have hr2 : r - 1 + 1 = r := Int.sub_add_cancel r 1
            have hgen : ∀ (a b c : Int) (h1 : a + 1 = b) (h2 : b + 1 = c)
                (u : ((sheafTensor (A.obj a) (B.obj k)).sec V).Carrier),
                ((sheafTensorMap (A.d (a + 1)) (sheafId (B.obj k))).app V).toFun
                  (((sheafTensorMap (A.d a) (sheafId (B.obj k))).app V).toFun u) =
                ((sheafTensor (A.obj (a + 1 + 1)) (B.obj k)).sec V).zero →
                (castTensorLeft A.obj (B.obj k) V h2 (((sheafTensorMap (A.d b) (sheafId (B.obj k))).app V).toFun
                  (castTensorLeft A.obj (B.obj k) V h1 (((sheafTensorMap (A.d a) (sheafId (B.obj k))).app V).toFun u)))) =
                ((sheafTensor (A.obj c) (B.obj k)).sec V).zero := by
              intro a b c h1 h2 u hu; cases h1; cases h2; exact hu
            exact hgen (r - 1 - 1) (r - 1) r hr1 hr2 x happ
          have hmove : ∀ {k₁ k₂ : Int} (hk : k₁ = k₂)
              (y : ((sheafTensor (A.obj (r - 1 - 1 + 1)) (B.obj k₁)).sec V).Carrier),
              (hk ▸ castTensorLeft A.obj (B.obj k₁) V (Int.sub_add_cancel (r - 1) 1) y :
                ((sheafTensor (A.obj (r - 1)) (B.obj k₂)).sec V).Carrier) =
              castTensorLeft A.obj (B.obj k₂) V (Int.sub_add_cancel (r - 1) 1) (hk ▸ y) := by
            intro _ _ hk _; cases hk; rfl
          have hmove2 : ∀ {k₁ k₂ : Int} (hk : k₁ = k₂)
              (z : ((sheafTensor (A.obj (r - 1 - 1)) (B.obj k₁)).sec V).Carrier),
              (hk ▸ (((sheafTensorMap (A.d (r - 1 - 1)) (sheafId (B.obj k₁))).app V).toFun z) :
                ((sheafTensor (A.obj (r - 1 - 1 + 1)) (B.obj k₂)).sec V).Carrier) =
              ((sheafTensorMap (A.d (r - 1 - 1)) (sheafId (B.obj k₂))).app V).toFun (hk ▸ z) := by
            intro _ _ hk _; cases hk; rfl
          rw [hmove hk1, hmove2 hk1]
          exact hcomp (n + 1 + 1 - r) (hk1 ▸ hk2 ▸ t.1 (r - 1 - 1))
        have hT4 : (intSignHom ((sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))).sec V) r).toFun
            ((show n + 1 - r + 1 = n + 1 + 1 - r by omega) ▸
              (((sheafTensorMap (sheafId (A.obj r)) (B.d (n + 1 - r))).app V).toFun
                ((intSignHom ((sheafTensor (A.obj r) (B.obj (n + 1 - r))).sec V) r).toFun
                  ((show n - r + 1 = n + 1 - r by omega) ▸
                    (((sheafTensorMap (sheafId (A.obj r)) (B.d (n - r))).app V).toFun (t.1 r)))))) = G.zero := by
          dsimp only [intSignHom]
          rw [hsign_hom, hcast_sB]
          have h1 : n - r + 1 = n + 1 - r := by omega
          have h2 : n + 1 - r + 1 = n + 1 + 1 - r := by omega
          have hgen : ∀ (k₁ k₂ k₃ : Int) (e1 : k₁ + 1 = k₂) (e2 : k₂ + 1 = k₃)
              (u : ((sheafTensor (A.obj r) (B.obj k₁)).sec V).Carrier),
              e2 ▸ (((sheafTensorMap (sheafId (A.obj r)) (B.d k₂)).app V).toFun
                (e1 ▸ (((sheafTensorMap (sheafId (A.obj r)) (B.d k₁)).app V).toFun u))) =
              ((sheafTensor (A.obj r) (B.obj k₃)).sec V).zero := by
            intro k₁ k₂ k₃ e1 e2 u
            cases e1; cases e2
            have hc : sheafComp (sheafTensorMap (sheafId (A.obj r)) (B.d (k₁ + 1)))
                (sheafTensorMap (sheafId (A.obj r)) (B.d k₁)) =
                sheafZero (sheafTensor (A.obj r) (B.obj k₁))
                  (sheafTensor (A.obj r) (B.obj (k₁ + 1 + 1))) := by
              rw [hcomp_ten, B.d_comp k₁, hzero_ten_r]
            exact congrArg (fun m => (m.app V).toFun u) hc
          rw [hgen (n - r) (n + 1 - r) (n + 1 + 1 - r) h1 h2 (t.1 r)]
          dsimp only [intSignAction]
          have hneg0 : G.neg G.zero = G.zero := by
            have h0 := G.add_neg G.zero; rw [G.zero_add] at h0; exact h0
          by_cases hpar : r % 2 = 0
          · simp only [hpar, ↓reduceIte]; rfl
          · simp only [hpar, ↓reduceIte]; exact hneg0
        have hT23 : G.add
            (castTensorLeft A.obj (B.obj (n + 1 + 1 - r)) V (Int.sub_add_cancel r 1)
              (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (n + 1 + 1 - r)))).app V).toFun
                ((show n + 1 - (r - 1) = n + 1 + 1 - r by omega) ▸
                  ((intSignHom ((sheafTensor (A.obj (r - 1)) (B.obj (n + 1 - (r - 1)))).sec V) (r - 1)).toFun
                    ((show n - (r - 1) + 1 = n + 1 - (r - 1) by omega) ▸
                      (((sheafTensorMap (sheafId (A.obj (r - 1))) (B.d (n - (r - 1)))).app V).toFun (t.1 (r - 1))))))))
            ((intSignHom ((sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))).sec V) r).toFun
              ((show n + 1 - r + 1 = n + 1 + 1 - r by omega) ▸
                (((sheafTensorMap (sheafId (A.obj r)) (B.d (n + 1 - r))).app V).toFun
                  (castTensorLeft A.obj (B.obj (n + 1 - r)) V (Int.sub_add_cancel r 1)
                    (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (n + 1 - r)))).app V).toFun
                      ((show n - (r - 1) = n + 1 - r by omega) ▸ t.1 (r - 1))))))) = G.zero := by
          dsimp only [intSignHom]
          rw [hcast_sB, hsign_hom, hcast_sA]
          have hcomm : ∀ (a b : Int) (hab : a + 1 = b)
              (k₁ k₂ k₃ k₄ : Int) (e1 : k₁ + 1 = k₂) (e2 : k₂ = k₄) (e3 : k₁ = k₃) (e4 : k₃ + 1 = k₄)
              (u : ((sheafTensor (A.obj a) (B.obj k₁)).sec V).Carrier),
              (castTensorLeft A.obj (B.obj k₄) V hab (((sheafTensorMap (A.d a) (sheafId (B.obj k₄))).app V).toFun
                (e2 ▸ (e1 ▸ (((sheafTensorMap (sheafId (A.obj a)) (B.d k₁)).app V).toFun u))))) =
              e4 ▸ (((sheafTensorMap (sheafId (A.obj b)) (B.d k₃)).app V).toFun
                (castTensorLeft A.obj (B.obj k₃) V hab (((sheafTensorMap (A.d a) (sheafId (B.obj k₃))).app V).toFun (e3 ▸ u)))) := by
            intro a b hab k₁ k₂ k₃ k₄ e1 e2 e3 e4 u
            cases hab; cases e1; cases e3; cases e4
            have hlr : sheafComp (sheafTensorMap (A.d a) (sheafId (B.obj (k₁ + 1))))
                (sheafTensorMap (sheafId (A.obj a)) (B.d k₁)) =
                sheafComp (sheafTensorMap (sheafId (A.obj (a + 1))) (B.d k₁))
                (sheafTensorMap (A.d a) (sheafId (B.obj k₁))) := by
              rw [hcomp_ten, hcomp_ten]; rfl
            exact congrArg (fun m => (m.app V).toFun u) hlr
          rw [hcomm (r - 1) r (Int.sub_add_cancel r 1)
            (n - (r - 1)) (n + 1 - (r - 1)) (n + 1 - r) (n + 1 + 1 - r)
            (by omega) (by omega) (by omega) (by omega) (t.1 (r - 1))]
          dsimp only [intSignAction]
          by_cases hpar : r % 2 = 0
          · have hpar' : ¬ ((r - 1) % 2 = 0) := by omega
            simp only [hpar, hpar', ↓reduceIte]
            rw [G.add_comm, G.add_neg]
          · have hpar' : (r - 1) % 2 = 0 := by omega
            simp only [hpar, hpar', ↓reduceIte]
            exact G.add_neg _
        change G.add (G.add _ _) (G.add _ _) = G.zero
        rw [hT1, G.zero_add, hT4, G.add_comm _ G.zero, G.zero_add]
        exact hT23
      have hsec_eq : ((complexTensorPreD A B (n + 1)).app V).toFun (((complexTensorPreD A B n).app V).toFun t) =
          ((directSumPresheaf Int fun r =>
            sheafTensor (A.obj r) (B.obj (n + 1 + 1 - r))).sec V).zero :=
        Subtype.ext (funext hzero_sec)
      rw [hsec_eq]
      exact Quot.sound ⟨V, hxV, fun _ h => h, fun _ _ => trivial, rfl⟩
    exact PresheafHom.mk.injEq .. |>.mpr (funext fun U => AbHom.mk.injEq .. |>.mpr
      (funext fun s => Subtype.ext (funext fun x => funext fun hx => hcomp_eq U s x hx)))

/-- Presheaf-level right map `id_A ⊗ φ` at degree `n`. -/
def complexTensorPreMapRight {X : TopSpace} (A : SheafComplex X)
    {K L : SheafComplex X} (φ : ComplexMor K L) (n : Int) :
    PresheafHom
      (directSumPresheaf Int fun r => sheafTensor (A.obj r) (K.obj (n - r)))
      (directSumPresheaf Int fun r => sheafTensor (A.obj r) (L.obj (n - r))) where
  app U := {
    toFun := fun g => ⟨fun r => ((sheafTensorMap (sheafId (A.obj r)) (φ.f (n - r))).app U).toFun (g.1 r), by
      rcases g.2 with ⟨l, hl⟩
      refine ⟨l, fun r hr => ?_⟩
      dsimp only
      rw [hl r hr]
      have hz : ∀ {P Q : AbGroup} (u : AbHom P Q), u.toFun P.zero = Q.zero := by
        intro P Q u
        have k1 : Q.add (u.toFun P.zero) (u.toFun P.zero) = u.toFun P.zero := by
          rw [← u.map_add, P.zero_add]
        have k2 := congrArg (fun t => Q.add t (Q.neg (u.toFun P.zero))) k1
        rw [Q.add_assoc, Q.add_neg, Q.add_comm (u.toFun P.zero) Q.zero, Q.zero_add] at k2
        exact k2
      exact hz _⟩
    map_add := fun g₁ g₂ => Subtype.ext (funext fun r =>
      ((sheafTensorMap (sheafId (A.obj r)) (φ.f (n - r))).app U).map_add (g₁.1 r) (g₂.1 r))
  }
  nat h := AbHom.mk.injEq .. |>.mpr (funext fun g => Subtype.ext (funext fun r =>
    congrArg (fun m => m.toFun (g.1 r))
      ((sheafTensorMap (sheafId (A.obj r)) (φ.f (n - r))).nat h)))

/-- Induced morphism `id_A ⊗ φ : A ⊗ K → A ⊗ L` on complex tensor products. -/
def complexTensorMapRight {X : TopSpace} (A : SheafComplex X)
    {K L : SheafComplex X} (φ : ComplexMor K L) :
    ComplexMor (complexTensor A K) (complexTensor A L) where
  f n := sheafifyMap (complexTensorPreMapRight A φ n)
  comm n := by
    have hcomp_ten : ∀ {F₁ F₂ F₃ G₁ G₂ G₃ : Sheaf X}
        (f₁ : SheafHom F₁ F₂) (f₂ : SheafHom F₂ F₃)
        (g₁ : SheafHom G₁ G₂) (g₂ : SheafHom G₂ G₃),
        sheafComp (sheafTensorMap f₂ g₂) (sheafTensorMap f₁ g₁) =
        sheafTensorMap (sheafComp f₂ f₁) (sheafComp g₂ g₁) := by
      intro F₁ F₂ F₃ G₁ G₂ G₃ f₁ f₂ g₁ g₂
      have happ : ∀ W, abComp ((sheafTensorMap f₂ g₂).app W) ((sheafTensorMap f₁ g₁).app W) =
          (sheafTensorMap (sheafComp f₂ f₁) (sheafComp g₂ g₁)).app W := by
        intro W
        apply AbHom.mk.injEq .. |>.mpr
        funext u
        apply Subtype.ext
        funext y hy
        rcases u.2 y hy with ⟨W₀, hy0, _, q, hq⟩
        change (stalkMap _ y).toFun ((stalkMap _ y).toFun (u.1 y hy)) =
          (stalkMap _ y).toFun (u.1 y hy)
        rw [hq y hy0]
        induction q using Quot.ind with
        | _ l =>
          apply congrArg (fun z => Quot.mk (StalkRel (tensorPresheaf F₃ G₃) y) ⟨W₀, hy0, z⟩)
          change Quot.mk (TensorRel (F₃.sec W₀) (G₃.sec W₀)) ((l.map _).map _) =
            Quot.mk (TensorRel (F₃.sec W₀) (G₃.sec W₀)) (l.map _)
          rw [List.map_map]; rfl
      exact PresheafHom.mk.injEq .. |>.mpr (funext happ)
    exact PresheafHom.mk.injEq .. |>.mpr (funext fun U => AbHom.mk.injEq .. |>.mpr (funext fun s =>
      Subtype.ext (funext fun x => funext fun hx => by
        rcases s.2 x hx with ⟨V, hxV, _, t, ht⟩
        dsimp only [sheafComp, sheafifyMap, abComp, complexTensor]
        rw [ht x hxV]
        apply congrArg (fun z => Quot.mk (StalkRel (directSumPresheaf Int fun r =>
          sheafTensor (A.obj r) (L.obj (n + 1 - r))) x) ⟨V, hxV, z⟩)
        apply Subtype.ext
        funext r
        dsimp only [complexTensorPreD, complexTensorPreMapRight]
        rw [((sheafTensorMap (sheafId (A.obj r)) (φ.f (n + 1 - r))).app V).map_add]
        have h1 : n - (r - 1) = n + 1 - r := by omega
        have h2 : n - r + 1 = n + 1 - r := by omega
        have hsign_hom : ∀ {P Q : AbGroup} (u : AbHom P Q) (k : Int) (z : P.Carrier),
            u.toFun (intSignAction P k z) = intSignAction Q k (u.toFun z) := by
          intro P Q u k z
          dsimp only [intSignAction]
          by_cases hpar : k % 2 = 0
          · simp only [hpar, ↓reduceIte]
          · simp only [hpar, ↓reduceIte]
            have hz : u.toFun P.zero = Q.zero := by
              have k1 : Q.add (u.toFun P.zero) (u.toFun P.zero) = u.toFun P.zero := by
                rw [← u.map_add, P.zero_add]
              have k2 := congrArg (fun m => Q.add m (Q.neg (u.toFun P.zero))) k1
              rw [Q.add_assoc, Q.add_neg, Q.add_comm (u.toFun P.zero) Q.zero, Q.zero_add] at k2
              exact k2
            have k1 : Q.add (u.toFun z) (u.toFun (P.neg z)) = Q.zero := by
              rw [← u.map_add, P.add_neg, hz]
            have k2 := congrArg (fun m => Q.add (Q.neg (u.toFun z)) m) k1
            rw [← Q.add_assoc, Q.add_comm (Q.neg (u.toFun z)) (u.toFun z), Q.add_neg,
              Q.zero_add, Q.add_comm _ Q.zero, Q.zero_add] at k2
            exact k2
        have hA_term : castTensorLeft A.obj (L.obj (n + 1 - r)) V (Int.sub_add_cancel r 1)
            (((sheafTensorMap (A.d (r - 1)) (sheafId (L.obj (n + 1 - r)))).app V).toFun
              (h1 ▸ ((sheafTensorMap (sheafId (A.obj (r - 1))) (φ.f (n - (r - 1)))).app V).toFun (t.1 (r - 1)))) =
            ((sheafTensorMap (sheafId (A.obj r)) (φ.f (n + 1 - r))).app V).toFun
              (castTensorLeft A.obj (K.obj (n + 1 - r)) V (Int.sub_add_cancel r 1)
                (((sheafTensorMap (A.d (r - 1)) (sheafId (K.obj (n + 1 - r)))).app V).toFun
                  (h1 ▸ t.1 (r - 1)))) := by
          have hgen : ∀ (a b : Int) (hab : a + 1 = b) (k₁ k₂ : Int) (hk : k₁ = k₂)
              (u : ((sheafTensor (A.obj a) (K.obj k₁)).sec V).Carrier),
              castTensorLeft A.obj (L.obj k₂) V hab (((sheafTensorMap (A.d a) (sheafId (L.obj k₂))).app V).toFun
                (hk ▸ ((sheafTensorMap (sheafId (A.obj a)) (φ.f k₁)).app V).toFun u)) =
              ((sheafTensorMap (sheafId (A.obj b)) (φ.f k₂)).app V).toFun
                (castTensorLeft A.obj (K.obj k₂) V hab (((sheafTensorMap (A.d a) (sheafId (K.obj k₂))).app V).toFun (hk ▸ u))) := by
            intro a b hab k₁ k₂ hk u
            cases hab; cases hk
            have hlr : sheafComp (sheafTensorMap (A.d a) (sheafId (L.obj k₁)))
                (sheafTensorMap (sheafId (A.obj a)) (φ.f k₁)) =
                sheafComp (sheafTensorMap (sheafId (A.obj (a + 1))) (φ.f k₁))
                (sheafTensorMap (A.d a) (sheafId (K.obj k₁))) := by
              rw [hcomp_ten, hcomp_ten]; rfl
            exact congrArg (fun m => (m.app V).toFun u) hlr
          exact hgen (r - 1) r (Int.sub_add_cancel r 1) (n - (r - 1)) (n + 1 - r) h1 (t.1 (r - 1))
        have hB_term : (intSignHom ((sheafTensor (A.obj r) (L.obj (n + 1 - r))).sec V) r).toFun
            (h2 ▸ ((sheafTensorMap (sheafId (A.obj r)) (L.d (n - r))).app V).toFun
              (((sheafTensorMap (sheafId (A.obj r)) (φ.f (n - r))).app V).toFun (t.1 r))) =
            ((sheafTensorMap (sheafId (A.obj r)) (φ.f (n + 1 - r))).app V).toFun
              ((intSignHom ((sheafTensor (A.obj r) (K.obj (n + 1 - r))).sec V) r).toFun
                (h2 ▸ ((sheafTensorMap (sheafId (A.obj r)) (K.d (n - r))).app V).toFun (t.1 r))) := by
          have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ + 1 = k₂)
              (u : ((sheafTensor (A.obj r) (K.obj k₁)).sec V).Carrier),
              (intSignHom ((sheafTensor (A.obj r) (L.obj k₂)).sec V) r).toFun
                (hk ▸ ((sheafTensorMap (sheafId (A.obj r)) (L.d k₁)).app V).toFun
                  (((sheafTensorMap (sheafId (A.obj r)) (φ.f k₁)).app V).toFun u)) =
              ((sheafTensorMap (sheafId (A.obj r)) (φ.f k₂)).app V).toFun
                ((intSignHom ((sheafTensor (A.obj r) (K.obj k₂)).sec V) r).toFun
                  (hk ▸ ((sheafTensorMap (sheafId (A.obj r)) (K.d k₁)).app V).toFun u)) := by
            intro k₁ k₂ hk u
            cases hk
            dsimp only [intSignHom]
            rw [hsign_hom]
            congr 1
            have hlr : sheafComp (sheafTensorMap (sheafId (A.obj r)) (L.d k₁))
                (sheafTensorMap (sheafId (A.obj r)) (φ.f k₁)) =
                sheafComp (sheafTensorMap (sheafId (A.obj r)) (φ.f (k₁ + 1)))
                (sheafTensorMap (sheafId (A.obj r)) (K.d k₁)) := by
              rw [hcomp_ten, hcomp_ten, φ.comm k₁]
            exact congrArg (fun m => (m.app V).toFun u) hlr
          exact hgen (n - r) (n + 1 - r) h2 (t.1 r)
        rw [hA_term, hB_term])))

/-- A complex `K` of sheaves is K-flat (Spaltenstein 1988) if tensoring with `K`
    preserves acyclicity of all unbounded complexes `A`. -/
def KFlat {X : TopSpace} (K : SheafComplex X) : Prop :=
  ∀ A : SheafComplex X, Acyclic A → Acyclic (complexTensor A K)

/-- A complex `L` of sheaves is K-flabby (K-limp) if every term `L^n` is flabby
    and whenever `L` is acyclic, `Γ(U, L)` is acyclic for every open `U`. -/
def KFlabby {X : TopSpace} (L : SheafComplex X) : Prop :=
  (∀ n : Int, Flabby (L.obj n)) ∧
  (Acyclic L → ∀ U : OpenSet X, AbComplexAcyclic (sectionsComplex L U))

/-! ### 5. Main Theorem (MO 281744) -/

/-- On any topological space `X` of finite flabby dimension `≤ d`, there exists a
    functorial resolution `res` on unbounded complexes of sheaves of abelian groups
    with a natural quasi-isomorphism `aug K : K → res K` such that:
    1. Every `res K` is K-flabby (every term is flabby, and every acyclic complex
       of flabby sheaves has acyclic sections `Γ(U, -)` on every open `U`; in
       particular, every quasi-isomorphism between complexes of flabby sheaves
       induces a quasi-isomorphism on `Γ(U, -)`).
    2. For every complex `A` and every `K`, `id_A ⊗ aug K : A ⊗ K → A ⊗ res K`
       is a quasi-isomorphism; consequently, whenever `K` is K-flat, `res K` is
       both K-flabby and K-flat.
    3. Whenever `K` is degreewise stalkwise torsion-free (flat over `ℤ`), every
       term of `res K` is simultaneously flabby and stalkwise torsion-free. -/
theorem main : ∀ (X : TopSpace) (d : Nat), HasFlabbyDim X d →
    ∃ (res : SheafComplex X → SheafComplex X)
      (resMap : ∀ {K L : SheafComplex X}, ComplexMor K L → ComplexMor (res K) (res L))
      (aug : ∀ K : SheafComplex X, ComplexMor K (res K)),
      (∀ (K L : SheafComplex X) (φ : ComplexMor K L) (n : Int),
        sheafComp ((resMap φ).f n) ((aug K).f n) = sheafComp ((aug L).f n) (φ.f n)) ∧
      (∀ K : SheafComplex X, QuasiIso (aug K)) ∧
      (∀ K : SheafComplex X, KFlabby (res K)) ∧
      (∀ (L₁ L₂ : SheafComplex X) (ψ : ComplexMor L₁ L₂),
        (∀ n, Flabby (L₁.obj n)) → (∀ n, Flabby (L₂.obj n)) →
        QuasiIso ψ → ∀ U : OpenSet X, AbComplexQuasiIso (sectionsComplexMor ψ U)) ∧
      (∀ (A K : SheafComplex X), QuasiIso (complexTensorMapRight A (aug K))) ∧
      (∀ K : SheafComplex X, KFlat K → KFlabby (res K) ∧ KFlat (res K)) ∧
      (∀ K : SheafComplex X, (∀ n, StalkTorsionFree (K.obj n)) →
        ∀ n, Flabby ((res K).obj n) ∧ StalkTorsionFree ((res K).obj n)) := by
  sorry

end

end OMA.S_mo_281744
