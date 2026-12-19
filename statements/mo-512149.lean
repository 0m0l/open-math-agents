import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 512149 ("Descent on twisted complexes"):
Given dg-categories B, C, D and dg-functors B --G--> D <--L-- C, the homotopy
fiber product B ×^h_D C has objects (M, N, φ) where φ ∈ D^0(G(M), L(N)) is
closed and invertible in H^0(D), and degree-i Hom-complex
  B^i(M₁, M₂) ⊕ C^i(N₁, N₂) ⊕ D^{i-1}(G(M₁), L(N₂)).
For a two-set affine open cover X = U ∪ V, proving that the descent dg-functor
  D : Tw_perf(X) -> Tw_perf(U) ×^h_{Tw_perf(U ∩ V)} Tw_perf(V)
is quasi-fully faithful reduces to the exactness of the homotopy-fiber-product
mapping cone and the quasi-isomorphism between the full simplicial Čech complex
on the two-set cover {U, V} and the two-term ordered complex (B ⊕ C -> D).

We formalize from first principles:
(1) Homotopy fiber product dg-category: for any cospan B --G--> D <--L-- C of
    dg-categories, B ×^h_D C with Koszul-signed composition
      (μ', ν', γ') ∘ (μ, ν, γ) = (μ'μ, ν'ν, γ'G(μ) + (-1)^j L(ν')γ)
    and shifted-cone differential
      d(μ, ν, γ) = (dμ, dν, -dγ + φ₂ G(μ) - L(ν) φ₁)
    satisfies all dg-category axioms: d² = 0, associativity, unitality,
    d(id) = 0, and the graded Leibniz rule.
(2) Mapping-cone short exact sequence and cocycle characterization: the Hom
    complex of B ×^h_D C sits in a canonical short exact sequence of cochain
    complexes 0 -> D[-1](GM₁, LN₂) -> (B ×^h_D C)(E₁, E₂) -> B(M₁, M₂) ⊕ C(N₁, N₂) -> 0,
    and a triple (μ, ν, γ) is closed iff dμ = 0, dν = 0, and φ₂G(μ) - L(ν)φ₁ = dγ.
(3) Quasi-fully faithfulness on a two-set cover {U, V} (full simplicial Čech
    quasi-isomorphism): for any diagram of abelian groups B --G--> D <--L-- C,
    the full simplicial Čech complex C^•_full({U, V}) satisfies δ² = 0, the
    descent projection D : C^•_full -> K^• and alternating section ι : K^• -> C^•_full
    are cochain maps with D ∘ ι = id, and D induces exact isomorphisms on H^0
    and H^1 while H^p(C^•_full) = 0 for all p ≥ 2.
-/

namespace OMA.S_mo_512149

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Koszul sign action (-1)^i · a on an abelian group A. -/
def zsign (A : AbGrp) (i : Int) (a : A.Carrier) : A.Carrier :=
  if i % 2 = 0 then a else A.neg a

/-- A small dg-category over ℤ. -/
structure DgCat where
  Obj : Type
  Hom : Obj → Obj → Int → AbGrp
  diff : ∀ {X Y : Obj} (i : Int), (Hom X Y i).Carrier → (Hom X Y (i + 1)).Carrier
  diff_zero : ∀ {X Y : Obj} (i : Int), diff i (Hom X Y i).zero = (Hom X Y (i + 1)).zero
  diff_add : ∀ {X Y : Obj} (i : Int) (f g : (Hom X Y i).Carrier),
    diff i ((Hom X Y i).add f g) = (Hom X Y (i + 1)).add (diff i f) (diff i g)
  diff_diff : ∀ {X Y : Obj} (i : Int) (f : (Hom X Y i).Carrier),
    diff (i + 1) (diff i f) = (Hom X Y (i + 1 + 1)).zero
  id : ∀ (X : Obj), (Hom X X 0).Carrier
  diff_id : ∀ (X : Obj), diff 0 (id X) = (Hom X X 1).zero
  comp : ∀ {X Y Z : Obj} {j i : Int},
    (Hom Y Z j).Carrier → (Hom X Y i).Carrier → (Hom X Z (j + i)).Carrier
  comp_zero_left : ∀ {X Y Z : Obj} {j i : Int} (f : (Hom X Y i).Carrier),
    comp (Hom Y Z j).zero f = (Hom X Z (j + i)).zero
  comp_zero_right : ∀ {X Y Z : Obj} {j i : Int} (g : (Hom Y Z j).Carrier),
    comp g (Hom X Y i).zero = (Hom X Z (j + i)).zero
  comp_add_left : ∀ {X Y Z : Obj} {j i : Int} (g₁ g₂ : (Hom Y Z j).Carrier)
    (f : (Hom X Y i).Carrier),
    comp ((Hom Y Z j).add g₁ g₂) f = (Hom X Z (j + i)).add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z : Obj} {j i : Int} (g : (Hom Y Z j).Carrier)
    (f₁ f₂ : (Hom X Y i).Carrier),
    comp g ((Hom X Y i).add f₁ f₂) = (Hom X Z (j + i)).add (comp g f₁) (comp g f₂)
  id_comp : ∀ {X Y : Obj} {i : Int} (f : (Hom X Y i).Carrier),
    comp (id Y) f = cast (congrArg (fun k => (Hom X Y k).Carrier) (Int.zero_add i).symm) f
  comp_id : ∀ {X Y : Obj} {i : Int} (f : (Hom X Y i).Carrier),
    comp f (id X) = cast (congrArg (fun k => (Hom X Y k).Carrier) (Int.add_zero i).symm) f
  comp_assoc : ∀ {W X Y Z : Obj} {k j i : Int}
    (h : (Hom Y Z k).Carrier) (g : (Hom X Y j).Carrier) (f : (Hom W X i).Carrier),
    comp h (comp g f) =
      cast (congrArg (fun m => (Hom W Z m).Carrier) (Int.add_assoc k j i))
        (comp (comp h g) f)
  leibniz : ∀ {X Y Z : Obj} {j i : Int}
    (g : (Hom Y Z j).Carrier) (f : (Hom X Y i).Carrier),
    diff (j + i) (comp g f) =
      (Hom X Z (j + i + 1)).add
        (cast (congrArg (fun m => (Hom X Z m).Carrier)
            (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc]))
          (comp (diff j g) f))
        (zsign (Hom X Z (j + i + 1)) j
          (cast (congrArg (fun m => (Hom X Z m).Carrier) (Int.add_assoc j i 1).symm)
            (comp g (diff i f))))

/-- A dg-functor between small dg-categories. -/
structure DgFunctor (B D : DgCat) where
  obj : B.Obj → D.Obj
  map : ∀ {X Y : B.Obj} {i : Int}, (B.Hom X Y i).Carrier → (D.Hom (obj X) (obj Y) i).Carrier
  map_zero : ∀ {X Y : B.Obj} (i : Int),
    map (B.Hom X Y i).zero = (D.Hom (obj X) (obj Y) i).zero
  map_add : ∀ {X Y : B.Obj} {i : Int} (f g : (B.Hom X Y i).Carrier),
    map ((B.Hom X Y i).add f g) = (D.Hom (obj X) (obj Y) i).add (map f) (map g)
  map_id : ∀ (X : B.Obj), map (B.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : B.Obj} {j i : Int}
    (g : (B.Hom Y Z j).Carrier) (f : (B.Hom X Y i).Carrier),
    map (B.comp g f) = D.comp (map g) (map f)
  map_diff : ∀ {X Y : B.Obj} {i : Int} (f : (B.Hom X Y i).Carrier),
    map (B.diff i f) = D.diff i (map f)

/-- A closed degree-0 morphism in D that becomes invertible in H^0(D). -/
def IsHoEquiv (D : DgCat) {X Y : D.Obj} (φ : (D.Hom X Y 0).Carrier) : Prop :=
  D.diff 0 φ = (D.Hom X Y 1).zero ∧
  ∃ (ψ : (D.Hom Y X 0).Carrier) (h₁ : (D.Hom X X (-1)).Carrier) (h₂ : (D.Hom Y Y (-1)).Carrier),
    D.diff 0 ψ = (D.Hom Y X 1).zero ∧
    (D.Hom X X 0).add (D.comp ψ φ) ((D.Hom X X 0).neg (D.id X)) = D.diff (-1) h₁ ∧
    (D.Hom Y Y 0).add (D.comp φ ψ) ((D.Hom Y Y 0).neg (D.id Y)) = D.diff (-1) h₂

/-- Objects of the homotopy fiber product B ×^h_D C. -/
structure HfpObj {B C D : DgCat} (G : DgFunctor B D) (L : DgFunctor C D) where
  objB : B.Obj
  objC : C.Obj
  gluing : (D.Hom (G.obj objB) (L.obj objC) 0).Carrier
  isEquiv : IsHoEquiv D gluing

/-- Degree-i morphisms in B ×^h_D C: B^i(M₁, M₂) ⊕ C^i(N₁, N₂) ⊕ D^{i-1}(GM₁, LN₂). -/
structure HfpHom {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    (E₁ E₂ : HfpObj G L) (i : Int) where
  mu : (B.Hom E₁.objB E₂.objB i).Carrier
  nu : (C.Hom E₁.objC E₂.objC i).Carrier
  gamma : (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i - 1)).Carrier

/-- Zero morphism in (B ×^h_D C)^i(E₁, E₂). -/
def hfpZero {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    (E₁ E₂ : HfpObj G L) (i : Int) : HfpHom E₁ E₂ i where
  mu := (B.Hom E₁.objB E₂.objB i).zero
  nu := (C.Hom E₁.objC E₂.objC i).zero
  gamma := (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i - 1)).zero

/-- Addition in (B ×^h_D C)^i(E₁, E₂). -/
def hfpAdd {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i : Int} (x y : HfpHom E₁ E₂ i) : HfpHom E₁ E₂ i where
  mu := (B.Hom E₁.objB E₂.objB i).add x.mu y.mu
  nu := (C.Hom E₁.objC E₂.objC i).add x.nu y.nu
  gamma := (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i - 1)).add x.gamma y.gamma

/-- Negation in (B ×^h_D C)^i(E₁, E₂). -/
def hfpNeg {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} {i : Int} (x : HfpHom E₁ E₂ i) : HfpHom E₁ E₂ i where
  mu := (B.Hom E₁.objB E₂.objB i).neg x.mu
  nu := (C.Hom E₁.objC E₂.objC i).neg x.nu
  gamma := (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i - 1)).neg x.gamma

/-- Identity morphism in (B ×^h_D C)^0(E, E). -/
def hfpId {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    (E : HfpObj G L) : HfpHom E E 0 where
  mu := B.id E.objB
  nu := C.id E.objC
  gamma := (D.Hom (G.obj E.objB) (L.obj E.objC) (0 - 1)).zero

/-- Connecting map Φ(μ, ν) = φ₂ G(μ) - L(ν) φ₁ ∈ D^i(G(M₁), L(N₂)). -/
def hfpPhi {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    (E₁ E₂ : HfpObj G L) (i : Int)
    (mu : (B.Hom E₁.objB E₂.objB i).Carrier)
    (nu : (C.Hom E₁.objC E₂.objC i).Carrier) :
    (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) i).Carrier :=
  (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) i).add
    (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
        (Int.zero_add i))
      (D.comp E₂.gluing (G.map mu)))
    ((D.Hom (G.obj E₁.objB) (L.obj E₂.objC) i).neg
      (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
          (Int.add_zero i))
        (D.comp (L.map nu) E₁.gluing)))

/-- Shifted-cone differential d(μ, ν, γ) = (dμ, dν, -dγ + φ₂ G(μ) - L(ν) φ₁). -/
def hfpDiff {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ : HfpObj G L} (i : Int) (x : HfpHom E₁ E₂ i) : HfpHom E₁ E₂ (i + 1) where
  mu := B.diff i x.mu
  nu := C.diff i x.nu
  gamma :=
    let A := D.Hom (G.obj E₁.objB) (L.obj E₂.objC) (i + 1 - 1)
    let h1 : i - 1 + 1 = i + 1 - 1 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-1) 1, ← Int.add_assoc]
    let h2 : i = i + 1 - 1 := (Int.add_sub_cancel i 1).symm
    A.add
      (A.neg (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier) h1)
        (D.diff (i - 1) x.gamma)))
      (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier) h2)
        (hfpPhi E₁ E₂ i x.mu x.nu))

/-- Koszul-signed composition (μ', ν', γ') ∘ (μ, ν, γ) = (μ'μ, ν'ν, γ'G(μ) + (-1)^j L(ν')γ). -/
def hfpComp {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}
    {E₁ E₂ E₃ : HfpObj G L} {j i : Int}
    (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i) : HfpHom E₁ E₃ (j + i) where
  mu := B.comp y.mu x.mu
  nu := C.comp y.nu x.nu
  gamma :=
    let A := D.Hom (G.obj E₁.objB) (L.obj E₃.objC) (j + i - 1)
    let h1 : j - 1 + i = j + i - 1 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-1) i, ← Int.add_assoc]
    let h2 : j + (i - 1) = j + i - 1 := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
    A.add
      (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) m).Carrier) h1)
        (D.comp y.gamma (G.map x.mu)))
      (zsign A j
        (cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₃.objC) m).Carrier) h2)
          (D.comp (L.map y.nu) x.gamma)))

/-- Boolean predicate checking whether a simplex consists purely of U (false). -/
def allFalse : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => (!(f ⟨0, Nat.zero_lt_succ n⟩)) && allFalse n (fun i => f i.succ)

/-- Boolean predicate checking whether a simplex consists purely of V (true). -/
def allTrue : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ && allTrue n (fun i => f i.succ)

/-- Simplicial face map ∂_k deleting the k-th vertex of a (p+1)-simplex. -/
def face {p : Nat} (k : Fin (p + 2)) (σ : Fin (p + 2) → Bool) : Fin (p + 1) → Bool :=
  fun i => σ (if i.val < k.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
              else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Alternating sum ∑_{k=0}^{n-1} (-1)^k f(k) in an abelian group A. -/
def altSum (A : AbGrp) : (n : Nat) → (Fin n → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (f ⟨0, Nat.zero_lt_succ n⟩) (A.neg (altSum A n (fun i => f i.succ)))

/-- A p-cochain in the full simplicial Čech complex of the two-set cover {U, V}. -/
structure CechCochain (B C D : AbGrp) (p : Nat) where
  valU : B.Carrier
  valV : C.Carrier
  valMix : (Fin (p + 1) → Bool) → D.Carrier
  mix_pureU : valMix (fun _ => false) = D.zero
  mix_pureV : valMix (fun _ => true) = D.zero

/-- Zero Čech p-cochain. -/
def cechZero (B C D : AbGrp) (p : Nat) : CechCochain B C D p where
  valU := B.zero
  valV := C.zero
  valMix _ := D.zero
  mix_pureU := rfl
  mix_pureV := rfl

/-- Restriction of a Čech p-cochain to D along any simplex τ ∈ {U, V}^{p+1}. -/
def evalInD {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) {p : Nat}
    (x : CechCochain B C D p) (τ : Fin (p + 1) → Bool) : D.Carrier :=
  if allFalse (p + 1) τ then G.toFun x.valU
  else if allTrue (p + 1) τ then L.toFun x.valV
  else x.valMix τ

/-- Simplicial Čech differential δ^p : C^p_full({U, V}) → C^{p+1}_full({U, V}). -/
def cechDiff {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D) (p : Nat)
    (x : CechCochain B C D p) : CechCochain B C D (p + 1) where
  valU := altSum B (p + 2) (fun _ => x.valU)
  valV := altSum C (p + 2) (fun _ => x.valV)
  valMix σ :=
    if allFalse (p + 2) σ || allTrue (p + 2) σ then D.zero
    else altSum D (p + 2) (fun k => evalInD G L x (face k σ))
  mix_pureU := by
    have h : allFalse (p + 2) (fun _ => false) = true := by
      induction p + 2 with
      | zero => rfl
      | succ n ih => exact ih
    simp [h]
  mix_pureV := by
    have h : allTrue (p + 2) (fun _ => true) = true := by
      induction p + 2 with
      | zero => rfl
      | succ n ih => exact ih
    simp [h]

/-- The 1-simplex (V, U) in the ordered two-set nerve. -/
def simplexVU : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

/-- Two-term homotopy-pullback complex differential d_K^0(b, c) = G(b) - L(c). -/
def twoTermDiff {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)
    (p : B.Carrier × C.Carrier) : D.Carrier :=
  D.add (G.toFun p.1) (D.neg (L.toFun p.2))

/-- Descent projection D^0 : C^0_full → B × C. -/
def descentProj0 {B C D : AbGrp} (x : CechCochain B C D 0) : B.Carrier × C.Carrier :=
  (x.valU, x.valV)

/-- Descent projection D^1 : C^1_full → D (evaluating on the ordered 1-simplex (V, U)). -/
def descentProj1 {B C D : AbGrp} (x : CechCochain B C D 1) : D.Carrier :=
  x.valMix simplexVU

/-- Alternating inclusion ι^0 : B × C → C^0_full. -/
def altIncl0 {B C D : AbGrp} (bc : B.Carrier × C.Carrier) : CechCochain B C D 0 where
  valU := bc.1
  valV := bc.2
  valMix _ := D.zero
  mix_pureU := rfl
  mix_pureV := rfl

/-- Alternating inclusion ι^1 : D → C^1_full (d on (V,U), -d on (U,V), 0 on pure). -/
def altIncl1 {B C D : AbGrp} (d : D.Carrier) : CechCochain B C D 1 where
  valU := B.zero
  valV := C.zero
  valMix σ :=
    if σ ⟨0, by decide⟩ && !(σ ⟨1, by decide⟩) then d
    else if !(σ ⟨0, by decide⟩) && σ ⟨1, by decide⟩ then D.neg d
    else D.zero
  mix_pureU := rfl
  mix_pureV := rfl

/-- Main theorem for MathOverflow 512149 (Descent on twisted complexes). -/
theorem main :
    -- (1) Homotopy fiber product B ×^h_D C is a genuine dg-category:
    --     d² = 0, d(id) = 0, unitality, associativity, and graded Leibniz rule.
    (∀ (B C D : DgCat) (G : DgFunctor B D) (L : DgFunctor C D),
      (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
        hfpDiff (i + 1) (hfpDiff i x) = hfpZero E₁ E₂ (i + 1 + 1)) ∧
      (∀ (E : HfpObj G L), hfpDiff 0 (hfpId E) = hfpZero E E 1) ∧
      (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
        hfpComp (hfpId E₂) x =
          cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.zero_add i).symm) x) ∧
      (∀ (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i),
        hfpComp x (hfpId E₁) =
          cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.add_zero i).symm) x) ∧
      (∀ (E₁ E₂ E₃ E₄ : HfpObj G L) (k j i : Int)
         (z : HfpHom E₃ E₄ k) (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i),
        hfpComp z (hfpComp y x) =
          cast (congrArg (fun m => HfpHom E₁ E₄ m) (Int.add_assoc k j i))
            (hfpComp (hfpComp z y) x)) ∧
      (∀ (E₁ E₂ E₃ : HfpObj G L) (j i : Int)
         (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i),
        hfpDiff (j + i) (hfpComp y x) =
          hfpAdd
            (cast (congrArg (fun m => HfpHom E₁ E₃ m)
                (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc]))
              (hfpComp (hfpDiff j y) x))
            (let term := cast (congrArg (fun m => HfpHom E₁ E₃ m) (Int.add_assoc j i 1).symm)
                           (hfpComp y (hfpDiff i x))
             if j % 2 = 0 then term else hfpNeg term))) ∧
    -- (2) Shifted mapping-cone short exact sequence and cocycle characterization:
    (∀ (B C D : DgCat) (G : DgFunctor B D) (L : DgFunctor C D)
       (E₁ E₂ : HfpObj G L) (i : Int),
      (∀ (mu : (B.Hom E₁.objB E₂.objB i).Carrier) (nu : (C.Hom E₁.objC E₂.objC i).Carrier),
        D.diff i (hfpPhi E₁ E₂ i mu nu) = hfpPhi E₁ E₂ (i + 1) (B.diff i mu) (C.diff i nu)) ∧
      (∀ (x : HfpHom E₁ E₂ i),
        hfpDiff i x = hfpZero E₁ E₂ (i + 1) ↔
        B.diff i x.mu = (B.Hom E₁.objB E₂.objB (i + 1)).zero ∧
        C.diff i x.nu = (C.Hom E₁.objC E₂.objC (i + 1)).zero ∧
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (Int.add_sub_cancel i 1).symm) (hfpPhi E₁ E₂ i x.mu x.nu) =
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
                    Int.add_comm (-1) 1, ← Int.add_assoc]))
          (D.diff (i - 1) x.gamma))) ∧
    -- (3) Quasi-fully faithfulness on a two-set cover {U, V}: full simplicial Čech
    --     complex C^•_full({U, V}) is quasi-isomorphic to the 2-term complex K^•
    --     via the descent projection D in every degree p ≥ 0.
    (∀ (B C D : AbGrp) (G : AbHom B D) (L : AbHom C D),
      -- (3a) δ² = 0 in all degrees p ≥ 0
      (∀ (p : Nat) (x : CechCochain B C D p),
        cechDiff G L (p + 1) (cechDiff G L p x) = cechZero B C D (p + 2)) ∧
      -- (3b) D and ι are chain maps with D ∘ ι = id
      (∀ (x : CechCochain B C D 0),
        descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x)) ∧
      (∀ (bc : B.Carrier × C.Carrier),
        descentProj0 (altIncl0 (D := D) bc) = bc ∧
        cechDiff G L 0 (altIncl0 (D := D) bc) = altIncl1 (twoTermDiff G L bc)) ∧
      (∀ (d : D.Carrier),
        descentProj1 (altIncl1 (B := B) (C := C) d) = d ∧
        cechDiff G L 1 (altIncl1 (B := B) (C := C) d) = cechZero B C D 2) ∧
      -- (3c) Exact isomorphism on H^0:
      (∀ (x : CechCochain B C D 0),
        cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero) ∧
      -- (3d) Exact isomorphism on H^1 (every 1-cocycle equals ι^1(D^1(x))):
      (∀ (x : CechCochain B C D 1),
        cechDiff G L 1 x = cechZero B C D 2 →
        x = altIncl1 (descentProj1 x) ∧
        ((∃ bc : B.Carrier × C.Carrier, twoTermDiff G L bc = descentProj1 x) ↔
         (∃ y : CechCochain B C D 0, cechDiff G L 0 y = x))) ∧
      -- (3e) Vanishing of all higher Čech cohomology H^p(C^•_full) = 0 for p ≥ 2:
      (∀ (p : Nat) (x : CechCochain B C D (p + 2)),
        cechDiff G L (p + 2) x = cechZero B C D (p + 3) →
        ∃ y : CechCochain B C D (p + 1), cechDiff G L (p + 1) y = x)) := by
  sorry

end OMA.S_mo_512149
