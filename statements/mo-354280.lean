import Mathlib.Init

/-!
# Kashiwara's Definition of Normal Crystal (MO 354280)

For a symmetrisable Kac-Moody algebra `g`, Kashiwara defines an abstract
`g`-crystal `B` to be *normal* if for every subset `J` of the Dynkin diagram
whose Levi subalgebra `g_J` is finite-dimensional, the restriction `B_J` is
isomorphic to the crystal of an integrable `U_q(g_J)`-module.

For the symmetrisable affine Kac-Moody algebra `sl_2^` (type `A_1^(1)`),
we formalize:
1. The finite-type Levi subsets `J ⊆ {0, 1}` are precisely the proper subsets
   (`J ≠ {0, 1}`).
2. Consequently, Kashiwara's normal condition for `sl_2^`-crystals cuts out
   precisely the class of seminormal `sl_2^`-crystals (where each `i`-string
   is finite and agrees with `eps_i, phi_i`).
3. Normality does NOT imply that `B` is isomorphic to the crystal of an
   integrable highest-weight `U_q(sl_2^)`-module (category `O_int`): there
   exists a non-empty, connected normal `sl_2^`-crystal with no highest-weight
   element, which therefore cannot be isomorphic to any crystal possessing a
   highest-weight element.
-/

namespace OMA.S_mo_354280

/-- A finite-rank symmetrisable generalized Cartan datum `(A, d, P, α, h)`. -/
structure SymmetrisableCartanDatum (n : Nat) where
  cartan : Fin n → Fin n → Int
  symmetriser : Fin n → Nat
  symmetriser_pos : ∀ i, 0 < symmetriser i
  diag_two : ∀ i, cartan i i = 2
  off_diag_nonpos : ∀ i j, i ≠ j → cartan i j ≤ 0
  zero_symm : ∀ i j, cartan i j = 0 ↔ cartan j i = 0
  symmetrisable : ∀ i j,
    Int.ofNat (symmetriser i) * cartan i j = Int.ofNat (symmetriser j) * cartan j i
  Weight : Type
  addWeight : Weight → Weight → Weight
  subWeight : Weight → Weight → Weight
  simpleRoot : Fin n → Weight
  corootPairing : Fin n → Weight → Int
  pairing_root : ∀ i j, corootPairing i (simpleRoot j) = cartan i j

/-- An abstract Kashiwara `g`-crystal over a symmetrisable Cartan datum. -/
structure AbstractCrystal {n : Nat} (D : SymmetrisableCartanDatum n) where
  Carrier : Type
  wt : Carrier → D.Weight
  e : Fin n → Carrier → Option Carrier
  f : Fin n → Carrier → Option Carrier
  eps : Fin n → Carrier → Int
  phi : Fin n → Carrier → Int
  phi_sub_eps : ∀ i b, phi i b - eps i b = D.corootPairing i (wt b)
  e_wt : ∀ i b b', e i b = some b' → wt b' = D.addWeight (wt b) (D.simpleRoot i)
  e_eps : ∀ i b b', e i b = some b' → eps i b' = eps i b - 1
  e_phi : ∀ i b b', e i b = some b' → phi i b' = phi i b + 1
  f_wt : ∀ i b b', f i b = some b' → wt b' = D.subWeight (wt b) (D.simpleRoot i)
  f_eps : ∀ i b b', f i b = some b' → eps i b' = eps i b + 1
  f_phi : ∀ i b b', f i b = some b' → phi i b' = phi i b - 1
  f_iff_e : ∀ i b b', f i b = some b' ↔ e i b' = some b

/-- Isomorphism of abstract `g`-crystals. -/
structure CrystalIso {n : Nat} {D : SymmetrisableCartanDatum n}
    (B₁ B₂ : AbstractCrystal D) where
  toFun : B₁.Carrier → B₂.Carrier
  invFun : B₂.Carrier → B₁.Carrier
  left_inv : ∀ b, invFun (toFun b) = b
  right_inv : ∀ b, toFun (invFun b) = b
  map_wt : ∀ b, B₂.wt (toFun b) = B₁.wt b
  map_e : ∀ i b, B₂.e i (toFun b) = (B₁.e i b).map toFun
  map_f : ∀ i b, B₂.f i (toFun b) = (B₁.f i b).map toFun
  map_eps : ∀ i b, B₂.eps i (toFun b) = B₁.eps i b
  map_phi : ∀ i b, B₂.phi i (toFun b) = B₁.phi i b

/-- Iterate a partial Kashiwara operator `k` times. -/
def iterOp {α : Type} (op : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | k + 1, x =>
    match op x with
    | none => none
    | some y => iterOp op k y

/-- A crystal is seminormal if `eps_i(b)` and `phi_i(b)` are non-negative and equal
the exact maximum number of applications of `e_i` and `f_i`. -/
def IsSeminormalCrystal {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) : Prop :=
  ∀ i b,
    0 ≤ B.eps i b ∧
    0 ≤ B.phi i b ∧
    (iterOp (B.e i) (B.eps i b).toNat b).isSome = true ∧
    iterOp (B.e i) ((B.eps i b).toNat + 1) b = none ∧
    (iterOp (B.f i) (B.phi i b).toNat b).isSome = true ∧
    iterOp (B.f i) ((B.phi i b).toNat + 1) b = none

/-- Raising operator on a disjoint union of standard irreducible `sl_2`-crystals
`B_{sl_2}(len c)`. -/
def sl2DirectSumE {C : Type} {len : C → Nat} :
    ((c : C) × Fin (len c + 1)) → Option ((c : C) × Fin (len c + 1))
  | ⟨c, ⟨k, hk⟩⟩ =>
    match k with
    | 0 => none
    | m + 1 => some ⟨c, ⟨m, Nat.lt_of_succ_lt hk⟩⟩

/-- Lowering operator on a disjoint union of standard irreducible `sl_2`-crystals
`B_{sl_2}(len c)`. -/
def sl2DirectSumF {C : Type} {len : C → Nat} :
    ((c : C) × Fin (len c + 1)) → Option ((c : C) × Fin (len c + 1))
  | ⟨c, ⟨k, _hk⟩⟩ =>
    if h : k + 1 < len c + 1 then
      some ⟨c, ⟨k + 1, h⟩⟩
    else
      none

/-- The restriction of `B` to a single vertex `i` is isomorphic to the crystal
of an integrable `U_q(sl_2)`-module (a disjoint union of irreducible `sl_2`-crystals). -/
def IsIntegrableSl2At {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) (i : Fin n) : Prop :=
  ∃ (C : Type) (len : C → Nat)
    (toComp : B.Carrier → (c : C) × Fin (len c + 1))
    (fromComp : ((c : C) × Fin (len c + 1)) → B.Carrier),
    (∀ b, fromComp (toComp b) = b) ∧
    (∀ x, toComp (fromComp x) = x) ∧
    (∀ b, sl2DirectSumE (toComp b) = (B.e i b).map toComp) ∧
    (∀ b, sl2DirectSumF (toComp b) = (B.f i b).map toComp) ∧
    (∀ b, B.eps i b = Int.ofNat (toComp b).2.val) ∧
    (∀ b, B.phi i b = Int.ofNat (len (toComp b).1 - (toComp b).2.val))

/-- Highest-weight element: annihilated by all raising operators `e_i`. -/
def IsHighestWeight {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) (b : B.Carrier) : Prop :=
  ∀ i, B.e i b = none

/-- Undirected crystal-graph adjacency (one step along `e_i` or `f_i`). -/
def CrystalStep {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) (b₁ b₂ : B.Carrier) : Prop :=
  ∃ i, B.e i b₁ = some b₂ ∨ B.f i b₁ = some b₂

/-- Reflexive-transitive closure of crystal-graph steps. -/
inductive CrystalReach {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) : B.Carrier → B.Carrier → Prop
  | refl (b : B.Carrier) : CrystalReach B b b
  | step {b₁ b₂ b₃ : B.Carrier} :
      CrystalStep B b₁ b₂ → CrystalReach B b₂ b₃ → CrystalReach B b₁ b₃

/-- A crystal is connected if any two elements are joined by a finite path of `e_i`/`f_i` steps. -/
def IsConnectedCrystal {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) : Prop :=
  ∀ b₁ b₂ : B.Carrier, CrystalReach B b₁ b₂

/-- The quadratic form `∑_{i,j} v_i (d_i A_{ij}) v_j` of the symmetrised Cartan matrix
on a rank-2 datum. -/
def rank2QuadForm (D : SymmetrisableCartanDatum 2) (v : Fin 2 → Int) : Int :=
  v 0 * Int.ofNat (D.symmetriser 0) * D.cartan 0 0 * v 0 +
  v 0 * Int.ofNat (D.symmetriser 0) * D.cartan 0 1 * v 1 +
  v 1 * Int.ofNat (D.symmetriser 1) * D.cartan 1 0 * v 0 +
  v 1 * Int.ofNat (D.symmetriser 1) * D.cartan 1 1 * v 1

/-- A subset `J` of a rank-2 Dynkin diagram has finite-type Levi subalgebra `g_J`
iff the symmetrised principal submatrix on `J` is strictly positive definite. -/
def IsFiniteTypeSubset (D : SymmetrisableCartanDatum 2) (J : Fin 2 → Bool) : Prop :=
  ∀ v : Fin 2 → Int,
    (∀ i, J i = false → v i = 0) →
    (∃ i, v i ≠ 0) →
    0 < rank2QuadForm D v

/-- The Cartan matrix of affine `sl_2^` (type `A_1^(1)`): `[[2, -2], [-2, 2]]`. -/
def affineSl2Cartan (i j : Fin 2) : Int :=
  if i = j then 2 else -2

/-- Simple roots of `sl_2^` in the Kac-Moody weight lattice `Z Λ_0 ⊕ Z Λ_1 ⊕ Z δ`. -/
def affineSl2Root (i : Fin 2) : Int × Int × Int :=
  if i.val = 0 then (2, -2, 1) else (-2, 2, 0)

/-- Simple coroots `h_0, h_1` of `sl_2^` paired with `Z Λ_0 ⊕ Z Λ_1 ⊕ Z δ`. -/
def affineSl2Coroot (i : Fin 2) (w : Int × Int × Int) : Int :=
  if i.val = 0 then w.1 else w.2.1

/-- The symmetrisable Kac-Moody Cartan datum for affine `sl_2^` (type `A_1^(1)`). -/
def affineSl2Datum : SymmetrisableCartanDatum 2 where
  cartan := affineSl2Cartan
  symmetriser := fun _ => 1
  symmetriser_pos := fun _ => Nat.zero_lt_one
  diag_two := fun i => by simp [affineSl2Cartan]
  off_diag_nonpos := fun i j hij => by simp [affineSl2Cartan, hij]
  zero_symm := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan]
  symmetrisable := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan]
  Weight := Int × Int × Int
  addWeight := fun x y => (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  subWeight := fun x y => (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
  simpleRoot := affineSl2Root
  corootPairing := affineSl2Coroot
  pairing_root := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan, affineSl2Root, affineSl2Coroot]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan, affineSl2Root, affineSl2Coroot]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [affineSl2Cartan, affineSl2Root, affineSl2Coroot]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [affineSl2Cartan, affineSl2Root, affineSl2Coroot]

/-- Kashiwara normality for an `sl_2^`-crystal: for every finite-type Levi subset `J`
of the Dynkin diagram and every vertex `i ∈ J`, the restriction to `{i}` is isomorphic
to the crystal of an integrable `U_q(sl_2)`-module. -/
def IsKashiwaraNormal (B : AbstractCrystal affineSl2Datum) : Prop :=
  ∀ J : Fin 2 → Bool, IsFiniteTypeSubset affineSl2Datum J →
    ∀ i : Fin 2, J i = true → IsIntegrableSl2At B i

/--
For the symmetrisable affine Kac-Moody algebra `sl_2^` (type `A_1^(1)`):
1. A subset `J ⊆ {0, 1}` of the Dynkin diagram is of finite type iff it is proper
   (`¬ (J 0 = true ∧ J 1 = true)`).
2. Kashiwara's normal condition for `sl_2^`-crystals is equivalent to seminormality.
3. Kashiwara's normal condition does NOT imply that `B` is isomorphic to the crystal
   of an integrable highest-weight `U_q(sl_2^)`-module: there exists a non-empty,
   connected normal `sl_2^`-crystal with no highest-weight element, which is therefore
   not isomorphic to any `sl_2^`-crystal possessing a highest-weight element.
-/
theorem main :
    (∀ J : Fin 2 → Bool,
      IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true)) ∧
    (∀ B : AbstractCrystal affineSl2Datum,
      IsKashiwaraNormal B ↔ IsSeminormalCrystal B) ∧
    (∃ B : AbstractCrystal affineSl2Datum,
      Nonempty B.Carrier ∧
      IsConnectedCrystal B ∧
      IsKashiwaraNormal B ∧
      (∀ b : B.Carrier, ¬ IsHighestWeight B b) ∧
      (∀ B' : AbstractCrystal affineSl2Datum,
        (∃ b' : B'.Carrier, IsHighestWeight B' b') →
        ¬ Nonempty (CrystalIso B B'))) := by
  sorry

end OMA.S_mo_354280
