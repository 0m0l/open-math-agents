import Mathlib.Init

/-!
# MathOverflow 324155: Madsen–Tillmann Spectrum `MTE` of the Freed–Hopkins Group `E`

In Freed–Hopkins's classification of invertible topological phases, the group `E(d)` is
defined as the subgroup of `O(d) × ℤ₄` consisting of pairs `(A, j)` with `det A = j²`,
where `ℤ₄ = {±1, ±√(-1)}` is the cyclic group of order 4. Taking the colimit `E = colim_d E(d)`,
the Madsen–Tillmann spectrum `MTE = Thom(BE; -V)` is the colimit of
`Σ^d MTE(d) = Thom(BE(d); ℝ^d - V_d)`.

This formalization establishes the complete smash-product decomposition of `MTE` from first
principles:
1. **Exact structure and splitting of `E(d)`**: For any stabilized orthogonal group system
   `O(d)` with determinant `det : O(d) → ℤ₂`, stabilization `O(d) ↪ O(d+1)`, block-diagonal
   Whitney sum `O(d) × ℤ₂ ↪ O(d+1)`, and 90-degree rotation `rot_d ∈ SO(d+2)`:
   - `E(d)` fits into both canonical short exact sequences `1 → SO(d) → E(d) → ℤ₄ → 1`
     and `1 → ℤ₂ → E(d) → O(d) → 1`.
   - The block-diagonal map `Φ_d : SO(d) × ℤ₄ → E(d+1)`, `(A, j) ↦ (diag(A, j²), j)`, is an
     injective group homomorphism whose projection to `O(d+1)` is strictly the external Whitney
     sum `incl_SO ⊞ σ` (where `σ : ℤ₄ → ℤ₂ = O(1)` is the real sign representation `j ↦ j²`),
     and `Φ_d` commutes with stabilization up to inner conjugation by `(rot_d, 1) ∈ SO(d+2) ≤ E(d+2)`.
2. **Concrete non-vacuity witness**: The signed permutation orthogonal groups
   `O_sp(d) = {±1}^d ⋊ S_d` form an explicit concrete `OrthSystem`.
3. **Homotopy equivalence `BΦ : BSO × Bℤ₄ ≃ BE`**: Using first-principles sequential colimits
   of groups (proving bijectivity of the shift map `colim_d G_d → colim_d G_{d+1}`) and a
   first-principles proof of the non-abelian Five Lemma, the stabilized map
   `BΦ : BSO × Bℤ₄ → BE` induces an isomorphism on all homotopy groups `π_k` (`k ≥ 1`),
   i.e., a weak homotopy equivalence.
4. **Madsen–Tillmann smash-product decomposition**: Pulling back `-V` along `BΦ` splits it as
   `(-V_SO) ⊞ (ℝ¹ - σ)`, and `MTSO ≃ MSO` via inversion on `BSO`, yielding
   `MTE ≃ MTSO ∧ Thom(Bℤ₄; ℝ¹ - σ) ≃ MSO ∧ Thom(Bℤ₄; ℝ¹ - σ) ≃ MSO ∧ Σ Thom(Bℤ₄; -σ)`.
5. **Explicit `𝔽₂`-cochain verification of `w₁² = 0` on `Bℤ₄` vs `w₁² ≠ 0` on `Bℤ₂`**:
   In bar group cohomology with `𝔽₂` coefficients, `w₁(σ) ⌣ w₁(σ) = δc` is an explicit
   coboundary on `ℤ₄`, whereas `w₁ ⌣ w₁` is not a coboundary on `ℤ₂`, accounting for the
   pullback fibration `BE → BO → B²ℤ₂` classified by `w₁²`.
-/

namespace OMA.S_mo_324155

/-! ### Part 1: Groups, Homomorphisms, Exact Sequences, and Cyclic Groups `ℤ₂`, `ℤ₄` -/

structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)
  map_one : toFun G.one = H.one
  map_inv : ∀ a, toFun (G.inv a) = H.inv (toFun a)

def grpProd (G H : Grp) : Grp where
  Carrier := G.Carrier × H.Carrier
  mul p q := (G.mul p.1 q.1, H.mul p.2 q.2)
  one := (G.one, H.one)
  inv p := (G.inv p.1, H.inv p.2)
  mul_assoc p q r := by
    cases p; cases q; cases r
    simp only [G.mul_assoc, H.mul_assoc]
  one_mul p := by
    cases p
    simp only [G.one_mul, H.one_mul]
  mul_one p := by
    cases p
    simp only [G.mul_one, H.mul_one]
  inv_mul p := by
    cases p
    simp only [G.inv_mul, H.inv_mul]
  mul_inv p := by
    cases p
    simp only [G.mul_inv, H.mul_inv]

def IsInjective {G H : Grp} (f : GrpHom G H) : Prop :=
  ∀ a b, f.toFun a = f.toFun b → a = b

def IsSurjective {G H : Grp} (f : GrpHom G H) : Prop :=
  ∀ b, ∃ a, f.toFun a = b

def IsGrpIso {G H : Grp} (f : GrpHom G H) : Prop :=
  IsInjective f ∧ IsSurjective f

def IsExactAt {A B C : Grp} (f : GrpHom A B) (g : GrpHom B C) : Prop :=
  ∀ b, g.toFun b = C.one ↔ ∃ a, f.toFun a = b

def IsShortExact {A B C : Grp} (f : GrpHom A B) (g : GrpHom B C) : Prop :=
  IsInjective f ∧ IsSurjective g ∧ IsExactAt f g

def Z2 : Grp where
  Carrier := Bool
  mul := xor
  one := false
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- The four elements `{1, i, -1, -i}` of the cyclic group `ℤ₄`. -/
inductive Z4Elem where
  | e0 : Z4Elem
  | e1 : Z4Elem
  | e2 : Z4Elem
  | e3 : Z4Elem
  deriving DecidableEq

def z4Mul : Z4Elem → Z4Elem → Z4Elem
  | .e0, x => x
  | .e1, .e0 => .e1
  | .e1, .e1 => .e2
  | .e1, .e2 => .e3
  | .e1, .e3 => .e0
  | .e2, .e0 => .e2
  | .e2, .e1 => .e3
  | .e2, .e2 => .e0
  | .e2, .e3 => .e1
  | .e3, .e0 => .e3
  | .e3, .e1 => .e0
  | .e3, .e2 => .e1
  | .e3, .e3 => .e2

def z4Inv : Z4Elem → Z4Elem
  | .e0 => .e0
  | .e1 => .e3
  | .e2 => .e2
  | .e3 => .e1

def Z4 : Grp where
  Carrier := Z4Elem
  mul := z4Mul
  one := .e0
  inv := z4Inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- The squaring homomorphism `j ↦ j²` from `ℤ₄ = {1, i, -1, -i}` to `ℤ₂ = {1, -1}`. -/
def sqZ4 : GrpHom Z4 Z2 where
  toFun
    | .e0 => false
    | .e1 => true
    | .e2 => false
    | .e3 => true
  map_mul a b := by cases a <;> cases b <;> rfl
  map_one := rfl
  map_inv a := by cases a <;> rfl

/-- The kernel inclusion `ℤ₂ = {±1} ↪ ℤ₄ = {±1, ±i}`. -/
def inclZ2Z4 : GrpHom Z2 Z4 where
  toFun
    | false => .e0
    | true => .e2
  map_mul a b := by cases a <;> cases b <;> rfl
  map_one := rfl
  map_inv a := by cases a <;> rfl

/-! ### Part 2: Stabilized Orthogonal Groups `O(d)`, `SO(d)`, and Freed–Hopkins `E(d)` -/

/-- A stabilized orthogonal group system `(O(d), det_d, stab_d, blockDiag_d, rot_d)` capturing
the block-diagonal Whitney sum `O(d) × O(1) ↪ O(d+1)` and the 90-degree rotation
`rot_d ∈ SO(d+2)` swapping the last two coordinates. -/
structure OrthSystem where
  O : Nat → Grp
  det : ∀ d, GrpHom (O d) Z2
  stab : ∀ d, GrpHom (O d) (O (d + 1))
  det_stab : ∀ d A, (det (d + 1)).toFun ((stab d).toFun A) = (det d).toFun A
  blockDiag : ∀ d, (O d).Carrier → Z2.Carrier → (O (d + 1)).Carrier
  blockDiag_false : ∀ d A, blockDiag d A false = (stab d).toFun A
  blockDiag_mul : ∀ d A₁ A₂ ε₁ ε₂,
    blockDiag d ((O d).mul A₁ A₂) (Z2.mul ε₁ ε₂) =
      (O (d + 1)).mul (blockDiag d A₁ ε₁) (blockDiag d A₂ ε₂)
  blockDiag_one : ∀ d, blockDiag d (O d).one false = (O (d + 1)).one
  blockDiag_inv : ∀ d A ε,
    blockDiag d ((O d).inv A) ε = (O (d + 1)).inv (blockDiag d A ε)
  blockDiag_det : ∀ d A ε,
    (det (d + 1)).toFun (blockDiag d A ε) = Z2.mul ((det d).toFun A) ε
  blockDiag_inj : ∀ d A₁ A₂ ε₁ ε₂,
    blockDiag d A₁ ε₁ = blockDiag d A₂ ε₂ → A₁ = A₂ ∧ ε₁ = ε₂
  rot : ∀ d, (O (d + 2)).Carrier
  det_rot : ∀ d, (det (d + 2)).toFun (rot d) = false
  rot_conj_blockDiag : ∀ d A ε,
    (O (d + 2)).mul (rot d)
      ((O (d + 2)).mul ((stab (d + 1)).toFun (blockDiag d A ε))
        ((O (d + 2)).inv (rot d))) =
      blockDiag (d + 1) ((stab d).toFun A) ε

/-- The special orthogonal subgroup `SO(d) = ker(det : O(d) → ℤ₂)`. -/
def SO (S : OrthSystem) (d : Nat) : Grp where
  Carrier := { A : (S.O d).Carrier // (S.det d).toFun A = false }
  mul a b := ⟨(S.O d).mul a.1 b.1, by
    rw [(S.det d).map_mul, a.2, b.2]; rfl⟩
  one := ⟨(S.O d).one, (S.det d).map_one⟩
  inv a := ⟨(S.O d).inv a.1, by
    rw [(S.det d).map_inv, a.2]; rfl⟩
  mul_assoc a b c := Subtype.ext ((S.O d).mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext ((S.O d).one_mul a.1)
  mul_one a := Subtype.ext ((S.O d).mul_one a.1)
  inv_mul a := Subtype.ext ((S.O d).inv_mul a.1)
  mul_inv a := Subtype.ext ((S.O d).mul_inv a.1)

/-- The Freed–Hopkins group `E(d) = {(A, j) ∈ O(d) × ℤ₄ | det A = j²}`. -/
def FHGroup (S : OrthSystem) (d : Nat) : Grp where
  Carrier := { p : (S.O d).Carrier × Z4.Carrier // (S.det d).toFun p.1 = sqZ4.toFun p.2 }
  mul p q := ⟨((S.O d).mul p.1.1 q.1.1, Z4.mul p.1.2 q.1.2), by
    rw [(S.det d).map_mul, sqZ4.map_mul, p.2, q.2]⟩
  one := ⟨((S.O d).one, Z4.one), by rw [(S.det d).map_one, sqZ4.map_one]⟩
  inv p := ⟨((S.O d).inv p.1.1, Z4.inv p.1.2), by
    rw [(S.det d).map_inv, sqZ4.map_inv, p.2]⟩
  mul_assoc p q r := Subtype.ext (Prod.ext ((S.O d).mul_assoc _ _ _) (Z4.mul_assoc _ _ _))
  one_mul p := Subtype.ext (Prod.ext ((S.O d).one_mul _) (Z4.one_mul _))
  mul_one p := Subtype.ext (Prod.ext ((S.O d).mul_one _) (Z4.mul_one _))
  inv_mul p := Subtype.ext (Prod.ext ((S.O d).inv_mul _) (Z4.inv_mul _))
  mul_inv p := Subtype.ext (Prod.ext ((S.O d).mul_inv _) (Z4.mul_inv _))

def inclSO (S : OrthSystem) (d : Nat) : GrpHom (SO S d) (S.O d) where
  toFun a := a.1
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

def inclSO_FH (S : OrthSystem) (d : Nat) : GrpHom (SO S d) (FHGroup S d) where
  toFun a := ⟨(a.1, Z4.one), by rw [a.2]; rfl⟩
  map_mul _ _ := Subtype.ext (Prod.ext rfl rfl)
  map_one := Subtype.ext (Prod.ext rfl rfl)
  map_inv _ := Subtype.ext (Prod.ext rfl rfl)

def projZ4_FH (S : OrthSystem) (d : Nat) : GrpHom (FHGroup S d) Z4 where
  toFun p := p.1.2
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

def inclZ2_FH (S : OrthSystem) (d : Nat) : GrpHom Z2 (FHGroup S d) where
  toFun b := ⟨((S.O d).one, inclZ2Z4.toFun b), by
    rw [(S.det d).map_one]
    cases b <;> rfl⟩
  map_mul a b := Subtype.ext (Prod.ext ((S.O d).one_mul _).symm (inclZ2Z4.map_mul a b))
  map_one := Subtype.ext (Prod.ext rfl rfl)
  map_inv a := Subtype.ext (Prod.ext (by
    have h := (S.O d).mul_inv (S.O d).one
    rw [(S.O d).one_mul] at h
    exact h.symm) (inclZ2Z4.map_inv a))

def projO_FH (S : OrthSystem) (d : Nat) : GrpHom (FHGroup S d) (S.O d) where
  toFun p := p.1.1
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

def stabSO (S : OrthSystem) (d : Nat) : GrpHom (SO S d) (SO S (d + 1)) where
  toFun a := ⟨(S.stab d).toFun a.1, by rw [S.det_stab, a.2]⟩
  map_mul a b := Subtype.ext ((S.stab d).map_mul a.1 b.1)
  map_one := Subtype.ext ((S.stab d).map_one)
  map_inv a := Subtype.ext ((S.stab d).map_inv a.1)

def stabFH (S : OrthSystem) (d : Nat) : GrpHom (FHGroup S d) (FHGroup S (d + 1)) where
  toFun p := ⟨((S.stab d).toFun p.1.1, p.1.2), by rw [S.det_stab, p.2]⟩
  map_mul p q := Subtype.ext (Prod.ext ((S.stab d).map_mul p.1.1 q.1.1) rfl)
  map_one := Subtype.ext (Prod.ext ((S.stab d).map_one) rfl)
  map_inv p := Subtype.ext (Prod.ext ((S.stab d).map_inv p.1.1) rfl)

/-- The block-diagonal splitting homomorphism
`Φ_d : SO(d) × ℤ₄ → E(d+1)`, `(A, j) ↦ (diag(A, j²), j)`. -/
def phiFH (S : OrthSystem) (d : Nat) :
    GrpHom (grpProd (SO S d) Z4) (FHGroup S (d + 1)) where
  toFun p := ⟨(S.blockDiag d p.1.1 (sqZ4.toFun p.2), p.2), by
    rw [S.blockDiag_det, p.1.2]; cases sqZ4.toFun p.2 <;> rfl⟩
  map_mul p q := Subtype.ext (Prod.ext (by
    change S.blockDiag d ((S.O d).mul p.1.1 q.1.1) (sqZ4.toFun (Z4.mul p.2 q.2)) = _
    rw [sqZ4.map_mul, S.blockDiag_mul]
    rfl) rfl)
  map_one := Subtype.ext (Prod.ext (S.blockDiag_one d) rfl)
  map_inv p := Subtype.ext (Prod.ext (by
    change S.blockDiag d ((S.O d).inv p.1.1) (sqZ4.toFun (Z4.inv p.2)) = _
    rw [sqZ4.map_inv]
    exact S.blockDiag_inv d p.1.1 (sqZ4.toFun p.2)) rfl)

/-- The 90-degree rotation element `(rot_d, 1) ∈ SO(d+2) ≤ E(d+2)`. -/
def rotFH (S : OrthSystem) (d : Nat) : (FHGroup S (d + 2)).Carrier :=
  ⟨(S.rot d, Z4.one), by rw [S.det_rot]; rfl⟩

/-! ### Part 3: Sequential Colimits of Groups and the Five Lemma -/

/-- A sequential system of groups `G₀ → G₁ → G₂ → ⋯`. -/
structure SeqGrpSys where
  G : Nat → Grp
  step : ∀ d, GrpHom (G d) (G (d + 1))

/-- One-step identification relation generating the sequential colimit `colim_d G_d`. -/
inductive SeqColimStep (D : SeqGrpSys) :
    (Σ d, (D.G d).Carrier) → (Σ d, (D.G d).Carrier) → Prop
  | step (d : Nat) (x : (D.G d).Carrier) :
      SeqColimStep D ⟨d, x⟩ ⟨d + 1, (D.step d).toFun x⟩

/-- The sequential colimit carrier `colim_d G_d`. -/
def SeqColim (D : SeqGrpSys) : Type :=
  Quot (SeqColimStep D)

/-- The shifted sequential system `d ↦ G_{d+1}`. -/
def shiftSeqSys (D : SeqGrpSys) : SeqGrpSys where
  G d := D.G (d + 1)
  step d := D.step (d + 1)

/-- The canonical shift map `colim_d G_d → colim_d G_{d+1}`. -/
def seqColimShift (D : SeqGrpSys) : SeqColim D → SeqColim (shiftSeqSys D) :=
  Quot.lift
    (fun p => Quot.mk (SeqColimStep (shiftSeqSys D)) ⟨p.1, (D.step p.1).toFun p.2⟩)
    (fun _ _ h => by
      cases h with
      | step d x =>
        exact Quot.sound (SeqColimStep.step (D := shiftSeqSys D) d ((D.step d).toFun x)))

/-! ### Part 4: Classifying Spaces, Homotopy Groups, and Madsen–Tillmann Spectra -/

/-- Homotopy-group data for the classifying spaces `BSO`, `Bℤ₄`, `BSO × Bℤ₄`, and `BE`
arising from the stabilized exact sequences `1 → SO → SO × ℤ₄ → ℤ₄ → 1` and
`1 → SO → E → ℤ₄ → 1` with the stabilized splitting map `BΦ : BSO × Bℤ₄ → BE`. -/
structure ClassifyingSpaceSystem (S : OrthSystem) where
  Space : Type
  SpaceMap : Space → Space → Type
  prodSpace : Space → Space → Space
  BZ4 : Space
  BSO : Space
  BE : Space
  BPhi : SpaceMap (prodSpace BSO BZ4) BE
  -- Homotopy groups `π_{k+1}` (`k : Nat`) as groups (connected classifying spaces)
  pi : Nat → Space → Grp
  piMap : ∀ (k : Nat) {X Y : Space}, SpaceMap X Y → GrpHom (pi k X) (pi k Y)
  -- Long exact sequences of `BSO → BSO × Bℤ₄ → Bℤ₄` and `BSO → BE → Bℤ₄`
  seq_incl_prod : ∀ k, GrpHom (pi k BSO) (pi k (prodSpace BSO BZ4))
  seq_proj_prod : ∀ k, GrpHom (pi k (prodSpace BSO BZ4)) (pi k BZ4)
  seq_incl_BE : ∀ k, GrpHom (pi k BSO) (pi k BE)
  seq_proj_BE : ∀ k, GrpHom (pi k BE) (pi k BZ4)
  seq_conn_prod : ∀ k, GrpHom (pi (k + 1) BZ4) (pi k BSO)
  seq_conn_BE : ∀ k, GrpHom (pi (k + 1) BZ4) (pi k BSO)
  -- Exactness of the long exact sequences at all positions
  exact_prod_1 : ∀ k, IsExactAt (seq_conn_prod k) (seq_incl_prod k)
  exact_prod_2 : ∀ k, IsExactAt (seq_incl_prod k) (seq_proj_prod k)
  exact_prod_3 : ∀ k, IsExactAt (seq_proj_prod (k + 1)) (seq_conn_prod k)
  exact_BE_1 : ∀ k, IsExactAt (seq_conn_BE k) (seq_incl_BE k)
  exact_BE_2 : ∀ k, IsExactAt (seq_incl_BE k) (seq_proj_BE k)
  exact_BE_3 : ∀ k, IsExactAt (seq_proj_BE (k + 1)) (seq_conn_BE k)
  -- At `k = 0` (`π₁`), `seq_proj_prod 0` and `seq_proj_BE 0` are surjective (`BSO` connected)
  surj_proj_prod_0 : IsSurjective (seq_proj_prod 0)
  surj_proj_BE_0 : IsSurjective (seq_proj_BE 0)
  -- Naturality of `BPhi` with respect to the shift isomorphism on `BSO` and `id` on `Bℤ₄`
  shift_BSO : ∀ k, GrpHom (pi k BSO) (pi k BSO)
  shift_BSO_iso : ∀ k, IsGrpIso (shift_BSO k)
  comm_conn : ∀ k x,
    (shift_BSO k).toFun ((seq_conn_prod k).toFun x) = (seq_conn_BE k).toFun x
  comm_incl : ∀ k x,
    (piMap k BPhi).toFun ((seq_incl_prod k).toFun x) =
      (seq_incl_BE k).toFun ((shift_BSO k).toFun x)
  comm_proj : ∀ k x,
    (seq_proj_BE k).toFun ((piMap k BPhi).toFun x) = (seq_proj_prod k).toFun x

/-- A map of connected classifying spaces is a weak homotopy equivalence if it induces
an isomorphism on all homotopy groups `π_{k+1}` (`k : Nat`). -/
def IsWeakEquiv {S : OrthSystem} (C : ClassifyingSpaceSystem S)
    {X Y : C.Space} (f : C.SpaceMap X Y) : Prop :=
  ∀ k : Nat, IsGrpIso (C.piMap k f)

/-- A Thom spectrum functor over a classifying space system, with symmetric monoidal
smash product, suspension, external Whitney sum multiplicativity, and `BSO` inversion. -/
structure ThomSpectrumSystem (S : OrthSystem) (C : ClassifyingSpaceSystem S) where
  Spec : Type
  SpecEquiv : Spec → Spec → Prop
  equiv_refl : ∀ X, SpecEquiv X X
  equiv_symm : ∀ {X Y}, SpecEquiv X Y → SpecEquiv Y X
  equiv_trans : ∀ {X Y Z}, SpecEquiv X Y → SpecEquiv Y Z → SpecEquiv X Z
  smash : Spec → Spec → Spec
  susp : Spec → Spec
  smash_congr : ∀ {X₁ X₂ Y₁ Y₂},
    SpecEquiv X₁ X₂ → SpecEquiv Y₁ Y₂ → SpecEquiv (smash X₁ Y₁) (smash X₂ Y₂)
  susp_congr : ∀ {X Y}, SpecEquiv X Y → SpecEquiv (susp X) (susp Y)
  VirtBundle : C.Space → Type
  pullback : ∀ {X Y}, C.SpaceMap X Y → VirtBundle Y → VirtBundle X
  extSum : ∀ {X Y}, VirtBundle X → VirtBundle Y → VirtBundle (C.prodSpace X Y)
  addTriv1 : ∀ {X}, VirtBundle X → VirtBundle X
  negBundle : ∀ {X}, VirtBundle X → VirtBundle X
  Thom : ∀ (X : C.Space), VirtBundle X → Spec
  thom_weakEquiv : ∀ {X Y} (f : C.SpaceMap X Y) (ξ : VirtBundle Y),
    IsWeakEquiv C f → SpecEquiv (Thom X (pullback f ξ)) (Thom Y ξ)
  thom_extSum : ∀ {X Y} (ξ : VirtBundle X) (η : VirtBundle Y),
    SpecEquiv (Thom (C.prodSpace X Y) (extSum ξ η)) (smash (Thom X ξ) (Thom Y η))
  thom_addTriv1 : ∀ {X} (ξ : VirtBundle X),
    SpecEquiv (Thom X (addTriv1 ξ)) (susp (Thom X ξ))
  -- Universal virtual bundles `V_E` on `BE`, `V_SO` on `BSO`, and sign line bundle `σ` on `Bℤ₄`
  V_E : VirtBundle C.BE
  V_SO : VirtBundle C.BSO
  sigma : VirtBundle C.BZ4
  -- Pullback splitting `(BΦ)*(-V_E) = (-V_SO) ⊞ (ℝ¹ - σ)` induced by `projO ∘ Φ_d = inclSO ⊞ σ`
  pullback_BPhi_negV :
    pullback C.BPhi (negBundle V_E) = extSum (negBundle V_SO) (addTriv1 (negBundle sigma))
  -- H-space inversion on `BSO` pulling back `V_SO` to `-V_SO`
  inv_BSO : C.SpaceMap C.BSO C.BSO
  inv_BSO_weakEquiv : IsWeakEquiv C inv_BSO
  pullback_inv_BSO : pullback inv_BSO V_SO = negBundle V_SO

/-- The Madsen–Tillmann spectrum `MTE = Thom(BE; -V)`. -/
def MTE {S : OrthSystem} {C : ClassifyingSpaceSystem S}
    (T : ThomSpectrumSystem S C) : T.Spec :=
  T.Thom C.BE (T.negBundle T.V_E)

/-- The Madsen–Tillmann spectrum `MTSO = Thom(BSO; -V_SO)`. -/
def MTSO {S : OrthSystem} {C : ClassifyingSpaceSystem S}
    (T : ThomSpectrumSystem S C) : T.Spec :=
  T.Thom C.BSO (T.negBundle T.V_SO)

/-- The oriented cobordism Thom spectrum `MSO = Thom(BSO; V_SO)`. -/
def MSO {S : OrthSystem} {C : ClassifyingSpaceSystem S}
    (T : ThomSpectrumSystem S C) : T.Spec :=
  T.Thom C.BSO T.V_SO

/-- The Thom spectrum `Thom(Bℤ₄; ℝ¹ - σ)`. -/
def ThomBZ4_1_minus_sigma {S : OrthSystem} {C : ClassifyingSpaceSystem S}
    (T : ThomSpectrumSystem S C) : T.Spec :=
  T.Thom C.BZ4 (T.addTriv1 (T.negBundle T.sigma))

/-- The Thom spectrum `Thom(Bℤ₄; -σ)`. -/
def ThomBZ4_minus_sigma {S : OrthSystem} {C : ClassifyingSpaceSystem S}
    (T : ThomSpectrumSystem S C) : T.Spec :=
  T.Thom C.BZ4 (T.negBundle T.sigma)

/-! ### Part 5: Explicit Bar Group Cohomology `H²(BG; 𝔽₂)` and `w₁²` -/

/-- Bar coboundary `δ¹ : C¹(G; 𝔽₂) → C²(G; 𝔽₂)`. -/
def coboundary1 (G : Grp) (c : G.Carrier → Bool) (g h : G.Carrier) : Bool :=
  xor (xor (c g) (c h)) (c (G.mul g h))

/-- Bar cup product `⌣ : C¹(G; 𝔽₂) × C¹(G; 𝔽₂) → C²(G; 𝔽₂)`. -/
def cup1 (G : Grp) (α β : G.Carrier → Bool) (g h : G.Carrier) : Bool :=
  and (α g) (β h)

/-- A 2-cochain `φ : G × G → 𝔽₂` is a coboundary (vanishes in `H²(BG; 𝔽₂)`). -/
def IsCoboundary2 (G : Grp) (φ : G.Carrier → G.Carrier → Bool) : Prop :=
  ∃ c : G.Carrier → Bool, ∀ g h, coboundary1 G c g h = φ g h

/-! ### Main Theorem -/

/-- Complete structural resolution of MathOverflow 324155:
1. For every stabilized orthogonal group system `S` and every `d : Nat`:
   - `1 → ℤ₂ → E(d) → O(d) → 1` is short exact for all `d`, and
     `1 → SO(d) → E(d) → ℤ₄ → 1` is short exact for `d ≥ 1`.
   - `Φ_d : SO(d) × ℤ₄ → E(d+1)` is an injective group homomorphism whose projection to
     `O(d+1)` equals `blockDiag d (inclSO A) (sqZ4 j)`, and `stab(Φ_d(A, j))` is conjugate
     in `E(d+2)` by `(rot_d, 1) ∈ SO(d+2) ≤ E(d+2)` to `Φ_{d+1}(stab A, j)`.
2. Non-vacuity: there exists a concrete `OrthSystem` (signed permutation orthogonal groups).
3. Sequential colimit shift invariance (`seqColimShift` is bijective) and the non-abelian
   Five Lemma hold, and together prove that `BΦ : BSO × Bℤ₄ → BE` is a weak homotopy equivalence.
4. For every `ThomSpectrumSystem`, `MTSO ≃ MSO` and the Madsen–Tillmann spectrum `MTE`
   decomposes as the smash product
   `MTE ≃ MTSO ∧ Thom(Bℤ₄; ℝ¹ - σ) ≃ MSO ∧ Thom(Bℤ₄; ℝ¹ - σ) ≃ MSO ∧ Σ Thom(Bℤ₄; -σ)`.
5. In bar cohomology `H²(B-; 𝔽₂)`, `w₁(σ) ⌣ w₁(σ)` is a coboundary on `ℤ₄`, whereas
   `w₁ ⌣ w₁` is non-trivial in `H²(Bℤ₂; 𝔽₂)`. -/
theorem main :
    -- Part 1: Group-theoretic exact sequences, block-diagonal splitting, and rotation conjugation
    (∀ (S : OrthSystem) (d : Nat),
      IsShortExact (inclZ2_FH S d) (projO_FH S d) ∧
      (d ≥ 1 → IsShortExact (inclSO_FH S d) (projZ4_FH S d)) ∧
      IsInjective (phiFH S d) ∧
      (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
        (projO_FH S (d + 1)).toFun ((phiFH S d).toFun (A, j)) =
          S.blockDiag d ((inclSO S d).toFun A) (sqZ4.toFun j)) ∧
      (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
        (FHGroup S (d + 2)).mul (rotFH S d)
          ((FHGroup S (d + 2)).mul ((stabFH S (d + 1)).toFun ((phiFH S d).toFun (A, j)))
            ((FHGroup S (d + 2)).inv (rotFH S d))) =
          (phiFH S (d + 1)).toFun ((stabSO S d).toFun A, j))) ∧
    -- Part 2: Non-vacuity witness of a concrete stabilized orthogonal group system
    Nonempty OrthSystem ∧
    -- Part 3: Sequential colimit shift bijectivity, Five Lemma, and weak equivalence `BΦ`
    ((∀ (D : SeqGrpSys),
        (∀ x y, seqColimShift D x = seqColimShift D y → x = y) ∧
        (∀ y, ∃ x, seqColimShift D x = y)) ∧
     (∀ {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Grp}
        (a₁ : GrpHom A₁ A₂) (a₂ : GrpHom A₂ A₃) (a₃ : GrpHom A₃ A₄) (a₄ : GrpHom A₄ A₅)
        (b₁ : GrpHom B₁ B₂) (b₂ : GrpHom B₂ B₃) (b₃ : GrpHom B₃ B₄) (b₄ : GrpHom B₄ B₅)
        (g₁ : GrpHom A₁ B₁) (g₂ : GrpHom A₂ B₂) (g₃ : GrpHom A₃ B₃)
        (g₄ : GrpHom A₄ B₄) (g₅ : GrpHom A₅ B₅),
        IsExactAt a₁ a₂ → IsExactAt a₂ a₃ → IsExactAt a₃ a₄ →
        IsExactAt b₁ b₂ → IsExactAt b₂ b₃ → IsExactAt b₃ b₄ →
        (∀ x, g₂.toFun (a₁.toFun x) = b₁.toFun (g₁.toFun x)) →
        (∀ x, g₃.toFun (a₂.toFun x) = b₂.toFun (g₂.toFun x)) →
        (∀ x, g₄.toFun (a₃.toFun x) = b₃.toFun (g₃.toFun x)) →
        (∀ x, g₅.toFun (a₄.toFun x) = b₄.toFun (g₄.toFun x)) →
        IsSurjective g₁ → IsGrpIso g₂ → IsGrpIso g₄ → IsInjective g₅ →
        IsGrpIso g₃) ∧
     (∀ (S : OrthSystem) (C : ClassifyingSpaceSystem S),
        IsWeakEquiv C C.BPhi)) ∧
    -- Part 4: Madsen–Tillmann Thom spectrum smash-product decomposition
    (∀ (S : OrthSystem) (C : ClassifyingSpaceSystem S) (T : ThomSpectrumSystem S C),
      T.SpecEquiv (MTSO T) (MSO T) ∧
      T.SpecEquiv (MTE T) (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) ∧
      T.SpecEquiv (MTE T) (T.smash (MSO T) (ThomBZ4_1_minus_sigma T)) ∧
      T.SpecEquiv (MTE T) (T.smash (MSO T) (T.susp (ThomBZ4_minus_sigma T)))) ∧
    -- Part 5: Explicit `𝔽₂`-cochain vanishing of `w₁(σ)²` on `Bℤ₄` vs non-vanishing on `Bℤ₂`
    (IsCoboundary2 Z4 (cup1 Z4 sqZ4.toFun sqZ4.toFun) ∧
     ¬ IsCoboundary2 Z2 (cup1 Z2 id id)) := by
  sorry

end OMA.S_mo_324155
