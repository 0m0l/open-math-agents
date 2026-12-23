import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Map from the stack of coherent sheaves on a curve to the Grothendieck group (mo-378109)

For a smooth projective curve X, the stack Coh(X) of flat families of coherent sheaves
on X maps to the Grothendieck group Pic(X) x Z via the Knudsen-Mumford determinant
and rank functor: every S-flat coherent sheaf on X_S admits a 2-term locally free
resolution 0 -> E_1 -> E_0 -> F -> 0, and sending F to (det(E_0) tensor det(E_1)^{-1},
rk(E_0) - rk(E_1)) is well-defined by Schanuel's lemma, additive on short exact
sequences (hence factors through K_0), functorial under arbitrary base change
(hence defines an algebraic morphism of stacks Coh(X) -> Pic(X) x Z), and surjective
onto Pic(X) x Z.
-/

namespace OMA.S_mo_378109

/-- Affine open cover ring system modeling O(U_i), O(U_ij), O(U_ijk) and restrictions
on a family X_S -> S. -/
structure CechRingSystem (I : Type)
    (R : I → Type) [∀ i, CommRing (R i)]
    (R₂ : I → I → Type) [∀ i j, CommRing (R₂ i j)]
    (R₃ : I → I → I → Type) [∀ i j k, CommRing (R₃ i j k)] where
  resL : ∀ i j, R i →+* R₂ i j
  resR : ∀ i j, R j →+* R₂ i j
  res₁₂ : ∀ i j k, R₂ i j →+* R₃ i j k
  res₂₃ : ∀ i j k, R₂ j k →+* R₃ i j k
  res₁₃ : ∀ i j k, R₂ i k →+* R₃ i j k
  comp_12_L : ∀ i j k, (res₁₂ i j k).comp (resL i j) = (res₁₃ i j k).comp (resL i k)
  comp_12_R : ∀ i j k, (res₁₂ i j k).comp (resR i j) = (res₂₃ i j k).comp (resL j k)
  comp_23_R : ∀ i j k, (res₂₃ i j k).comp (resR j k) = (res₁₃ i j k).comp (resR i k)
  nonempty_nontrivial : ∃ i, Nontrivial (R i)

/-- Morphism of Cech ring systems modeling pullback along a base change g : T -> S. -/
structure CechRingHom {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) (D : CechRingSystem I S S₂ S₃) where
  f : ∀ i, R i →+* S i
  f₂ : ∀ i j, R₂ i j →+* S₂ i j
  f₃ : ∀ i j k, R₃ i j k →+* S₃ i j k
  commL : ∀ i j, (D.resL i j).comp (f i) = (f₂ i j).comp (C.resL i j)
  commR : ∀ i j, (D.resR i j).comp (f j) = (f₂ i j).comp (C.resR i j)
  comm₁₂ : ∀ i j k, (D.res₁₂ i j k).comp (f₂ i j) = (f₃ i j k).comp (C.res₁₂ i j k)
  comm₂₃ : ∀ i j k, (D.res₂₃ i j k).comp (f₂ j k) = (f₃ i j k).comp (C.res₂₃ i j k)
  comm₁₃ : ∀ i j k, (D.res₁₃ i j k).comp (f₂ i k) = (f₃ i j k).comp (C.res₁₃ i j k)

/-- Identity morphism of a Cech ring system. -/
def CechRingHom.id {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : CechRingHom C C where
  f i := RingHom.id (R i)
  f₂ i j := RingHom.id (R₂ i j)
  f₃ i j k := RingHom.id (R₃ i j k)
  commL _ _ := rfl
  commR _ _ := rfl
  comm₁₂ _ _ _ := rfl
  comm₂₃ _ _ _ := rfl
  comm₁₃ _ _ _ := rfl

/-- Composition of morphisms of Cech ring systems. -/
def CechRingHom.comp {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {T : I → Type} [∀ i, CommRing (T i)]
    {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
    {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    {E : CechRingSystem I T T₂ T₃}
    (ψ : CechRingHom D E) (φ : CechRingHom C D) : CechRingHom C E where
  f i := (ψ.f i).comp (φ.f i)
  f₂ i j := (ψ.f₂ i j).comp (φ.f₂ i j)
  f₃ i j k := (ψ.f₃ i j k).comp (φ.f₃ i j k)
  commL i j := by
    ext x
    change E.resL i j (ψ.f i (φ.f i x)) = ψ.f₂ i j (φ.f₂ i j (C.resL i j x))
    have h1 := RingHom.congr_fun (ψ.commL i j) (φ.f i x)
    have h2 := RingHom.congr_fun (φ.commL i j) x
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  commR i j := by
    ext x
    change E.resR i j (ψ.f j (φ.f j x)) = ψ.f₂ i j (φ.f₂ i j (C.resR i j x))
    have h1 := RingHom.congr_fun (ψ.commR i j) (φ.f j x)
    have h2 := RingHom.congr_fun (φ.commR i j) x
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  comm₁₂ i j k := by
    ext x
    change E.res₁₂ i j k (ψ.f₂ i j (φ.f₂ i j x)) = ψ.f₃ i j k (φ.f₃ i j k (C.res₁₂ i j k x))
    have h1 := RingHom.congr_fun (ψ.comm₁₂ i j k) (φ.f₂ i j x)
    have h2 := RingHom.congr_fun (φ.comm₁₂ i j k) x
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  comm₂₃ i j k := by
    ext x
    change E.res₂₃ i j k (ψ.f₂ j k (φ.f₂ j k x)) = ψ.f₃ i j k (φ.f₃ i j k (C.res₂₃ i j k x))
    have h1 := RingHom.congr_fun (ψ.comm₂₃ i j k) (φ.f₂ j k x)
    have h2 := RingHom.congr_fun (φ.comm₂₃ i j k) x
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  comm₁₃ i j k := by
    ext x
    change E.res₁₃ i j k (ψ.f₂ i k (φ.f₂ i k x)) = ψ.f₃ i j k (φ.f₃ i j k (C.res₁₃ i j k x))
    have h1 := RingHom.congr_fun (ψ.comm₁₃ i j k) (φ.f₂ i k x)
    have h2 := RingHom.congr_fun (φ.comm₁₃ i j k) x
    simp only [RingHom.comp_apply] at h1 h2
    rw [h1, h2]

/-- A line bundle Cech 1-cocycle with values in O*. -/
structure LineBundleCocycle {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) where
  val : ∀ i j, (R₂ i j)ˣ
  cocycle : ∀ i j k,
    Units.map (C.res₁₂ i j k).toMonoidHom (val i j) *
      Units.map (C.res₂₃ i j k).toMonoidHom (val j k) =
    Units.map (C.res₁₃ i j k).toMonoidHom (val i k)

/-- Tensor product of line bundle cocycles. -/
def LineBundleCocycle.mul {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (L₁ L₂ : LineBundleCocycle C) : LineBundleCocycle C where
  val i j := L₁.val i j * L₂.val i j
  cocycle i j k := by
    rw [map_mul, map_mul, map_mul]
    rw [mul_mul_mul_comm, L₁.cocycle i j k, L₂.cocycle i j k]

/-- Dual (inverse) of a line bundle cocycle. -/
def LineBundleCocycle.inv {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (L : LineBundleCocycle C) : LineBundleCocycle C where
  val i j := (L.val i j)⁻¹
  cocycle i j k := by
    rw [map_inv, map_inv, map_inv, ← mul_inv, L.cocycle i j k]

/-- Pullback of a line bundle cocycle along a morphism of Cech ring systems. -/
def LineBundleCocycle.pullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (L : LineBundleCocycle C) : LineBundleCocycle D where
  val i j := Units.map (φ.f₂ i j).toMonoidHom (L.val i j)
  cocycle i j k := by
    apply Units.ext
    change D.res₁₂ i j k (φ.f₂ i j (L.val i j : R₂ i j)) *
        D.res₂₃ i j k (φ.f₂ j k (L.val j k : R₂ j k)) =
      D.res₁₃ i j k (φ.f₂ i k (L.val i k : R₂ i k))
    have h12 := RingHom.congr_fun (φ.comm₁₂ i j k) (L.val i j : R₂ i j)
    have h23 := RingHom.congr_fun (φ.comm₂₃ i j k) (L.val j k : R₂ j k)
    have h13 := RingHom.congr_fun (φ.comm₁₃ i j k) (L.val i k : R₂ i k)
    simp only [RingHom.comp_apply] at h12 h23 h13
    rw [h12, h23, h13, ← map_mul]
    have hc : C.res₁₂ i j k (L.val i j : R₂ i j) * C.res₂₃ i j k (L.val j k : R₂ j k) =
        C.res₁₃ i j k (L.val i k : R₂ i k) := congrArg Units.val (L.cocycle i j k)
    rw [hc]

/-- Cech 1-coboundary equivalence of line bundle cocycles. -/
def LineBundleEquiv {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (L₁ L₂ : LineBundleCocycle C) : Prop :=
  ∃ u : ∀ i, (R i)ˣ, ∀ i j,
    Units.map (C.resL i j).toMonoidHom (u i) * L₁.val i j =
      L₂.val i j * Units.map (C.resR i j).toMonoidHom (u j)

/-- Setoid of line bundle cocycles modulo Cech 1-coboundaries. -/
def lineBundleSetoid {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : Setoid (LineBundleCocycle C) where
  r := LineBundleEquiv
  iseqv := {
    refl := fun L => ⟨fun _ => 1, fun _ _ => by simp⟩
    symm := fun {L₁ L₂} ⟨u, hu⟩ => ⟨fun i => (u i)⁻¹, fun i j => by
      have h := hu i j
      calc Units.map (C.resL i j).toMonoidHom (u i)⁻¹ * L₂.val i j
          = Units.map (C.resL i j).toMonoidHom (u i)⁻¹ *
              (L₂.val i j * Units.map (C.resR i j).toMonoidHom (u j)) *
              Units.map (C.resR i j).toMonoidHom (u j)⁻¹ := by
                simp [mul_assoc]
        _ = Units.map (C.resL i j).toMonoidHom (u i)⁻¹ *
              (Units.map (C.resL i j).toMonoidHom (u i) * L₁.val i j) *
              Units.map (C.resR i j).toMonoidHom (u j)⁻¹ := by rw [← h]
        _ = L₁.val i j * Units.map (C.resR i j).toMonoidHom (u j)⁻¹ := by
              simp [← mul_assoc]⟩
    trans := fun {L₁ L₂ L₃} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨fun i => v i * u i, fun i j => by
      rw [map_mul, map_mul, mul_assoc, hu i j, ← mul_assoc, hv i j, mul_assoc]⟩
  }

/-- The Picard group Pic(C) = H^1(U, O*) as line bundle cocycles modulo coboundaries. -/
def PicGroup {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) : Type :=
  Quotient (lineBundleSetoid C)

/-- Quotient projection from line bundle cocycles to the Picard group. -/
def picClass {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (L : LineBundleCocycle C) : PicGroup C :=
  Quotient.mk (lineBundleSetoid C) L

/-- Tensor product on the Picard group. -/
def picMul {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃} : PicGroup C → PicGroup C → PicGroup C :=
  Quotient.lift₂ (fun L₁ L₂ => picClass (LineBundleCocycle.mul L₁ L₂)) (by
    intro a₁ b₁ a₂ b₂ ⟨u, hu⟩ ⟨v, hv⟩
    apply Quotient.sound
    refine ⟨fun i => u i * v i, fun i j => ?_⟩
    change Units.map (C.resL i j).toMonoidHom (u i * v i) * (a₁.val i j * b₁.val i j) =
      (a₂.val i j * b₂.val i j) * Units.map (C.resR i j).toMonoidHom (u j * v j)
    rw [map_mul, map_mul, mul_mul_mul_comm, hu i j, hv i j, mul_mul_mul_comm])

/-- Inverse (dual) on the Picard group. -/
def picInv {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃} : PicGroup C → PicGroup C :=
  Quotient.lift (fun L => picClass (LineBundleCocycle.inv L)) (by
    intro a b ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨fun i => (u i)⁻¹, fun i j => ?_⟩
    change Units.map (C.resL i j).toMonoidHom (u i)⁻¹ * (a.val i j)⁻¹ =
      (b.val i j)⁻¹ * Units.map (C.resR i j).toMonoidHom (u j)⁻¹
    rw [map_inv, map_inv]
    have h := congrArg Inv.inv (hu i j)
    simp only [mul_inv] at h
    exact h)

/-- Pullback on the Picard group along a base-change morphism of Cech ring systems. -/
def picPullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) : PicGroup C → PicGroup D :=
  Quotient.lift (fun L => picClass (LineBundleCocycle.pullback φ L)) (by
    intro a b ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨fun i => Units.map (φ.f i).toMonoidHom (u i), fun i j => ?_⟩
    apply Units.ext
    change D.resL i j (φ.f i (u i : R i)) * φ.f₂ i j (a.val i j : R₂ i j) =
      φ.f₂ i j (b.val i j : R₂ i j) * D.resR i j (φ.f j (u j : R j))
    have hL := RingHom.congr_fun (φ.commL i j) (u i : R i)
    have hR := RingHom.congr_fun (φ.commR i j) (u j : R j)
    simp only [RingHom.comp_apply] at hL hR
    rw [hL, hR, ← map_mul, ← map_mul]
    have h : C.resL i j (u i : R i) * (a.val i j : R₂ i j) =
        (b.val i j : R₂ i j) * C.resR i j (u j : R j) := congrArg Units.val (hu i j)
    rw [h])

/-- A finite-rank locally free sheaf (vector bundle) given by invertible transition matrices. -/
structure VectorBundle {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) where
  rank : ℕ
  g : ∀ i j, Matrix (Fin rank) (Fin rank) (R₂ i j)
  gInv : ∀ i j, Matrix (Fin rank) (Fin rank) (R₂ i j)
  g_mul_gInv : ∀ i j, g i j * gInv i j = 1
  gInv_mul_g : ∀ i j, gInv i j * g i j = 1
  cocycle : ∀ i j k,
    (C.res₁₂ i j k).mapMatrix (g i j) * (C.res₂₃ i j k).mapMatrix (g j k) =
      (C.res₁₃ i j k).mapMatrix (g i k)

/-- Morphism of vector bundles given by compatible local matrices. -/
structure VBHom {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E F : VectorBundle C) where
  mat : ∀ i, Matrix (Fin F.rank) (Fin E.rank) (R i)
  compat : ∀ i j,
    (mat i).map (C.resL i j) * E.g i j = F.g i j * (mat j).map (C.resR i j)

/-- Isomorphism of vector bundles. -/
structure VBIso {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E F : VectorBundle C) where
  toHom : VBHom E F
  invHom : VBHom F E
  left_inv : ∀ i, invHom.mat i * toHom.mat i = 1
  right_inv : ∀ i, toHom.mat i * invHom.mat i = 1

/-- Direct sum of two vector bundles via block-diagonal transition matrices. -/
def vbDirectSum {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E F : VectorBundle C) : VectorBundle C where
  rank := E.rank + F.rank
  g i j := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j))
  gInv i j := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E.gInv i j) 0 0 (F.gInv i j))
  g_mul_gInv i j := by
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (E.gInv i j) 0 0 (F.gInv i j)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j) *
            Matrix.fromBlocks (E.gInv i j) 0 0 (F.gInv i j)) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E.g_mul_gInv, F.g_mul_gInv,
      Matrix.fromBlocks_one]
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  gInv_mul_g i j := by
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (E.gInv i j) 0 0 (F.gInv i j)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E.gInv i j) 0 0 (F.gInv i j) *
            Matrix.fromBlocks (E.g i j) 0 0 (F.g i j)) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E.gInv_mul_g, F.gInv_mul_g,
      Matrix.fromBlocks_one]
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  cocycle i j k := by
    have hmap : ∀ {A_ring B_ring : Type} [CommRing A_ring] [CommRing B_ring] (φ : A_ring →+* B_ring)
        (A : Matrix (Fin E.rank) (Fin E.rank) A_ring) (B : Matrix (Fin F.rank) (Fin F.rank) A_ring),
        φ.mapMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (φ.mapMatrix A) 0 0 (φ.mapMatrix B)) := by
      intro A_ring B_ring _ _ φ A B
      ext a b
      cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
        simp [Matrix.reindex_apply, ha, hb]
    rw [hmap, hmap, hmap]
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₁₂ i j k).mapMatrix (E.g i j)) 0 0
            ((C.res₁₂ i j k).mapMatrix (F.g i j))) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₂₃ i j k).mapMatrix (E.g j k)) 0 0
            ((C.res₂₃ i j k).mapMatrix (F.g j k))) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₁₂ i j k).mapMatrix (E.g i j)) 0 0
            ((C.res₁₂ i j k).mapMatrix (F.g i j)) *
           Matrix.fromBlocks ((C.res₂₃ i j k).mapMatrix (E.g j k)) 0 0
            ((C.res₂₃ i j k).mapMatrix (F.g j k))) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E.cocycle, F.cocycle]

/-- An extension 0 -> E' -> E -> E'' -> 0 of vector bundles represented by an
upper-triangular block transition cocycle. -/
def vbExtension {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E' E'' : VectorBundle C)
    (ext : ∀ i j, Matrix (Fin E'.rank) (Fin E''.rank) (R₂ i j))
    (ext_cocycle : ∀ i j k,
      (C.res₁₂ i j k).mapMatrix (E'.g i j) * (ext j k).map (C.res₂₃ i j k) +
        (ext i j).map (C.res₁₂ i j k) * (C.res₂₃ i j k).mapMatrix (E''.g j k) =
      (ext i k).map (C.res₁₃ i j k)) : VectorBundle C where
  rank := E'.rank + E''.rank
  g i j := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j))
  gInv i j := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E'.gInv i j) (-(E'.gInv i j * ext i j * E''.gInv i j)) 0 (E''.gInv i j))
  g_mul_gInv i j := by
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.gInv i j) (-(E'.gInv i j * ext i j * E''.gInv i j)) 0
            (E''.gInv i j)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j) *
           Matrix.fromBlocks (E'.gInv i j) (-(E'.gInv i j * ext i j * E''.gInv i j)) 0
            (E''.gInv i j)) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    have htr : E'.g i j * -(E'.gInv i j * ext i j * E''.gInv i j) + ext i j * E''.gInv i j = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E'.g_mul_gInv, Matrix.one_mul,
        neg_add_cancel]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E'.g_mul_gInv, E''.g_mul_gInv,
      htr, Matrix.fromBlocks_one]
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  gInv_mul_g i j := by
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.gInv i j) (-(E'.gInv i j * ext i j * E''.gInv i j)) 0
            (E''.gInv i j)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (E'.gInv i j) (-(E'.gInv i j * ext i j * E''.gInv i j)) 0
            (E''.gInv i j) *
           Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j)) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    have htr :
        E'.gInv i j * ext i j + -(E'.gInv i j * ext i j * E''.gInv i j) * E''.g i j = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc (E'.gInv i j * ext i j), E''.gInv_mul_g, Matrix.mul_one,
        add_neg_cancel]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E'.gInv_mul_g, E''.gInv_mul_g,
      htr, Matrix.fromBlocks_one]
    ext a b
    simp [Matrix.reindex_apply, Matrix.one_apply]
  cocycle i j k := by
    have hmap : ∀ {A_ring B_ring : Type} [CommRing A_ring] [CommRing B_ring] (φ : A_ring →+* B_ring)
        (A : Matrix (Fin E'.rank) (Fin E'.rank) A_ring)
        (B : Matrix (Fin E'.rank) (Fin E''.rank) A_ring)
        (D : Matrix (Fin E''.rank) (Fin E''.rank) A_ring),
        φ.mapMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B 0 D)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (φ.mapMatrix A) (B.map φ) 0 (φ.mapMatrix D)) := by
      intro A_ring B_ring _ _ φ A B D
      ext a b
      cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
        simp [Matrix.reindex_apply, ha, hb]
    rw [hmap, hmap, hmap]
    have hmul :
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₁₂ i j k).mapMatrix (E'.g i j))
            ((ext i j).map (C.res₁₂ i j k)) 0
            ((C.res₁₂ i j k).mapMatrix (E''.g i j))) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₂₃ i j k).mapMatrix (E'.g j k))
            ((ext j k).map (C.res₂₃ i j k)) 0
            ((C.res₂₃ i j k).mapMatrix (E''.g j k))) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((C.res₁₂ i j k).mapMatrix (E'.g i j))
            ((ext i j).map (C.res₁₂ i j k)) 0
            ((C.res₁₂ i j k).mapMatrix (E''.g i j)) *
           Matrix.fromBlocks ((C.res₂₃ i j k).mapMatrix (E'.g j k))
            ((ext j k).map (C.res₂₃ i j k)) 0
            ((C.res₂₃ i j k).mapMatrix (E''.g j k))) := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hmul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, E'.cocycle, E''.cocycle,
      ext_cocycle]

/-- Pullback of a vector bundle along a base-change morphism of Cech ring systems. -/
def vbPullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (E : VectorBundle C) : VectorBundle D where
  rank := E.rank
  g i j := (φ.f₂ i j).mapMatrix (E.g i j)
  gInv i j := (φ.f₂ i j).mapMatrix (E.gInv i j)
  g_mul_gInv i j := by
    rw [← map_mul, E.g_mul_gInv, map_one]
  gInv_mul_g i j := by
    rw [← map_mul, E.gInv_mul_g, map_one]
  cocycle i j k := by
    have h12 : (D.res₁₂ i j k).mapMatrix ((φ.f₂ i j).mapMatrix (E.g i j)) =
        (φ.f₃ i j k).mapMatrix ((C.res₁₂ i j k).mapMatrix (E.g i j)) := by
      ext a b
      have h := RingHom.congr_fun (φ.comm₁₂ i j k) (E.g i j a b)
      simpa [RingHom.comp_apply] using h
    have h23 : (D.res₂₃ i j k).mapMatrix ((φ.f₂ j k).mapMatrix (E.g j k)) =
        (φ.f₃ i j k).mapMatrix ((C.res₂₃ i j k).mapMatrix (E.g j k)) := by
      ext a b
      have h := RingHom.congr_fun (φ.comm₂₃ i j k) (E.g j k a b)
      simpa [RingHom.comp_apply] using h
    have h13 : (D.res₁₃ i j k).mapMatrix ((φ.f₂ i k).mapMatrix (E.g i k)) =
        (φ.f₃ i j k).mapMatrix ((C.res₁₃ i j k).mapMatrix (E.g i k)) := by
      ext a b
      have h := RingHom.congr_fun (φ.comm₁₃ i j k) (E.g i k a b)
      simpa [RingHom.comp_apply] using h
    rw [h12, h23, h13, ← map_mul, E.cocycle]

/-- Determinant line bundle cocycle of a vector bundle via Matrix.det. -/
def vbDetCocycle {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E : VectorBundle C) : LineBundleCocycle C where
  val i j := {
    val := (E.g i j).det
    inv := (E.gInv i j).det
    val_inv := by rw [← Matrix.det_mul, E.g_mul_gInv, Matrix.det_one]
    inv_val := by rw [← Matrix.det_mul, E.gInv_mul_g, Matrix.det_one]
  }
  cocycle i j k := by
    apply Units.ext
    change C.res₁₂ i j k (E.g i j).det * C.res₂₃ i j k (E.g j k).det =
      C.res₁₃ i j k (E.g i k).det
    rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, E.cocycle]

/-- Determinant line bundle class of a vector bundle in Pic(C). -/
def vbDetClass {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (E : VectorBundle C) : PicGroup C :=
  picClass (vbDetCocycle E)

/-- A 2-term locally free resolution 0 -> E_1 -> E_0 -> F -> 0 representing a flat
family of coherent sheaves on a smooth projective curve X_S. -/
structure TwoTermResolution {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    (C : CechRingSystem I R R₂ R₃) where
  E₁ : VectorBundle C
  E₀ : VectorBundle C
  d : VBHom E₁ E₀

/-- Schanuel equivalence relation between two 2-term locally free resolutions of
isomorphic coherent sheaves: E_0 + E'_1 is isomorphic to E'_0 + E_1. -/
def SchanuelRelated {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (R₁ R₂ : TwoTermResolution C) : Prop :=
  Nonempty (VBIso (vbDirectSum R₁.E₀ R₂.E₁) (vbDirectSum R₂.E₀ R₁.E₁))

/-- Horseshoe short exact sequence of 2-term locally free resolutions representing
a short exact sequence 0 -> F' -> F -> F'' -> 0 of coherent sheaves. -/
structure ResShortExact {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (R' R₀ R'' : TwoTermResolution C) where
  ext₁ : ∀ i j, Matrix (Fin R'.E₁.rank) (Fin R''.E₁.rank) (R₂ i j)
  ext₁_cocycle : ∀ i j k,
    (C.res₁₂ i j k).mapMatrix (R'.E₁.g i j) * (ext₁ j k).map (C.res₂₃ i j k) +
      (ext₁ i j).map (C.res₁₂ i j k) * (C.res₂₃ i j k).mapMatrix (R''.E₁.g j k) =
    (ext₁ i k).map (C.res₁₃ i j k)
  iso₁ : VBIso R₀.E₁ (vbExtension R'.E₁ R''.E₁ ext₁ ext₁_cocycle)
  ext₀ : ∀ i j, Matrix (Fin R'.E₀.rank) (Fin R''.E₀.rank) (R₂ i j)
  ext₀_cocycle : ∀ i j k,
    (C.res₁₂ i j k).mapMatrix (R'.E₀.g i j) * (ext₀ j k).map (C.res₂₃ i j k) +
      (ext₀ i j).map (C.res₁₂ i j k) * (C.res₂₃ i j k).mapMatrix (R''.E₀.g j k) =
    (ext₀ i k).map (C.res₁₃ i j k)
  iso₀ : VBIso R₀.E₀ (vbExtension R'.E₀ R''.E₀ ext₀ ext₀_cocycle)

/-- Base-change pullback of a 2-term locally free resolution along phi : C -> D. -/
def resPullback {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    {D : CechRingSystem I S S₂ S₃}
    (φ : CechRingHom C D) (res : TwoTermResolution C) : TwoTermResolution D where
  E₁ := vbPullback φ res.E₁
  E₀ := vbPullback φ res.E₀
  d := {
    mat := fun i => (res.d.mat i).map (φ.f i)
    compat := fun i j => by
      ext a b
      have hL : ∀ x, D.resL i j (φ.f i x) = φ.f₂ i j (C.resL i j x) := fun x => by
        have h := RingHom.congr_fun (φ.commL i j) x
        simpa [RingHom.comp_apply] using h
      have hR : ∀ x, D.resR i j (φ.f j x) = φ.f₂ i j (C.resR i j x) := fun x => by
        have h := RingHom.congr_fun (φ.commR i j) x
        simpa [RingHom.comp_apply] using h
      have h1 : ∑ x : Fin res.E₁.rank,
            D.resL i j (φ.f i (res.d.mat i a x)) * φ.f₂ i j (res.E₁.g i j x b) =
          φ.f₂ i j (∑ x : Fin res.E₁.rank, C.resL i j (res.d.mat i a x) * res.E₁.g i j x b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hL, map_mul]
      have h2 : ∑ x : Fin res.E₀.rank,
            φ.f₂ i j (res.E₀.g i j a x) * D.resR i j (φ.f j (res.d.mat j x b)) =
          φ.f₂ i j (∑ x : Fin res.E₀.rank, res.E₀.g i j a x * C.resR i j (res.d.mat j x b)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hR, map_mul]
      change ∑ x : Fin res.E₁.rank,
            D.resL i j (φ.f i (res.d.mat i a x)) * φ.f₂ i j (res.E₁.g i j x b) =
          ∑ x : Fin res.E₀.rank,
            φ.f₂ i j (res.E₀.g i j a x) * D.resR i j (φ.f j (res.d.mat j x b))
      rw [h1, h2]
      have hc : ∑ x : Fin res.E₁.rank, C.resL i j (res.d.mat i a x) * res.E₁.g i j x b =
          ∑ x : Fin res.E₀.rank, res.E₀.g i j a x * C.resR i j (res.d.mat j x b) :=
        congrArg (fun M => M a b) (res.d.compat i j)
      rw [hc]
  }

/-- Knudsen-Mumford determinant of a 2-term locally free resolution in Pic(C). -/
def kmDet {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (res : TwoTermResolution C) : PicGroup C :=
  picMul (vbDetClass res.E₀) (picInv (vbDetClass res.E₁))

/-- Rank of a 2-term locally free resolution in Z. -/
def kmRank {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (res : TwoTermResolution C) : ℤ :=
  (res.E₀.rank : ℤ) - (res.E₁.rank : ℤ)

/-- Map from 2-term locally free resolutions to the Grothendieck group Pic(C) x Z. -/
def kmClass {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}
    (res : TwoTermResolution C) : PicGroup C × ℤ :=
  (kmDet res, kmRank res)

/-- An exact 2-term projective resolution 0 -> E_1 -> E_0 -> F -> 0 of an R-module F. -/
structure ExactTwoTermMod (R : Type) [CommRing R]
    (F : Type) [AddCommGroup F] [Module R F]
    (E₁ : Type) [AddCommGroup E₁] [Module R E₁]
    (E₀ : Type) [AddCommGroup E₀] [Module R E₀] where
  i : E₁ →ₗ[R] E₀
  p : E₀ →ₗ[R] F
  i_inj : Function.Injective i
  p_surj : Function.Surjective p
  exact : LinearMap.range i = LinearMap.ker p
  proj : ∀ (M : Type) [AddCommGroup M] [Module R M] (q : M →ₗ[R] F),
    Function.Surjective q → ∃ s : E₀ →ₗ[R] M, q.comp s = p

/-- Main theorem (mo-378109): The map Coh(X) -> Pic(X) x Z sending a flat family of
coherent sheaves on a smooth projective curve X to its Grothendieck group class
(det(F), rk(F)) is well-defined via Schanuel's lemma, additive on short exact sequences
(factoring through K_0), strictly functorial under arbitrary base change (hence an
algebraic morphism of stacks), and surjective onto Pic(X) x Z. -/
theorem main :
    (∀ (R : Type) [CommRing R]
        (F : Type) [AddCommGroup F] [Module R F]
        (E₁ E₀ E₁' E₀' : Type)
        [AddCommGroup E₁] [Module R E₁]
        [AddCommGroup E₀] [Module R E₀]
        [AddCommGroup E₁'] [Module R E₁']
        [AddCommGroup E₀'] [Module R E₀']
        (_res₁ : ExactTwoTermMod R F E₁ E₀)
        (_res₂ : ExactTwoTermMod R F E₁' E₀'),
      Nonempty ((E₀ × E₁') ≃ₗ[R] (E₀' × E₁))) ∧
    (∀ {I : Type}
        {R : I → Type} [∀ i, CommRing (R i)]
        {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
        {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
        (C : CechRingSystem I R R₂ R₃)
        (res₁ res₂ : TwoTermResolution C),
      SchanuelRelated res₁ res₂ → kmClass res₁ = kmClass res₂) ∧
    (∀ {I : Type}
        {R : I → Type} [∀ i, CommRing (R i)]
        {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
        {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
        (C : CechRingSystem I R R₂ R₃)
        (res' res₀ res'' : TwoTermResolution C),
      ResShortExact res' res₀ res'' →
        kmDet res₀ = picMul (kmDet res') (kmDet res'') ∧
        kmRank res₀ = kmRank res' + kmRank res'') ∧
    (∀ {I : Type}
        {R : I → Type} [∀ i, CommRing (R i)]
        {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
        {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
        {S : I → Type} [∀ i, CommRing (S i)]
        {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
        {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
        (C : CechRingSystem I R R₂ R₃)
        (D : CechRingSystem I S S₂ S₃)
        (φ : CechRingHom C D)
        (res : TwoTermResolution C),
      kmClass (resPullback φ res) = (picPullback φ (kmDet res), kmRank res)) ∧
    (∀ {I : Type}
        {R : I → Type} [∀ i, CommRing (R i)]
        {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
        {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
        {S : I → Type} [∀ i, CommRing (S i)]
        {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
        {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
        {T : I → Type} [∀ i, CommRing (T i)]
        {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
        {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]
        (C : CechRingSystem I R R₂ R₃)
        (D : CechRingSystem I S S₂ S₃)
        (E : CechRingSystem I T T₂ T₃)
        (φ : CechRingHom C D) (ψ : CechRingHom D E)
        (L : PicGroup C) (res : TwoTermResolution C),
      picPullback (CechRingHom.id C) L = L ∧
      picPullback (CechRingHom.comp ψ φ) L = picPullback ψ (picPullback φ L) ∧
      kmClass (resPullback (CechRingHom.id C) res) = kmClass res ∧
      kmClass (resPullback (CechRingHom.comp ψ φ) res) =
        kmClass (resPullback ψ (resPullback φ res))) ∧
    (∀ {I : Type}
        {R : I → Type} [∀ i, CommRing (R i)]
        {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
        {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
        (C : CechRingSystem I R R₂ R₃)
        (L : PicGroup C) (n : ℤ),
      ∃ res : TwoTermResolution C,
        kmClass res = (L, n) ∧ (0 ≤ n → res.E₁.rank ≤ res.E₀.rank)) := by
  sorry

end OMA.S_mo_378109
