import Mathlib

/-!
# Cohomologies associated to residually torsion-free nilpotent groups

Source: https://mathoverflow.net/questions/54962
Author: Peter Goetz

Let `G` be a finitely generated residually torsion-free nilpotent group, `E_G` its Malcev Lie
algebra over `ℚ` (defined canonically via Quillen's complete Hopf algebra `ℚ[G]^` of primitive
elements), and `L = gr(E_G)` its associated graded Lie algebra. The question asks whether the
cohomology algebras `H*(G, ℚ)` and `H*(L, ℚ)` are isomorphic as graded `ℚ`-algebras, both in
general (`Q1`) and when `G` is additionally 1-formal (`Q2`, meaning `E_G` is isomorphic as a
filtered Lie algebra to the degree completion of a quadratic Lie algebra).
-/

noncomputable section

namespace OMA.S_mo_54962

open scoped TensorProduct

/-! ### 1. Residually torsion-free nilpotent groups -/

/-- A group `H` is torsion-free if `x ^ n = 1` with `n ≠ 0` implies `x = 1`. -/
def IsTorsionFree (H : Type*) [Group H] : Prop :=
  ∀ (x : H) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1

/-- A group `G` is residually torsion-free nilpotent if every non-identity element avoids some
normal subgroup `N` whose quotient `G ⧸ N` is torsion-free and nilpotent. -/
def IsResiduallyTorsionFreeNilpotent (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (N : Subgroup G) (_ : N.Normal),
      Group.IsNilpotent (G ⧸ N) ∧ IsTorsionFree (G ⧸ N) ∧ g ∉ N

/-! ### 2. Quillen's completed rational group algebra and Malcev Lie algebra `E_G` -/

/-- The augmentation homomorphism `ε : ℚ[G] → ℚ` sending every `g ∈ G` to `1`. -/
def augHom (G : Type*) [Group G] : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)

/-- The augmentation ideal `I_G = ker ε` of `ℚ[G]` as a two-sided ideal. -/
def augIdeal (G : Type*) [Group G] : TwoSidedIdeal (MonoidAlgebra ℚ G) :=
  TwoSidedIdeal.ker (augHom G).toRingHom

/-- The `n`-th power `I_G^n` of the augmentation ideal as a two-sided ideal of `ℚ[G]`. -/
def augIdealPow (G : Type*) [Group G] : ℕ → TwoSidedIdeal (MonoidAlgebra ℚ G)
  | 0 => ⊤
  | n + 1 =>
    TwoSidedIdeal.span (Set.image2 (· * ·) (augIdeal G : Set _) (augIdealPow G n : Set _))

/-- The `n`-th augmentation quotient ring `ℚ[G] / I_G^n`. -/
abbrev AugQuot (G : Type*) [Group G] (n : ℕ) : Type _ :=
  (augIdealPow G n).ringCon.Quotient

/-- Compatibility of consecutive entries in the inverse system `ℚ[G] / I_G^n`. -/
def augCompat (G : Type*) [Group G] (n : ℕ) (x : AugQuot G (n + 1)) (y : AugQuot G n) : Prop :=
  ∃ r : MonoidAlgebra ℚ G,
    (augIdealPow G (n + 1)).ringCon.mkₐ ℚ r = x ∧ (augIdealPow G n).ringCon.mkₐ ℚ r = y

/-- The `I_G`-adic completion `ℚ[G]^ = lim_n ℚ[G] / I_G^n` as a `ℚ`-subalgebra of the product. -/
def CompletedGroupAlgebra (G : Type*) [Group G] : Subalgebra ℚ (∀ n : ℕ, AugQuot G n) where
  carrier := { x | ∀ n : ℕ, augCompat G n (x (n + 1)) (x n) }
  mul_mem' hx hy n :=
    match hx n, hy n with
    | ⟨r, hr1, hr2⟩, ⟨s, hs1, hs2⟩ =>
      ⟨r * s,
        Eq.trans (map_mul _ r s) (congrArg₂ (· * ·) hr1 hs1),
        Eq.trans (map_mul _ r s) (congrArg₂ (· * ·) hr2 hs2)⟩
  one_mem' _ := ⟨1, map_one _, map_one _⟩
  add_mem' hx hy n :=
    match hx n, hy n with
    | ⟨r, hr1, hr2⟩, ⟨s, hs1, hs2⟩ =>
      ⟨r + s,
        Eq.trans (map_add _ r s) (congrArg₂ (· + ·) hr1 hs1),
        Eq.trans (map_add _ r s) (congrArg₂ (· + ·) hr2 hs2)⟩
  zero_mem' _ := ⟨0, map_zero _, map_zero _⟩
  algebraMap_mem' c _ := ⟨algebraMap ℚ _ c, AlgHom.commutes _ c, AlgHom.commutes _ c⟩

/-- Commutator Lie ring structure on the completed rational group algebra `ℚ[G]^`. -/
instance instLieRingCompletedGroupAlgebra (G : Type*) [Group G] :
    LieRing (CompletedGroupAlgebra G) :=
  LieRing.ofAssociativeRing

/-- The diagonal comultiplication `Δ : ℚ[G] → ℚ[G] ⊗ ℚ[G]` sending `g ↦ g ⊗ g`. -/
def coprodHom (G : Type*) [Group G] :
    MonoidAlgebra ℚ G →ₐ[ℚ] MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G :=
  MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G) G
    { toFun := fun g => MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g (1 : ℚ)
      map_one' := Eq.trans
        (congrArg₂ (· ⊗ₜ[ℚ] ·)
          (MonoidAlgebra.one_def (R := ℚ) (M := G)).symm
          (MonoidAlgebra.one_def (R := ℚ) (M := G)).symm)
        (Algebra.TensorProduct.one_def (R := ℚ) (A := MonoidAlgebra ℚ G)
          (B := MonoidAlgebra ℚ G)).symm
      map_mul' := fun g h =>
        Eq.trans
          (congrArg₂ (· ⊗ₜ[ℚ] ·)
            (Eq.trans (congrArg (MonoidAlgebra.single (g * h)) (mul_one (1 : ℚ)).symm)
              (MonoidAlgebra.single_mul_single (m₁ := g) (m₂ := h) (r₁ := (1 : ℚ))
                (r₂ := (1 : ℚ))).symm)
            (Eq.trans (congrArg (MonoidAlgebra.single (g * h)) (mul_one (1 : ℚ)).symm)
              (MonoidAlgebra.single_mul_single (m₁ := g) (m₂ := h) (r₁ := (1 : ℚ))
                (r₂ := (1 : ℚ))).symm))
          (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm }

/-- The filtration two-sided ideal `I_G^p ⊗ ℚ[G] + ℚ[G] ⊗ I_G^q` in `ℚ[G] ⊗ ℚ[G]`. -/
def tensorFilter (G : Type*) [Group G] (p q : ℕ) :
    TwoSidedIdeal (MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G) :=
  TwoSidedIdeal.span
    ({ t | ∃ a ∈ augIdealPow G p, t = a ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ G) } ∪
     { t | ∃ b ∈ augIdealPow G q, t = (1 : MonoidAlgebra ℚ G) ⊗ₜ[ℚ] b })

/-- Left inclusion into `(ℚ[G] ⊗ ℚ[G]) / (I_G^p ⊗ ℚ[G] + ℚ[G] ⊗ I_G^q)`. -/
def tensorLeftHom (G : Type*) [Group G] (p q : ℕ) :
    MonoidAlgebra ℚ G →ₐ[ℚ] (tensorFilter G p q).ringCon.Quotient :=
  ((tensorFilter G p q).ringCon.mkₐ ℚ).comp Algebra.TensorProduct.includeLeft

/-- Right inclusion into `(ℚ[G] ⊗ ℚ[G]) / (I_G^p ⊗ ℚ[G] + ℚ[G] ⊗ I_G^q)`. -/
def tensorRightHom (G : Type*) [Group G] (p q : ℕ) :
    MonoidAlgebra ℚ G →ₐ[ℚ] (tensorFilter G p q).ringCon.Quotient :=
  ((tensorFilter G p q).ringCon.mkₐ ℚ).comp Algebra.TensorProduct.includeRight

/-- Comultiplication into `(ℚ[G] ⊗ ℚ[G]) / (I_G^p ⊗ ℚ[G] + ℚ[G] ⊗ I_G^q)`. -/
def tensorCoprodHom (G : Type*) [Group G] (p q : ℕ) :
    MonoidAlgebra ℚ G →ₐ[ℚ] (tensorFilter G p q).ringCon.Quotient :=
  ((tensorFilter G p q).ringCon.mkₐ ℚ).comp (coprodHom G)

/-- The Malcev Lie algebra `E_G = P(ℚ[G]^)` of primitive elements in the completed rational
group algebra (Quillen 1969, Appendix A). -/
def MalcevLie (G : Type*) [Group G] : LieSubalgebra ℚ (CompletedGroupAlgebra G) where
  carrier :=
    { x | ∀ p q : ℕ, ∃ r : MonoidAlgebra ℚ G,
      (augIdealPow G (p + q)).ringCon.mkₐ ℚ r = x.1 (p + q) ∧
      tensorCoprodHom G p q r = tensorLeftHom G p q r + tensorRightHom G p q r }
  add_mem' hx hy p q :=
    match hx p q, hy p q with
    | ⟨r, hr1, hr2⟩, ⟨s, hs1, hs2⟩ =>
      ⟨r + s,
        Eq.trans (map_add ((augIdealPow G (p + q)).ringCon.mkₐ ℚ) r s)
          (congrArg₂ (· + ·) hr1 hs1),
        Eq.trans (map_add (tensorCoprodHom G p q) r s)
          (Eq.trans (congrArg₂ (· + ·) hr2 hs2)
            (Eq.trans (add_add_add_comm _ _ _ _)
              (congrArg₂ (· + ·)
                (map_add (tensorLeftHom G p q) r s).symm
                (map_add (tensorRightHom G p q) r s).symm)))⟩
  zero_mem' p q :=
    ⟨0, map_zero ((augIdealPow G (p + q)).ringCon.mkₐ ℚ),
      Eq.trans (map_zero (tensorCoprodHom G p q))
        (Eq.trans (add_zero 0).symm
          (congrArg₂ (· + ·)
            (map_zero (tensorLeftHom G p q)).symm
            (map_zero (tensorRightHom G p q)).symm))⟩
  smul_mem' c {_} hx p q :=
    match hx p q with
    | ⟨r, hr1, hr2⟩ =>
      ⟨c • r,
        Eq.trans (map_smul ((augIdealPow G (p + q)).ringCon.mkₐ ℚ) c r)
          (congrArg (c • ·) hr1),
        Eq.trans (map_smul (tensorCoprodHom G p q) c r)
          (Eq.trans (congrArg (c • ·) hr2)
            (Eq.trans (smul_add c _ _)
              (congrArg₂ (· + ·)
                (map_smul (tensorLeftHom G p q) c r).symm
                (map_smul (tensorRightHom G p q) c r).symm)))⟩
  lie_mem' hx hy p q :=
    match hx p q, hy p q with
    | ⟨r, hr1, hr2⟩, ⟨s, hs1, hs2⟩ =>
      let π := (tensorFilter G p q).ringCon.mkₐ ℚ
      let L := tensorLeftHom G p q
      let R := tensorRightHom G p q
      let C := tensorCoprodHom G p q
      let commLR (a b : MonoidAlgebra ℚ G) : L a * R b = R b * L a :=
        let iL : MonoidAlgebra ℚ G →ₐ[ℚ] MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G :=
          Algebra.TensorProduct.includeLeft
        let iR : MonoidAlgebra ℚ G →ₐ[ℚ] MonoidAlgebra ℚ G ⊗[ℚ] MonoidAlgebra ℚ G :=
          Algebra.TensorProduct.includeRight
        let h1 : iL a * iR b = a ⊗ₜ[ℚ] b :=
          Eq.trans
            (congrArg₂ (· * ·) (Algebra.TensorProduct.includeLeft_apply a)
              (Algebra.TensorProduct.includeRight_apply b))
            (Eq.trans (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b)
              (congrArg₂ (· ⊗ₜ[ℚ] ·) (mul_one a) (one_mul b)))
        let h2 : iR b * iL a = a ⊗ₜ[ℚ] b :=
          Eq.trans
            (congrArg₂ (· * ·) (Algebra.TensorProduct.includeRight_apply b)
              (Algebra.TensorProduct.includeLeft_apply a))
            (Eq.trans (Algebra.TensorProduct.tmul_mul_tmul 1 a b 1)
              (congrArg₂ (· ⊗ₜ[ℚ] ·) (one_mul a) (mul_one b)))
        Eq.trans (map_mul π (iL a) (iR b)).symm
          (Eq.trans (congrArg π (Eq.trans h1 h2.symm)) (map_mul π (iR b) (iL a)))
      letI : LieRing (tensorFilter G p q).ringCon.Quotient := LieRing.ofAssociativeRing
      ⟨r * s - s * r,
        Eq.trans (map_sub ((augIdealPow G (p + q)).ringCon.mkₐ ℚ) (r * s) (s * r))
          (congrArg₂ (· - ·)
            (Eq.trans (map_mul ((augIdealPow G (p + q)).ringCon.mkₐ ℚ) r s)
              (congrArg₂ (· * ·) hr1 hs1))
            (Eq.trans (map_mul ((augIdealPow G (p + q)).ringCon.mkₐ ℚ) s r)
              (congrArg₂ (· * ·) hs1 hr1))),
        Eq.trans (map_sub C (r * s) (s * r))
          (Eq.trans
            (congrArg₂ (· - ·)
              (Eq.trans (map_mul C r s) (congrArg₂ (· * ·) hr2 hs2))
              (Eq.trans (map_mul C s r) (congrArg₂ (· * ·) hs2 hr2)))
            (Eq.trans
              (add_lie (L r) (R r) (L s + R s))
              (Eq.trans
                (congrArg₂ (· + ·)
                  (Eq.trans (lie_add (L r) (L s) (R s))
                    (Eq.trans
                      (congrArg (⁅L r, L s⁆ + ·) (sub_eq_zero.mpr (commLR r s)))
                      (add_zero _)))
                  (Eq.trans (lie_add (R r) (L s) (R s))
                    (Eq.trans
                      (congrArg (· + ⁅R r, R s⁆) (sub_eq_zero.mpr (commLR s r).symm))
                      (zero_add _))))
                (congrArg₂ (· + ·)
                  (Eq.trans
                    (congrArg₂ (· - ·) (map_mul L r s).symm (map_mul L s r).symm)
                    (map_sub L (r * s) (s * r)).symm)
                  (Eq.trans
                    (congrArg₂ (· - ·) (map_mul R r s).symm (map_mul R s r).symm)
                    (map_sub R (r * s) (s * r)).symm)))))⟩

/-- The `n`-th filtration subspace `F_n(E_G) = { x ∈ E_G | x_n = 0 in ℚ[G]/I_G^n }`. -/
def malcevFiltration (G : Type*) [Group G] (n : ℕ) : Submodule ℚ (MalcevLie G) where
  carrier := { x | x.1.1 n = 0 }
  add_mem' hx hy := Eq.trans (congrArg₂ (· + ·) hx hy) (add_zero 0)
  zero_mem' := rfl
  smul_mem' c _ hx := Eq.trans (congrArg (c • ·) hx) (smul_zero c)

/-- `L` is the associated graded Lie algebra `gr(E_G) = ⨁_{n ≥ 1} F_n(E_G) / F_{n+1}(E_G)` of
the Malcev Lie algebra `E_G`. This characterizes `L` uniquely up to graded Lie algebra
isomorphism. -/
def IsMalcevAssociatedGraded (G : Type*) [Group G] (L : Type*) [LieRing L] [LieAlgebra ℚ L] :
    Prop :=
  ∃ ι : ∀ n : ℕ, malcevFiltration G (n + 1) →ₗ[ℚ] L,
    (∀ n : ℕ, LinearMap.ker (ι n) =
      (malcevFiltration G (n + 2)).comap (malcevFiltration G (n + 1)).subtype) ∧
    DirectSum.IsInternal (fun n : ℕ => LinearMap.range (ι n)) ∧
    (∀ (m n : ℕ) (x : malcevFiltration G (m + 1)) (y : malcevFiltration G (n + 1))
      (xy : malcevFiltration G (m + n + 2)),
      xy.1 = ⁅x.1, y.1⁆ → ⁅ι m x, ι n y⁆ = ι (m + n + 1) xy)

/-! ### 3. Quadratic Lie algebras and 1-formality -/

/-- Homogeneous elements of bracket length 2 in `FreeLieAlgebra ℚ (Fin d)`. -/
def bracketLen2 (d : ℕ) : Submodule ℚ (FreeLieAlgebra ℚ (Fin d)) :=
  Submodule.span ℚ
    { x | ∃ i j : Fin d, x = ⁅FreeLieAlgebra.of ℚ i, FreeLieAlgebra.of ℚ j⁆ }

/-- Compatibility of consecutive entries in the LCS completion `lim_n Q / γ_{n+1}(Q)`. -/
def lcsCompat (Q : Type*) [LieRing Q] [LieAlgebra ℚ Q] (n : ℕ)
    (x : Q ⧸ LieModule.lowerCentralSeries ℚ Q Q (n + 1))
    (y : Q ⧸ LieModule.lowerCentralSeries ℚ Q Q n) : Prop :=
  ∃ q : Q, LieSubmodule.Quotient.mk q = x ∧ LieSubmodule.Quotient.mk q = y

/-- Componentwise Lie ring structure on the product `∀ n, Q ⧸ γ_{n+1}(Q)`. -/
instance instLieRingPiLcsQuot (Q : Type*) [LieRing Q] [LieAlgebra ℚ Q] :
    LieRing (∀ n : ℕ, Q ⧸ LieModule.lowerCentralSeries ℚ Q Q n) where
  bracket x y n := ⁅x n, y n⁆
  add_lie x y z := funext fun n => add_lie (x n) (y n) (z n)
  lie_add x y z := funext fun n => lie_add (x n) (y n) (z n)
  lie_self x := funext fun n => lie_self (x n)
  leibniz_lie x y z := funext fun n => leibniz_lie (x n) (y n) (z n)

/-- Componentwise `ℚ`-Lie algebra structure on the product `∀ n, Q ⧸ γ_{n+1}(Q)`. -/
instance instLieAlgebraPiLcsQuot (Q : Type*) [LieRing Q] [LieAlgebra ℚ Q] :
    LieAlgebra ℚ (∀ n : ℕ, Q ⧸ LieModule.lowerCentralSeries ℚ Q Q n) where
  lie_smul c x y := funext fun n => lie_smul c (x n) (y n)

/-- The lower-central-series completion `Q^ = lim_n Q / γ_{n+1}(Q)` of a Lie algebra `Q`. -/
def CompletedLie (Q : Type*) [LieRing Q] [LieAlgebra ℚ Q] :
    LieSubalgebra ℚ (∀ n : ℕ, Q ⧸ LieModule.lowerCentralSeries ℚ Q Q n) where
  carrier := { x | ∀ n : ℕ, lcsCompat Q n (x (n + 1)) (x n) }
  add_mem' hx hy n :=
    match hx n, hy n with
    | ⟨q₁, h1, h1'⟩, ⟨q₂, h2, h2'⟩ =>
      ⟨q₁ + q₂, congrArg₂ (· + ·) h1 h2, congrArg₂ (· + ·) h1' h2'⟩
  zero_mem' _ := ⟨0, rfl, rfl⟩
  smul_mem' c {_} hx n :=
    match hx n with
    | ⟨q, h, h'⟩ => ⟨c • q, congrArg (c • ·) h, congrArg (c • ·) h'⟩
  lie_mem' hx hy n :=
    match hx n, hy n with
    | ⟨q₁, h1, h1'⟩, ⟨q₂, h2, h2'⟩ =>
      ⟨⁅q₁, q₂⁆, congrArg₂ (⁅·, ·⁆) h1 h2, congrArg₂ (⁅·, ·⁆) h1' h2'⟩

/-- A group `G` is 1-formal if its Malcev Lie algebra `E_G` is isomorphic as a filtered Lie
algebra to the degree completion of a quotient of a finitely generated free Lie algebra by
homogeneous relations of bracket length 2. -/
def IsOneFormal (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ) (R : Set (FreeLieAlgebra ℚ (Fin d))),
    R ⊆ (bracketLen2 d : Set (FreeLieAlgebra ℚ (Fin d))) ∧
    ∃ e : MalcevLie G ≃ₗ⁅ℚ⁆
      CompletedLie
        (FreeLieAlgebra ℚ (Fin d) ⧸
          LieSubmodule.lieSpan ℚ (FreeLieAlgebra ℚ (Fin d)) R),
      ∀ (k : ℕ) (x : MalcevLie G), x.1.1 (k + 1) = 0 ↔ (e x).1 k = 0

/-! ### 4. Group cohomology `H*(G, ℚ)` and Lie algebra cohomology `H*(L, ℚ)` -/

/-- Inhomogeneous `n`-cochains `(Fin n → G) → ℚ` for group cohomology with trivial `ℚ` action. -/
abbrev GroupCochain (G : Type*) (n : ℕ) : Type _ :=
  (Fin n → G) → ℚ

/-- The `i`-th inner face map multiplying adjacent entries `i` and `i + 1`. -/
def groupInnerFace (G : Type*) [Group G] {n : ℕ} (i : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun j =>
    if j.val < i.val then g j.castSucc
    else if j.val = i.val then g i.castSucc * g i.succ
    else g j.succ

/-- Standard inhomogeneous coboundary `d^n : C^n(G, ℚ) → C^{n+1}(G, ℚ)`. -/
def groupCoboundary (G : Type*) [Group G] (n : ℕ) :
    GroupCochain G n →ₗ[ℚ] GroupCochain G (n + 1) :=
  LinearMap.funLeft ℚ ℚ (fun g (i : Fin n) => g i.succ) +
  (Finset.univ.sum fun i : Fin n =>
    ((-1 : ℚ) ^ (i.val + 1)) • LinearMap.funLeft ℚ ℚ (groupInnerFace G i)) +
  ((-1 : ℚ) ^ (n + 1)) • LinearMap.funLeft ℚ ℚ (fun g (i : Fin n) => g i.castSucc)

/-- Group `n`-cocycles `Z^n(G, ℚ)`. -/
def GroupZ (G : Type*) [Group G] (n : ℕ) : Submodule ℚ (GroupCochain G n) :=
  LinearMap.ker (groupCoboundary G n)

/-- Group `n`-coboundaries `B^n(G, ℚ)`. -/
def GroupB (G : Type*) [Group G] : ∀ n : ℕ, Submodule ℚ (GroupCochain G n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (groupCoboundary G n)

/-- Group cohomology `H^n(G, ℚ) = Z^n(G, ℚ) / (B^n(G, ℚ) ∩ Z^n(G, ℚ))`. -/
abbrev GroupH (G : Type*) [Group G] (n : ℕ) : Type _ :=
  GroupZ G n ⧸ (GroupB G n).comap (GroupZ G n).subtype

/-- Quotient map from group `n`-cocycles to `H^n(G, ℚ)`. -/
def groupHmk (G : Type*) [Group G] (n : ℕ) : GroupZ G n →ₗ[ℚ] GroupH G n :=
  Submodule.mkQ _

/-- Alexander-Whitney cup product on inhomogeneous group cochains. -/
def groupCup (G : Type*) {p q : ℕ} (f : GroupCochain G p) (h : GroupCochain G q) :
    GroupCochain G (p + q) :=
  fun g => f (fun i => g (Fin.castAdd q i)) * h (fun j => g (Fin.natAdd p j))

/-- The unit `0`-cocycle `1 : (Fin 0 → G) → ℚ`. -/
def groupUnit (G : Type*) : GroupCochain G 0 :=
  fun _ => 1

/-- Chevalley-Eilenberg `n`-cochains `Λ^n(L*) = AlternatingMap ℚ L ℚ (Fin n)`. -/
abbrev LieCochain (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) : Type _ :=
  L [⋀^Fin n]→ₗ[ℚ] ℚ

/-- Argument tuple `(⁅x i, x j⁆, x_0, ..., x̂_i, ..., x̂_j, ..., x_n)` for `i < j`. -/
def ceArg (L : Type*) [LieRing L] {n : ℕ} (i j : Fin (n + 1)) (hij : i < j)
    (x : Fin (n + 1) → L) : Fin n → L :=
  match n, i, j, hij, x with
  | 0, _, _, _, _ => Fin.elim0
  | m + 1, i, j, hij, x =>
    Fin.cases ⁅x i, x j⁆
      (fun r : Fin m =>
        x (j.succAbove
          ((⟨i.val, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).succAbove r)))

/-- Coercion from alternating `n`-cochains to raw functions `(Fin n → L) → ℚ` as a linear map. -/
def lieCochainToFun (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) :
    LieCochain L n →ₗ[ℚ] ((Fin n → L) → ℚ) where
  toFun ω := ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Raw Chevalley-Eilenberg coboundary `d^n : C^n(L, ℚ) → ((Fin (n+1) → L) → ℚ)`. -/
def lieCoboundaryRaw (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) :
    LieCochain L n →ₗ[ℚ] ((Fin (n + 1) → L) → ℚ) :=
  (Finset.univ.sum fun i : Fin (n + 1) =>
    Finset.univ.sum fun j : Fin (n + 1) =>
      if hij : i < j then
        ((-1 : ℚ) ^ (i.val + j.val)) •
          (LinearMap.funLeft ℚ ℚ (ceArg L i j hij)).comp (lieCochainToFun L n)
      else 0)

/-- Lie algebra `n`-cocycles `Z^n(L, ℚ)`. -/
def LieZ (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) : Submodule ℚ (LieCochain L n) :=
  LinearMap.ker (lieCoboundaryRaw L n)

/-- Lie algebra `n`-coboundaries `B^n(L, ℚ)`. -/
def LieB (L : Type*) [LieRing L] [LieAlgebra ℚ L] : ∀ n : ℕ, Submodule ℚ (LieCochain L n)
  | 0 => ⊥
  | n + 1 => (LinearMap.range (lieCoboundaryRaw L n)).comap (lieCochainToFun L (n + 1))

/-- Lie algebra cohomology `H^n(L, ℚ) = Z^n(L, ℚ) / (B^n(L, ℚ) ∩ Z^n(L, ℚ))`. -/
abbrev LieH (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) : Type _ :=
  LieZ L n ⧸ (LieB L n).comap (LieZ L n).subtype

/-- Quotient map from Lie algebra `n`-cocycles to `H^n(L, ℚ)`. -/
def lieHmk (L : Type*) [LieRing L] [LieAlgebra ℚ L] (n : ℕ) : LieZ L n →ₗ[ℚ] LieH L n :=
  Submodule.mkQ _

/-- Exterior (wedge) product on Chevalley-Eilenberg cochains via `AlternatingMap.domCoprod`. -/
def lieWedge (L : Type*) [LieRing L] [LieAlgebra ℚ L] {p q : ℕ}
    (a : LieCochain L p) (b : LieCochain L q) : LieCochain L (p + q) :=
  ((LinearMap.mul' ℚ ℚ).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv

/-- The unit `0`-cochain `1 : L [⋀^Fin 0]→ₗ[ℚ] ℚ`. -/
def lieUnit (L : Type*) [LieRing L] [LieAlgebra ℚ L] : LieCochain L 0 :=
  AlternatingMap.constOfIsEmpty ℚ L (Fin 0) (1 : ℚ)

/-- A graded `ℚ`-algebra isomorphism between `H*(G, ℚ)` and `H*(L, ℚ)`. -/
def GradedCohomologyIso (G : Type*) [Group G] (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Prop :=
  ∃ Φ : ∀ n : ℕ, GroupH G n ≃ₗ[ℚ] LieH L n,
    (∀ (u : GroupZ G 0) (v : LieZ L 0),
      u.1 = groupUnit G → v.1 = lieUnit L → Φ 0 (groupHmk G 0 u) = lieHmk L 0 v) ∧
    (∀ (p q : ℕ) (f : GroupZ G p) (h : GroupZ G q) (a : LieZ L p) (b : LieZ L q),
      Φ p (groupHmk G p f) = lieHmk L p a →
      Φ q (groupHmk G q h) = lieHmk L q b →
      ∀ (fh : GroupZ G (p + q)) (ab : LieZ L (p + q)),
        fh.1 = groupCup G f.1 h.1 →
        ab.1 = lieWedge L a.1 b.1 →
        Φ (p + q) (groupHmk G (p + q) fh) = lieHmk L (p + q) ab)

/-! ### 5. The two questions of MO 54962 -/

/-- Question 1 of MO 54962: for every finitely generated residually torsion-free nilpotent
group `G` and associated graded Lie algebra `L = gr(E_G)`, are `H*(G, ℚ)` and `H*(L, ℚ)`
isomorphic as graded `ℚ`-algebras? -/
def Q1 : Prop :=
  ∀ (G : Type) [Group G],
    Group.FG G →
    IsResiduallyTorsionFreeNilpotent G →
    ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L],
      IsMalcevAssociatedGraded G L →
      GradedCohomologyIso G L

/-- Question 2 of MO 54962: does the same hold when `G` is additionally assumed 1-formal? -/
def Q2 : Prop :=
  ∀ (G : Type) [Group G],
    Group.FG G →
    IsResiduallyTorsionFreeNilpotent G →
    IsOneFormal G →
    ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L],
      IsMalcevAssociatedGraded G L →
      GradedCohomologyIso G L

/-- Main statement (MO 54962): either Question 1 or Question 2 holds affirmatively.
Disproving `main` simultaneously refutes both Question 1 and Question 2 (`¬ Q1 ∧ ¬ Q2`). -/
theorem main : Q1 ∨ Q2 := by sorry

end OMA.S_mo_54962
