import Mathlib

/-!
# Cohomology of the projection of an induced fibration

Source: https://mathoverflow.net/questions/169027

Given a Hurewicz fibration `p : E → B` and a continuous map `f : A → B`, form the pullback
square `W = A ×_B E` with projection `q : W → A`. The question asks whether necessary and
sufficient conditions for `q* : H*(A; k) → H*(W; k)` to vanish in positive degrees (Q1), or
a description of `ker(q*)` (Q2), can be given solely in terms of the cohomology ring maps
`p* : H*(B; k) → H*(E; k)` and `f* : H*(B; k) → H*(A; k)` — even when `k` is a field, `B` is
simply connected, `B` and `A` are finite CW complexes, `E` has the homotopy type of a finite
CW complex, the fiber of `p` is a loop space, and `p*` is split surjective as a graded ring
homomorphism.
-/

namespace OMA.S_mo_169027

/-- A singular `n`-simplex in `X` is a continuous map from the standard topological
`n`-simplex `stdSimplex ℝ (Fin (n + 1))` to `X`. -/
abbrev SingSimplex (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

/-- The `i`-th face map `Δ^n → Δ^{n+1}`. -/
noncomputable def faceMap (n : ℕ) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- Front `m`-face inclusion `Δ^m → Δ^{m+n}` sending vertex `i` to `i`. -/
noncomputable def frontFace (m n : ℕ) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + n + 1))) :=
  ⟨stdSimplex.map (Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n),
    stdSimplex.continuous_map _⟩

/-- Back `n`-face inclusion `Δ^n → Δ^{m+n}` sending vertex `j` to `m + j`. -/
noncomputable def backFace (m n : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + n + 1))) :=
  ⟨stdSimplex.map (Fin.natAdd m), stdSimplex.continuous_map (Fin.natAdd m)⟩

/-- The singular coboundary map `δ^n : C^n(X; k) → C^{n+1}(X; k)`. -/
noncomputable def coboundary (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) : (SingSimplex X n → k) →ₗ[k] (SingSimplex X (n + 1) → k) :=
  ∑ i : Fin (n + 2),
    ((-1 : k) ^ (i : ℕ)) •
      LinearMap.funLeft k k (fun σ : SingSimplex X (n + 1) => σ.comp (faceMap n i))

/-- Singular `n`-cocycles `Z^n(X; k) = ker δ^n`. -/
noncomputable def cocycles (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) : Submodule k (SingSimplex X n → k) :=
  LinearMap.ker (coboundary X k n)

/-- Singular `n`-coboundaries `B^n(X; k)` (`⊥` for `n = 0`, `im δ^{n-1}` for `n > 0`). -/
noncomputable def coboundaries (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) : Submodule k (SingSimplex X n → k) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (coboundary X k m)

/-- The `n`-th singular cohomology module `H^n(X; k) = Z^n(X; k) / (B^n(X; k) ∩ Z^n(X; k))`. -/
noncomputable def SingCohomology (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) : Type _ :=
  cocycles X k n ⧸ (coboundaries X k n).comap (cocycles X k n).subtype

noncomputable instance instAddCommGroupSingCohomology (X : Type*) [TopologicalSpace X]
    (k : Type*) [CommRing k] (n : ℕ) : AddCommGroup (SingCohomology X k n) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleSingCohomology (X : Type*) [TopologicalSpace X]
    (k : Type*) [CommRing k] (n : ℕ) : Module k (SingCohomology X k n) :=
  Submodule.Quotient.module _

/-- Quotient projection `Z^n(X; k) → H^n(X; k)`. -/
noncomputable def cohomologyMk (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) : cocycles X k n →ₗ[k] SingCohomology X k n :=
  Submodule.mkQ _

/-- Pullback of singular cochains along a continuous map `f : C(X, Y)`. -/
noncomputable def cochainPullback (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : (SingSimplex Y n → k) →ₗ[k] (SingSimplex X n → k) :=
  LinearMap.funLeft k k (fun σ : SingSimplex X n => f.comp σ)

/-- Alexander–Whitney cup product on singular cochains. -/
noncomputable def cochainCup {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    (m n : ℕ) (α : SingSimplex X m → k) (β : SingSimplex X n → k) :
    SingSimplex X (m + n) → k :=
  fun σ => α (σ.comp (frontFace m n)) * β (σ.comp (backFace m n))

/-- Restriction of cochain pullback to cocycles. -/
noncomputable def cocyclePullback (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : cocycles Y k n →ₗ[k] cocycles X k n :=
  LinearMap.codRestrict (cocycles X k n)
    ((cochainPullback k f n).comp (cocycles Y k n).subtype)
    (fun α =>
      let hX (β : SingSimplex X n → k) (σ : SingSimplex X (n + 1)) :
          coboundary X k n β σ =
            ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * β (σ.comp (faceMap n i)) :=
        Eq.trans
          (congrFun
            (LinearMap.sum_apply Finset.univ
              (fun i : Fin (n + 2) =>
                ((-1 : k) ^ (i : ℕ)) •
                  LinearMap.funLeft k k (fun τ : SingSimplex X (n + 1) => τ.comp (faceMap n i)))
              β)
            σ)
          (Finset.sum_apply σ Finset.univ
            (fun i : Fin (n + 2) =>
              (((-1 : k) ^ (i : ℕ)) •
                LinearMap.funLeft k k (fun τ : SingSimplex X (n + 1) => τ.comp (faceMap n i))) β))
      let hY (β : SingSimplex Y n → k) (σ : SingSimplex Y (n + 1)) :
          coboundary Y k n β σ =
            ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * β (σ.comp (faceMap n i)) :=
        Eq.trans
          (congrFun
            (LinearMap.sum_apply Finset.univ
              (fun i : Fin (n + 2) =>
                ((-1 : k) ^ (i : ℕ)) •
                  LinearMap.funLeft k k (fun τ : SingSimplex Y (n + 1) => τ.comp (faceMap n i)))
              β)
            σ)
          (Finset.sum_apply σ Finset.univ
            (fun i : Fin (n + 2) =>
              (((-1 : k) ^ (i : ℕ)) •
                LinearMap.funLeft k k (fun τ : SingSimplex Y (n + 1) => τ.comp (faceMap n i))) β))
      let hcomm : coboundary X k n (cochainPullback k f n α.1) =
          cochainPullback k f (n + 1) (coboundary Y k n α.1) :=
        funext (fun σ => Eq.trans (hX (cochainPullback k f n α.1) σ) (hY α.1 (f.comp σ)).symm)
      Eq.trans hcomm
        (Eq.trans (congrArg (cochainPullback k f (n + 1)) α.2)
          (map_zero (cochainPullback k f (n + 1)))))

/-- Induced map `f* : H^n(Y; k) →ₗ[k] H^n(X; k)` on singular cohomology. -/
noncomputable def cohomologyMap (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingCohomology Y k n →ₗ[k] SingCohomology X k n :=
  Submodule.liftQ _ ((cohomologyMk X k n).comp (cocyclePullback k f n))
    (fun α hα =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        (match n, α, hα with
        | 0, _, hα =>
          Eq.trans (congrArg (cochainPullback k f 0) hα)
            (map_zero (cochainPullback k f 0))
        | m + 1, _, ⟨β, hβ⟩ =>
          let hX (γ : SingSimplex X m → k) (σ : SingSimplex X (m + 1)) :
              coboundary X k m γ σ =
                ∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) * γ (σ.comp (faceMap m i)) :=
            Eq.trans
              (congrFun
                (LinearMap.sum_apply Finset.univ
                  (fun i : Fin (m + 2) =>
                    ((-1 : k) ^ (i : ℕ)) •
                      LinearMap.funLeft k k
                        (fun τ : SingSimplex X (m + 1) => τ.comp (faceMap m i)))
                  γ)
                σ)
              (Finset.sum_apply σ Finset.univ
                (fun i : Fin (m + 2) =>
                  (((-1 : k) ^ (i : ℕ)) •
                    LinearMap.funLeft k k
                      (fun τ : SingSimplex X (m + 1) => τ.comp (faceMap m i))) γ))
          let hY (γ : SingSimplex Y m → k) (σ : SingSimplex Y (m + 1)) :
              coboundary Y k m γ σ =
                ∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) * γ (σ.comp (faceMap m i)) :=
            Eq.trans
              (congrFun
                (LinearMap.sum_apply Finset.univ
                  (fun i : Fin (m + 2) =>
                    ((-1 : k) ^ (i : ℕ)) •
                      LinearMap.funLeft k k
                        (fun τ : SingSimplex Y (m + 1) => τ.comp (faceMap m i)))
                  γ)
                σ)
              (Finset.sum_apply σ Finset.univ
                (fun i : Fin (m + 2) =>
                  (((-1 : k) ^ (i : ℕ)) •
                    LinearMap.funLeft k k
                      (fun τ : SingSimplex Y (m + 1) => τ.comp (faceMap m i))) γ))
          let hcomm : coboundary X k m (cochainPullback k f m β) =
              cochainPullback k f (m + 1) (coboundary Y k m β) :=
            funext (fun σ => Eq.trans (hX (cochainPullback k f m β) σ) (hY β (f.comp σ)).symm)
          ⟨cochainPullback k f m β,
            Eq.trans hcomm (congrArg (cochainPullback k f (m + 1)) hβ)⟩))

/-- `p* : H*(B; k) → H*(E; k)` is split surjective as a graded `k`-algebra homomorphism:
there exists a degreewise `k`-linear right inverse `s` preserving the unit `1 ∈ H^0` and
the Alexander–Whitney cup product. -/
def IsSplitSurjectiveGradedRingMap (k : Type*) [CommRing k]
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) : Prop :=
  ∃ s : ∀ n : ℕ, SingCohomology E k n →ₗ[k] SingCohomology B k n,
    (∀ n x, cohomologyMap k p n (s n x) = x) ∧
    (∀ (uE : cocycles E k 0) (uB : cocycles B k 0),
      uE.1 = (fun _ => 1) → uB.1 = (fun _ => 1) →
      s 0 (cohomologyMk E k 0 uE) = cohomologyMk B k 0 uB) ∧
    (∀ (m n : ℕ) (α : cocycles E k m) (β : cocycles E k n)
      (α' : cocycles B k m) (β' : cocycles B k n)
      (γ : cocycles E k (m + n)) (γ' : cocycles B k (m + n)),
      cohomologyMk B k m α' = s m (cohomologyMk E k m α) →
      cohomologyMk B k n β' = s n (cohomologyMk E k n β) →
      γ.1 = cochainCup k m n α.1 β.1 →
      γ'.1 = cochainCup k m n α'.1 β'.1 →
      s (m + n) (cohomologyMk E k (m + n) γ) = cohomologyMk B k (m + n) γ')

/-- Hurewicz fibration (homotopy lifting property with respect to all topological spaces). -/
def IsHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z, E)) (H : C(Z × unitInterval, B)),
    (∀ z : Z, p (g z) = H (z, 0)) →
    ∃ Htilde : C(Z × unitInterval, E),
      (∀ z : Z, Htilde (z, 0) = g z) ∧
      (∀ z : Z, ∀ t : unitInterval, p (Htilde (z, t)) = H (z, t))

/-- The topological pullback `W = A ×_B E` of `p : E → B` along `f : A → B`. -/
abbrev Pullback {B E A : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace A] (p : C(E, B)) (f : C(A, B)) : Type _ :=
  { w : A × E // f w.1 = p w.2 }

/-- The induced projection `q : W → A`. -/
def pullbackProj {B E A : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace A] (p : C(E, B)) (f : C(A, B)) : C(Pullback p f, A) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Based loop space `Ω_{b₀} B` with the compact-open topology. -/
abbrev BasedLoopSpace (B : Type) [TopologicalSpace B] (b₀ : B) : Type :=
  { γ : C(unitInterval, B) // γ 0 = b₀ ∧ γ 1 = b₀ }

/-- Closed unit `d`-ball in `ℝ^d`. -/
abbrev ClosedBall (d : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Unit `(d - 1)`-sphere in `ℝ^d` (empty for `d = 0`). -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Attaching relation identifying the boundary of a `d`-cell with its image under `φ`. -/
inductive CellAttachRel {X : Type} {d : ℕ} (φ : UnitSphere d → X) :
    X ⊕ ClosedBall d → X ⊕ ClosedBall d → Prop
  | attach (x : UnitSphere d) :
      CellAttachRel φ (Sum.inr ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) (Sum.inl (φ x))

/-- The space obtained by attaching a `d`-cell to `X` along `φ`. -/
def CellAttach {X : Type} [TopologicalSpace X] {d : ℕ} (φ : C(UnitSphere d, X)) : Type :=
  Quot (CellAttachRel φ)

instance instTopologicalSpaceCellAttach {X : Type} [TopologicalSpace X] {d : ℕ}
    (φ : C(UnitSphere d, X)) : TopologicalSpace (CellAttach φ) :=
  instTopologicalSpaceQuot

/-- Spaces constructed from `Empty` by finitely many cell attachments. -/
inductive IsFiniteCW : ∀ (X : Type), TopologicalSpace X → Prop
  | empty : IsFiniteCW Empty inferInstance
  | attach {X : Type} {tX : TopologicalSpace X} {d : ℕ}
      (hX : IsFiniteCW X tX) (φ : @ContinuousMap (UnitSphere d) X _ tX) :
      IsFiniteCW (@CellAttach X tX d φ) (@instTopologicalSpaceCellAttach X tX d φ)

/-- A space is a finite CW complex if it is homeomorphic to a space built from `Empty`
by finitely many cell attachments. -/
def IsFiniteCWComplex (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Type) (tK : TopologicalSpace K), IsFiniteCW K tK ∧ Nonempty (X ≃ₜ K)

/-- A space has finite-complex homotopy type if it is homotopy equivalent to a finite CW
complex. -/
def HasFiniteComplexHomotopyType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Type) (tK : TopologicalSpace K),
    IsFiniteCW K tK ∧ Nonempty (ContinuousMap.HomotopyEquiv X K)

/-- MathOverflow 169027: for some field `k`, either the positive-degree vanishing of `q*`
or the degreewise kernel `ker(q*)` is determined by the cohomology ring maps `p*` and `f*`
(even assuming `p` is a Hurewicz fibration over a simply-connected finite CW complex `B`
with finite CW domain `A`, finite-complex-homotopy-type total space `E`, loop-space fiber,
and split-surjective graded ring map `p*`). -/
theorem main :
    ∃ (k : Type) (_ : Field k),
      (∀ {B E A : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace A]
         (p : C(E, B)) (f₀ f₁ : C(A, B)),
         IsHurewiczFibration p →
         SimplyConnectedSpace B →
         IsFiniteCWComplex B →
         IsFiniteCWComplex A →
         HasFiniteComplexHomotopyType E →
         (∃ b₀ : B, Nonempty (↥(p ⁻¹' {b₀}) ≃ₜ BasedLoopSpace B b₀)) →
         IsSplitSurjectiveGradedRingMap k p →
         (∀ n : ℕ, cohomologyMap k f₀ n = cohomologyMap k f₁ n) →
         ((∀ n : ℕ, 0 < n → cohomologyMap k (pullbackProj p f₀) n = 0) ↔
          (∀ n : ℕ, 0 < n → cohomologyMap k (pullbackProj p f₁) n = 0))) ∨
      (∀ {B E A : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace A]
         (p : C(E, B)) (f₀ f₁ : C(A, B)),
         IsHurewiczFibration p →
         SimplyConnectedSpace B →
         IsFiniteCWComplex B →
         IsFiniteCWComplex A →
         HasFiniteComplexHomotopyType E →
         (∃ b₀ : B, Nonempty (↥(p ⁻¹' {b₀}) ≃ₜ BasedLoopSpace B b₀)) →
         IsSplitSurjectiveGradedRingMap k p →
         (∀ n : ℕ, cohomologyMap k f₀ n = cohomologyMap k f₁ n) →
         (∀ n : ℕ, LinearMap.ker (cohomologyMap k (pullbackProj p f₀) n) =
                   LinearMap.ker (cohomologyMap k (pullbackProj p f₁) n))) := by
  sorry

end OMA.S_mo_169027
