import Mathlib

/-!
# Homotopy classes of the quotient maps between Bott spaces

Source: https://mathoverflow.net/questions/211961 (CC BY-SA 3.0).

The spaces `O` and `O/U` appearing in Bott periodicity represent `KO^7(X)` and `KO^6(X)`.
The question asks for an interpretation of the map `KO^7(X) → KO^6(X)` induced by the
quotient map `O → O/U`, and in particular whether it is always zero, together with the
quaternionic counterpart `Sp → Sp/U` representing `KO^3(X) → KO^2(X)`.

We formalize:
1. For every `n ≥ 1`, the quotient map `O(2n) → O(2n)/U(n)` (with `U(n)` embedded in
   `O(2n)` via realification) is not nullhomotopic and induces a nontrivial map on
   connected components (`π₀`).
2. Passing to the stabilized Bott spaces `O = colim O(2n)` and `O/U = colim O(2n)/U(n)`
   with the colimit topology, the stabilized quotient map `O → O/U` is not nullhomotopic
   and induces a nontrivial map on `π₀`, refuting the suggestion that the induced map
   `KO^7(X) → KO^6(X)` is always zero.
3. For the rank-1 quaternionic quotient `Sp(1) → Sp(1)/U(1)`, the Hopf map
   `q ↦ q * i * star q` descends to a homeomorphism `Sp(1)/U(1) ≃ₜ S²`, identifying the
   quotient map with the Hopf fibration `S³ → S²`.
-/

namespace OMA.S_mo_211961
noncomputable section

/-- The real orthogonal group `O(2n)` indexed by `Fin n ⊕ Fin n`. -/
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ

/-- The complex unitary group `U(n)` indexed by `Fin n`. -/
abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- Realification embedding `M_n(ℂ) → M_{2n}(ℝ)` sending `A + iB` to the block matrix
`[[A, -B], [B, A]]`. -/
def realify (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
    (M.map Complex.im) (M.map Complex.re)

/-- Right coset relation on `O(2n)` for the subgroup `realify n (U n)`. -/
def ouRel (n : ℕ) (A B : O n) : Prop :=
  ∃ M : U n, A.1 * realify n M.1 = B.1

/-- The finite-rank homogeneous space `O(2n)/U(n)`. -/
def OU (n : ℕ) : Type := Quot (ouRel n)

instance instTopologicalSpaceOU (n : ℕ) : TopologicalSpace (OU n) :=
  TopologicalSpace.coinduced (Quot.mk (ouRel n)) inferInstance

/-- The continuous quotient map `O(2n) → O(2n)/U(n)`. -/
def quotMap (n : ℕ) : C(O n, OU n) :=
  ⟨Quot.mk (ouRel n), continuous_coinduced_rng⟩

/-- Matrix stabilization `M_{2n}(ℝ) → M_{2(n+1)}(ℝ)` extending by `1` on the new
real and imaginary basis vectors. -/
def stabMatrix (n : ℕ) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl r, Sum.inl c =>
        Fin.lastCases (Fin.lastCases 1 (fun _ => 0) c)
          (fun r' => Fin.lastCases 0 (fun c' => A (Sum.inl r') (Sum.inl c')) c) r
    | Sum.inl r, Sum.inr c =>
        Fin.lastCases 0
          (fun r' => Fin.lastCases 0 (fun c' => A (Sum.inl r') (Sum.inr c')) c) r
    | Sum.inr r, Sum.inl c =>
        Fin.lastCases 0
          (fun r' => Fin.lastCases 0 (fun c' => A (Sum.inr r') (Sum.inl c')) c) r
    | Sum.inr r, Sum.inr c =>
        Fin.lastCases (Fin.lastCases 1 (fun _ => 0) c)
          (fun r' => Fin.lastCases 0 (fun c' => A (Sum.inr r') (Sum.inr c')) c) r

/-- Generating stabilization relation for the colimit `O = colim_n O(2n)`. -/
inductive stabRel : (Σ n : ℕ, O n) → (Σ n : ℕ, O n) → Prop
  | step {n : ℕ} (A : O n) (B : O (n + 1)) (h : stabMatrix n A.1 = B.1) :
      stabRel ⟨n, A⟩ ⟨n + 1, B⟩

/-- Generating relation for the colimit `O/U = colim_n (O(2n)/U(n))`. -/
inductive bottOURel : (Σ n : ℕ, O n) → (Σ n : ℕ, O n) → Prop
  | step {n : ℕ} (A : O n) (B : O (n + 1)) (h : stabMatrix n A.1 = B.1) :
      bottOURel ⟨n, A⟩ ⟨n + 1, B⟩
  | rightU {n : ℕ} (A B : O n) (M : U n) (h : A.1 * realify n M.1 = B.1) :
      bottOURel ⟨n, A⟩ ⟨n, B⟩

/-- The stabilized Bott space `O = colim_n O(2n)` with the colimit topology. -/
def BottO : Type := Quot stabRel

instance instTopologicalSpaceBottO : TopologicalSpace BottO :=
  TopologicalSpace.coinduced (Quot.mk stabRel) inferInstance

/-- The stabilized Bott space `O/U = colim_n (O(2n)/U(n))` with the colimit topology. -/
def BottOU : Type := Quot bottOURel

instance instTopologicalSpaceBottOU : TopologicalSpace BottOU :=
  TopologicalSpace.coinduced (Quot.mk bottOURel) inferInstance

/-- The continuous quotient map `O → O/U` between stabilized Bott spaces. -/
def bottQuotMap : C(BottO, BottOU) :=
  ⟨Quot.lift (Quot.mk bottOURel) (fun _ _ h =>
      Quot.sound (by cases h with | step A B h => exact bottOURel.step A B h)),
    continuous_coinduced_dom.mpr continuous_coinduced_rng⟩

/-- The rank-1 symplectic group `Sp(1)` of unit quaternions. -/
def Sp1 : Type := {q : Quaternion ℝ // q * star q = 1}

instance instTopologicalSpaceSp1 : TopologicalSpace Sp1 :=
  instTopologicalSpaceSubtype

/-- The subgroup `U(1) ⊂ Sp(1)` of unit complex numbers inside the quaternions. -/
def U1 : Type := {q : Quaternion ℝ // q * star q = 1 ∧ q.imJ = 0 ∧ q.imK = 0}

/-- Right `U(1)`-coset relation on `Sp(1)`. -/
def sp1Rel (p q : Sp1) : Prop :=
  ∃ u : U1, p.1 * u.1 = q.1

/-- The rank-1 quaternionic quotient space `Sp(1)/U(1)`. -/
def Sp1ModU1 : Type := Quot sp1Rel

instance instTopologicalSpaceSp1ModU1 : TopologicalSpace Sp1ModU1 :=
  TopologicalSpace.coinduced (Quot.mk sp1Rel) inferInstance

/-- The quotient map `Sp(1) → Sp(1)/U(1)`. -/
def sp1QuotMap : C(Sp1, Sp1ModU1) :=
  ⟨Quot.mk sp1Rel, continuous_coinduced_rng⟩

/-- The unit 2-sphere `S²` of pure imaginary unit quaternions. -/
def PureUnitQuat : Type := {v : Quaternion ℝ // v.re = 0 ∧ v * star v = 1}

instance instTopologicalSpacePureUnitQuat : TopologicalSpace PureUnitQuat :=
  instTopologicalSpaceSubtype

/-- The Hopf map `q ↦ q * i * star q` on quaternions. -/
def hopfVal (q : Quaternion ℝ) : Quaternion ℝ :=
  q * ⟨0, 1, 0, 0⟩ * star q

/-- The quotient maps `O(2n) → O(2n)/U(n)` (for every `n ≥ 1`) and `O → O/U` are not
nullhomotopic and induce nontrivial maps on connected components (`π₀`), while the
rank-1 quaternionic quotient `Sp(1) → Sp(1)/U(1)` is identified via the Hopf map with
`S³ → S²`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∃ A B : O n,
        ConnectedComponents.mk (quotMap n A) ≠ ConnectedComponents.mk (quotMap n B)) ∧
      (∀ y : OU n, ¬ ContinuousMap.Homotopic (quotMap n) (ContinuousMap.const (O n) y))) ∧
    ((∃ x y : BottO,
        ConnectedComponents.mk (bottQuotMap x) ≠ ConnectedComponents.mk (bottQuotMap y)) ∧
      (∀ y : BottOU, ¬ ContinuousMap.Homotopic bottQuotMap (ContinuousMap.const BottO y))) ∧
    (∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).1 = hopfVal q.1) := by
  sorry

end
end OMA.S_mo_211961
