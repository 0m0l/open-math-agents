import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Complex.Circle

namespace OMA.S_mo_486037

/-- Ordered `k`-point configuration space `Conf_k(ℝ^n) ⊆ (ℝ^n)^k`. -/
def OrderedConf (n k : ℕ) : Type :=
  { f : Fin k → (Fin n → ℝ) // Function.Injective f }

instance (n k : ℕ) : TopologicalSpace (OrderedConf n k) :=
  instTopologicalSpaceSubtype

/-- Symmetric group action equivalence relation on `OrderedConf n k`. -/
def confPermSetoid (n k : ℕ) : Setoid (OrderedConf n k) where
  r f g := ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, f.val (σ i) = g.val i
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ => rfl⟩
      symm := fun ⟨σ, hσ⟩ => ⟨σ.symm, fun i => by simpa using (hσ (σ.symm i)).symm⟩
      trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ => ⟨σ₂.trans σ₁, fun i => (h₁ (σ₂ i)).trans (h₂ i)⟩ }

/-- Unordered `k`-point configuration space `C_{n,k} = Conf_k(ℝ^n) / Σ_k`. -/
def UnorderedConf (n k : ℕ) : Type :=
  Quotient (confPermSetoid n k)

instance (n k : ℕ) : TopologicalSpace (UnorderedConf n k) :=
  instTopologicalSpaceQuotient

/-- Segal's unordered configuration space `C_n = ⨿_{k ≥ 0} C_{n,k}`. -/
def ConfSpace (n : ℕ) : Type :=
  Σ k : ℕ, UnorderedConf n k

instance (n : ℕ) : TopologicalSpace (ConfSpace n) :=
  instTopologicalSpaceSigma

/-- A pointed topological space `(X, base)`. -/
structure PointedSpace where
  carrier : Type
  [top : TopologicalSpace carrier]
  base : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.top

/-- The discrete pointed 0-sphere `S^0 = Bool` with basepoint `false`. -/
def sphereZero : PointedSpace where
  carrier := Bool
  top := ⊥
  base := false

/-- Ordered `k`-point configuration in `ℝ^n` labeled by non-basepoint elements of `X`. -/
def LabeledOrderedConf (n : ℕ) (X : PointedSpace) (k : ℕ) : Type :=
  { p : (Fin k → (Fin n → ℝ)) × (Fin k → X.carrier) //
      Function.Injective p.1 ∧ ∀ i : Fin k, p.2 i ≠ X.base }

instance (n : ℕ) (X : PointedSpace) (k : ℕ) : TopologicalSpace (LabeledOrderedConf n X k) :=
  instTopologicalSpaceSubtype

/-- Symmetric group action equivalence relation on `LabeledOrderedConf n X k`. -/
def labeledPermSetoid (n : ℕ) (X : PointedSpace) (k : ℕ) : Setoid (LabeledOrderedConf n X k) where
  r p q := ∃ σ : Equiv.Perm (Fin k),
    (∀ i : Fin k, p.val.1 (σ i) = q.val.1 i) ∧ (∀ i : Fin k, p.val.2 (σ i) = q.val.2 i)
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
      symm := fun ⟨σ, h₁, h₂⟩ =>
        ⟨σ.symm, fun i => by simpa using (h₁ (σ.symm i)).symm,
          fun i => by simpa using (h₂ (σ.symm i)).symm⟩
      trans := fun ⟨σ₁, h₁, h₂⟩ ⟨σ₂, h₃, h₄⟩ =>
        ⟨σ₂.trans σ₁, fun i => (h₁ (σ₂ i)).trans (h₃ i), fun i => (h₂ (σ₂ i)).trans (h₄ i)⟩ }

/-- Unordered `k`-point `X`-labeled configuration space `C_{n,k}(X)`. -/
def LabeledUnorderedConf (n : ℕ) (X : PointedSpace) (k : ℕ) : Type :=
  Quotient (labeledPermSetoid n X k)

instance (n : ℕ) (X : PointedSpace) (k : ℕ) : TopologicalSpace (LabeledUnorderedConf n X k) :=
  instTopologicalSpaceQuotient

/-- Segal's `X`-labeled configuration space `C_n(X) = ⨿_{k ≥ 0} C_{n,k}(X)`. -/
def LabeledConfSpace (n : ℕ) (X : PointedSpace) : Type :=
  Σ k : ℕ, LabeledUnorderedConf n X k

instance (n : ℕ) (X : PointedSpace) : TopologicalSpace (LabeledConfSpace n X) :=
  instTopologicalSpaceSigma

/-- Bounded-width ordered `k`-point configuration in `(0, L) × ℝ^m` (for Segal's monoid `C'_{m+1}`). -/
def BoundedOrderedConf (m k : ℕ) : Type :=
  { p : ℝ × (Fin k → (Fin (m + 1) → ℝ)) //
      0 ≤ p.1 ∧ Function.Injective p.2 ∧ ∀ i : Fin k, 0 < p.2 i 0 ∧ p.2 i 0 < p.1 }

instance (m k : ℕ) : TopologicalSpace (BoundedOrderedConf m k) :=
  instTopologicalSpaceSubtype

/-- Symmetric group equivalence relation on `BoundedOrderedConf m k` preserving width `L`. -/
def boundedPermSetoid (m k : ℕ) : Setoid (BoundedOrderedConf m k) where
  r p q := p.val.1 = q.val.1 ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, p.val.2 (σ i) = q.val.2 i
  iseqv :=
    { refl := fun _ => ⟨rfl, Equiv.refl _, fun _ => rfl⟩
      symm := fun ⟨hL, σ, hσ⟩ => ⟨hL.symm, σ.symm, fun i => by simpa using (hσ (σ.symm i)).symm⟩
      trans := fun ⟨hL₁, σ₁, h₁⟩ ⟨hL₂, σ₂, h₂⟩ =>
        ⟨hL₁.trans hL₂, σ₂.trans σ₁, fun i => (h₁ (σ₂ i)).trans (h₂ i)⟩ }

/-- Unordered bounded-width `k`-point configuration space `C'_{m+1,k}`. -/
def BoundedUnorderedConf (m k : ℕ) : Type :=
  Quotient (boundedPermSetoid m k)

instance (m k : ℕ) : TopologicalSpace (BoundedUnorderedConf m k) :=
  instTopologicalSpaceQuotient

/-- Segal's strict topological monoid `C'_{m+1} = ⨿_{k ≥ 0} C'_{m+1,k}`. -/
def SegalMonoid (m : ℕ) : Type :=
  Σ k : ℕ, BoundedUnorderedConf m k

instance (m : ℕ) : TopologicalSpace (SegalMonoid m) :=
  instTopologicalSpaceSigma

/-- Shift a point of `ℝ^{m+1}` by `L` in coordinate `0`. -/
def shiftFirstCoord {m : ℕ} (L : ℝ) (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun j => if j = 0 then v 0 + L else v j

/-- Concatenation of two bounded-width ordered configurations along coordinate `0`. -/
def concatBounded {m k₁ k₂ : ℕ} (p₁ : BoundedOrderedConf m k₁) (p₂ : BoundedOrderedConf m k₂) :
    BoundedOrderedConf m (k₁ + k₂) :=
  ⟨(p₁.val.1 + p₂.val.1,
    Fin.addCases p₁.val.2 (fun j => shiftFirstCoord p₁.val.1 (p₂.val.2 j))),
    by
      refine ⟨add_nonneg p₁.property.1 p₂.property.1, ?_, ?_⟩
      · intro a b
        refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) a
        · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
          · intro h
            have hi : p₁.val.2 i₁ = p₁.val.2 i₂ := by simpa [Fin.addCases_left] using h
            exact congrArg (Fin.castAdd k₂) (p₁.property.2.1 hi)
          · intro h
            have h0 : p₁.val.2 i₁ 0 = p₂.val.2 j₂ 0 + p₁.val.1 := by
              simpa [Fin.addCases_left, Fin.addCases_right, shiftFirstCoord] using congrFun h 0
            have hlt1 := (p₁.property.2.2 i₁).2
            have hpos2 := (p₂.property.2.2 j₂).1
            linarith
        · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) b
          · intro h
            have h0 : p₂.val.2 j₁ 0 + p₁.val.1 = p₁.val.2 i₂ 0 := by
              simpa [Fin.addCases_left, Fin.addCases_right, shiftFirstCoord] using congrFun h 0
            have hlt2 := (p₁.property.2.2 i₂).2
            have hpos1 := (p₂.property.2.2 j₁).1
            linarith
          · intro h
            have hj : shiftFirstCoord p₁.val.1 (p₂.val.2 j₁) =
                shiftFirstCoord p₁.val.1 (p₂.val.2 j₂) := by
              simpa [Fin.addCases_right] using h
            have hj' : p₂.val.2 j₁ = p₂.val.2 j₂ := by
              funext c
              have hc := congrFun hj c
              unfold shiftFirstCoord at hc
              split_ifs at hc with h0
              · subst h0; linarith
              · exact hc
            exact congrArg (Fin.natAdd k₁) (p₂.property.2.1 hj')
      · intro a
        refine Fin.addCases (fun i => ?_) (fun j => ?_) a
        · simpa [Fin.addCases_left] using
            ⟨(p₁.property.2.2 i).1, lt_of_lt_of_le (p₁.property.2.2 i).2
              (le_add_of_nonneg_right p₂.property.1)⟩
        · simpa [Fin.addCases_right, shiftFirstCoord] using
            ⟨add_pos_of_pos_of_nonneg (p₂.property.2.2 j).1 p₁.property.1,
              by linarith [(p₂.property.2.2 j).2]⟩⟩

/-- Strict monoid multiplication on `SegalMonoid m = C'_{m+1}` via concatenation along coordinate `0`. -/
def segalMul {m : ℕ} (a b : SegalMonoid m) : SegalMonoid m :=
  ⟨a.1 + b.1,
    Quotient.lift₂ (fun p₁ p₂ => Quotient.mk (boundedPermSetoid m (a.1 + b.1)) (concatBounded p₁ p₂))
      (fun p₁ p₂ q₁ q₂ h₁ h₂ => by
        rcases h₁ with ⟨hL₁, σ₁, hσ₁⟩
        rcases h₂ with ⟨hL₂, σ₂, hσ₂⟩
        refine Quotient.sound ⟨by simp [concatBounded, hL₁, hL₂], ?_, ?_⟩
        · exact (finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv))
        · intro x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [concatBounded, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, hσ₁]
          · simp [concatBounded, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right,
              hL₁, hσ₂])
      a.2 b.2⟩

/-- Identity element `(0, ∅)` of `SegalMonoid m = C'_{m+1}`. -/
def segalOne (m : ℕ) : SegalMonoid m :=
  ⟨0, Quotient.mk (boundedPermSetoid m 0)
    ⟨(0, Fin.elim0), le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- Bounded-width ordered `k`-point `X`-labeled configuration in `(0, L) × ℝ^m`. -/
def LabeledBoundedOrderedConf (m : ℕ) (X : PointedSpace) (k : ℕ) : Type :=
  { p : ℝ × (Fin k → (Fin (m + 1) → ℝ)) × (Fin k → X.carrier) //
      0 ≤ p.1 ∧ Function.Injective p.2.1 ∧
      (∀ i : Fin k, 0 < p.2.1 i 0 ∧ p.2.1 i 0 < p.1) ∧
      (∀ i : Fin k, p.2.2 i ≠ X.base) }

instance (m : ℕ) (X : PointedSpace) (k : ℕ) :
    TopologicalSpace (LabeledBoundedOrderedConf m X k) :=
  instTopologicalSpaceSubtype

/-- Symmetric group equivalence relation on `LabeledBoundedOrderedConf m X k`. -/
def labeledBoundedPermSetoid (m : ℕ) (X : PointedSpace) (k : ℕ) :
    Setoid (LabeledBoundedOrderedConf m X k) where
  r p q := p.val.1 = q.val.1 ∧ ∃ σ : Equiv.Perm (Fin k),
    (∀ i : Fin k, p.val.2.1 (σ i) = q.val.2.1 i) ∧
    (∀ i : Fin k, p.val.2.2 (σ i) = q.val.2.2 i)
  iseqv :=
    { refl := fun _ => ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
      symm := fun ⟨hL, σ, h₁, h₂⟩ =>
        ⟨hL.symm, σ.symm, fun i => by simpa using (h₁ (σ.symm i)).symm,
          fun i => by simpa using (h₂ (σ.symm i)).symm⟩
      trans := fun ⟨hL₁, σ₁, h₁, h₂⟩ ⟨hL₂, σ₂, h₃, h₄⟩ =>
        ⟨hL₁.trans hL₂, σ₂.trans σ₁, fun i => (h₁ (σ₂ i)).trans (h₃ i),
          fun i => (h₂ (σ₂ i)).trans (h₄ i)⟩ }

/-- Unordered bounded-width `k`-point `X`-labeled configuration space `C'_{m+1,k}(X)`. -/
def LabeledBoundedUnorderedConf (m : ℕ) (X : PointedSpace) (k : ℕ) : Type :=
  Quotient (labeledBoundedPermSetoid m X k)

instance (m : ℕ) (X : PointedSpace) (k : ℕ) :
    TopologicalSpace (LabeledBoundedUnorderedConf m X k) :=
  instTopologicalSpaceQuotient

/-- Segal's labeled strict topological monoid `C'_{m+1}(X) = ⨿_{k ≥ 0} C'_{m+1,k}(X)`. -/
def LabeledSegalMonoid (m : ℕ) (X : PointedSpace) : Type :=
  Σ k : ℕ, LabeledBoundedUnorderedConf m X k

instance (m : ℕ) (X : PointedSpace) : TopologicalSpace (LabeledSegalMonoid m X) :=
  instTopologicalSpaceSigma

/-- Concatenation of two labeled bounded-width ordered configurations along coordinate `0`. -/
def concatLabeledBounded {m k₁ k₂ : ℕ} {X : PointedSpace}
    (p₁ : LabeledBoundedOrderedConf m X k₁) (p₂ : LabeledBoundedOrderedConf m X k₂) :
    LabeledBoundedOrderedConf m X (k₁ + k₂) :=
  ⟨(p₁.val.1 + p₂.val.1,
    Fin.addCases p₁.val.2.1 (fun j => shiftFirstCoord p₁.val.1 (p₂.val.2.1 j)),
    Fin.addCases p₁.val.2.2 p₂.val.2.2),
    by
      let q₁ : BoundedOrderedConf m k₁ := ⟨(p₁.val.1, p₁.val.2.1), p₁.property.1, p₁.property.2.1, p₁.property.2.2.1⟩
      let q₂ : BoundedOrderedConf m k₂ := ⟨(p₂.val.1, p₂.val.2.1), p₂.property.1, p₂.property.2.1, p₂.property.2.2.1⟩
      have hq := (concatBounded q₁ q₂).property
      refine ⟨hq.1, hq.2.1, hq.2.2, fun a => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) a
      · simpa [Fin.addCases_left] using p₁.property.2.2.2 i
      · simpa [Fin.addCases_right] using p₂.property.2.2.2 j⟩

/-- Strict monoid multiplication on `LabeledSegalMonoid m X = C'_{m+1}(X)`. -/
def labeledSegalMul {m : ℕ} {X : PointedSpace} (a b : LabeledSegalMonoid m X) :
    LabeledSegalMonoid m X :=
  ⟨a.1 + b.1,
    Quotient.lift₂
      (fun p₁ p₂ => Quotient.mk (labeledBoundedPermSetoid m X (a.1 + b.1)) (concatLabeledBounded p₁ p₂))
      (fun p₁ p₂ q₁ q₂ h₁ h₂ => by
        rcases h₁ with ⟨hL₁, σ₁, hσ₁, hl₁⟩
        rcases h₂ with ⟨hL₂, σ₂, hσ₂, hl₂⟩
        refine Quotient.sound ⟨by simp [concatLabeledBounded, hL₁, hL₂],
          finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv), ?_, ?_⟩
        · intro x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [concatLabeledBounded, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, hσ₁]
          · simp [concatLabeledBounded, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right,
              hL₁, hσ₂]
        · intro x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [concatLabeledBounded, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, hl₁]
          · simp [concatLabeledBounded, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right, hl₂])
      a.2 b.2⟩

/-- Identity element `(0, ∅)` of `LabeledSegalMonoid m X = C'_{m+1}(X)`. -/
def labeledSegalOne (m : ℕ) (X : PointedSpace) : LabeledSegalMonoid m X :=
  ⟨0, Quotient.mk (labeledBoundedPermSetoid m X 0)
    ⟨(0, Fin.elim0, Fin.elim0), le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩⟩

/--
Resolution of the configuration-space equivalences in Segal's *Configuration-Spaces and Iterated
Loop-Spaces* (`mo-486037`):

1. **Segal's monoid model `C'_{m+1}` and `C'_{m+1} ≃ C_{m+1}`**: For every `m ≥ 0` (dimension
   `n = m + 1 ≥ 1`), `(SegalMonoid m, segalMul, segalOne m)` is a strict monoid and is
   homotopy equivalent to `ConfSpace (m + 1)` (hence `B C'_n ≃ B C_n`, NOT `B C_{n-1}`).
2. **PS question (`X = S^0` reduction of Theorem 2 to Theorem 1)**: For every `n ≥ 0`,
   `C_n(S^0) ≃ₜ C_n`, and for every `m ≥ 0`, there is a topological monoid homeomorphism
   `C'_{m+1}(S^0) ≃ₜ C'_{m+1}` (hence `B C'_n(S^0) ≃ B C'_n`).
3. **Contractibility of 1-dimensional configuration spaces `C_{1,k}`**: For every `k ≥ 0`,
   `UnorderedConf 1 k` is contractible (`UnorderedConf 1 k ≃ PUnit`), so `C_1 ≃ ℕ` and
   `B C_1 ≃ S^1`.
4. **Non-contractibility of `C_{2,2} ≃ S^1 = B(Br_2)`**: `UnorderedConf 2 2` is homotopy
   equivalent to `Circle` (`S^1`), demonstrating why `C_{2,2} ≄ C_{1,2}` and why Segal's
   inductive delooping `B C'_2(S^0) ≃ C_1(Σ S^0) = C_1(S^1) ≃ Ω S^2` shifts `X ↦ Σ X` rather
   than giving `B C_1 ≃ B C_2`.
-/
theorem main :
    (∀ m : ℕ,
      (∀ a b c : SegalMonoid m, segalMul (segalMul a b) c = segalMul a (segalMul b c)) ∧
      (∀ a : SegalMonoid m, segalMul (segalOne m) a = a) ∧
      (∀ a : SegalMonoid m, segalMul a (segalOne m) = a) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (SegalMonoid m) (ConfSpace (m + 1)))) ∧
    ((∀ n : ℕ, Nonempty (LabeledConfSpace n sphereZero ≃ₜ ConfSpace n)) ∧
     (∀ m : ℕ, ∃ Φ : LabeledSegalMonoid m sphereZero ≃ₜ SegalMonoid m,
       Φ (labeledSegalOne m sphereZero) = segalOne m ∧
       ∀ a b : LabeledSegalMonoid m sphereZero,
         Φ (labeledSegalMul a b) = segalMul (Φ a) (Φ b))) ∧
    (∀ k : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 2 2) Circle) := by
  sorry

end OMA.S_mo_486037
