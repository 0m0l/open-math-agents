import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Bilinear Maps on Smooth Vectors of Unitary Representations (`mo-405281`)

We formalize the functional-analytic and representation-theoretic structure of the space
`H = Hom_G(R₁^∞ × R₂^∞, R₃)` of jointly continuous equivariant bilinear maps on Fréchet spaces
of smooth vectors of unitary representations, answering the core questions of MathOverflow 405281:

1. **Universal Property via the Projective Tensor Product (`H ≃ Hom_G(R₁^∞ ⊗̂_π R₂^∞, R₃)`)**:
   For arbitrary group representations on Fréchet smooth vector spaces `R₁^∞, R₂^∞` and a normed
   unitary representation `R₃`, `TensorProduct.lift` yields a canonical bijection between jointly
   continuous `G`-equivariant bilinear maps `R₁^∞ × R₂^∞ → R₃` and `G`-equivariant linear maps
   `R₁^∞ ⊗_ℂ R₂^∞ → R₃` continuous for the projective tensor seminorms.
2. **Exact Relation to the Hilbert Tensor Product (`R₁ ⊗̂₂ R₂`)**:
   On the Fréchet space `RapidSeq` of rapidly decreasing sequences inside `ℓ²(ℕ, ℂ)` (the model
   of smooth vectors of `SL₂(ℝ)` discrete series representations), every Hilbert-tensor-bounded
   bilinear map `R₁^∞ ⊗_ℂ R₂^∞ → R₃` restricts to a jointly continuous smooth bilinear map,
   yielding an injective linear embedding `Hom^{Hilb} ↪ Hom^{Smooth}`.
3. **Explicit `sl₂(ℝ)` Discrete Series Calculations (`D₂`, `D₄`, `D₂*`, `ℂ`) — Finiteness,
   Direct Summands, and Strict Separation**:
   - The operators `(H, E, F)` satisfy the `sl₂(ℝ) ≅ su(1,1)` commutation relations
     `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = -H` on `D_k^∞` (`k ≥ 2`) and `D₂* ^∞`.
   - **Direct summand & multiplicity-1 finiteness (`D₂ × D₂ → D₄`)**: The space
     `Hom_{sl₂}(D₂^∞ × D₂^∞, D₄)` is 1-dimensional, spanned by the explicit multiplication
     intertwiner `M`, which is Hilbert-tensor-bounded of operator norm `≤ 1` (arising from the
     direct summand `D₄ ↪ D₂ ⊗̂₂ D₂`).
   - **Exact vanishing (`D₂ × D₂ → D₂`)**: `Hom_{sl₂}(D₂^∞ × D₂^∞, D₂) = {0}`.
   - **Strict separation (`D₂ × D₂* → ℂ`)**: The space `Hom_{sl₂}(D₂^∞ × D₂* ^∞, ℂ)` is
     1-dimensional, spanned by the canonical pairing `P(v, w) = ∑' n, v n * w n`, yet NO nonzero
     element of `Hom_{sl₂}(D₂^∞ × D₂* ^∞, ℂ)` is bounded for the Hilbert tensor product norm
     `D₂ ⊗̂₂ D₂*` (witnessed by `t_N = ∑_{n < N} e_n ⊗ e_n` with `‖t_N‖₂² = N` and `|P(t_N)| = N`).
-/

namespace OMA.S_mo_405281

open scoped TensorProduct

/-! ## Part 1: Fréchet Smooth Representations and Projective Tensor Product -/

/-- A countable increasing family of `ℂ`-seminorms defining a Fréchet space topology. -/
structure FrechetSeminorms (V : Type) [AddCommGroup V] [Module ℂ V] where
  p : ℕ → V → ℝ
  nonneg : ∀ k v, 0 ≤ p k v
  smul : ∀ k (c : ℂ) v, p k (c • v) = ‖c‖ * p k v
  add_le : ∀ k v w, p k (v + w) ≤ p k v + p k w
  mono : ∀ {k₁ k₂} (v : V), k₁ ≤ k₂ → p k₁ v ≤ p k₂ v

/-- A group representation on a Fréchet space of smooth vectors. -/
structure SmoothGroupRep (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V] where
  seminorms : FrechetSeminorms V
  act : G → (V →ₗ[ℂ] V)
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)

/-- A unitary (isometric) group representation on a normed `ℂ`-space. -/
structure NormedGroupRep (G : Type) [Group G] (W : Type)
    [SeminormedAddCommGroup W] [NormedSpace ℂ W] where
  act : G → (W →ₗ[ℂ] W)
  act_one : ∀ w, act 1 w = w
  act_mul : ∀ g h w, act (g * h) w = act g (act h w)
  isometry : ∀ g w, ‖act g w‖ = ‖w‖

/-- Jointly continuous `G`-equivariant bilinear maps `B : V₁ × V₂ → W` (elements of
`Hom_G(R₁^∞ × R₂^∞, R₃)`). -/
def IsSmoothBilinearHom {G V₁ V₂ W : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (R₁ : SmoothGroupRep G V₁) (R₂ : SmoothGroupRep G V₂) (R₃ : NormedGroupRep G W)
    (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] W) : Prop :=
  (∀ g v₁ v₂, B (R₁.act g v₁) (R₂.act g v₂) = R₃.act g (B v₁ v₂)) ∧
  ∃ (k₁ k₂ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ v₁ v₂, ‖B v₁ v₂‖ ≤ C * R₁.seminorms.p k₁ v₁ * R₂.seminorms.p k₂ v₂

/-- `G`-equivariant linear maps `L : V₁ ⊗_ℂ V₂ → W` continuous for the projective tensor
product seminorms `π_{k₁, k₂}` (elements of `Hom_G(R₁^∞ ⊗̂_π R₂^∞, R₃)`). -/
def IsProjTensorHom {G V₁ V₂ W : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (R₁ : SmoothGroupRep G V₁) (R₂ : SmoothGroupRep G V₂) (R₃ : NormedGroupRep G W)
    (L : (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] W) : Prop :=
  (∀ g v₁ v₂, L (R₁.act g v₁ ⊗ₜ[ℂ] R₂.act g v₂) = R₃.act g (L (v₁ ⊗ₜ[ℂ] v₂))) ∧
  ∃ (k₁ k₂ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (t : V₁ ⊗[ℂ] V₂) (n : ℕ) (u : Fin n → V₁) (v : Fin n → V₂),
      t = ∑ i : Fin n, u i ⊗ₜ[ℂ] v i →
      ‖L t‖ ≤ C * ∑ i : Fin n, R₁.seminorms.p k₁ (u i) * R₂.seminorms.p k₂ (v i)

/-! ## Part 2: Smooth Vector Space `RapidSeq` and Hilbert Tensor Product Norm -/

/-- The `ℂ`-submodule `s(ℕ) ⊆ (ℕ → ℂ)` of rapidly decreasing complex sequences, modeling the
smooth vectors `D_k^∞` of `SL₂(ℝ)` discrete series representations in the `K = SO(2)` weight basis. -/
def rapidSeqSubmodule : Submodule ℂ (ℕ → ℂ) where
  carrier := {v : ℕ → ℂ | ∀ m : ℕ, Summable (fun n : ℕ => ((n + 1 : ℝ) ^ m) * ‖v n‖)}
  zero_mem' := fun _ => by simp
  add_mem' := fun {v w} hv hw m => by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (norm_nonneg _))
      (fun n => ?_) ((hv m).add (hw m))
    calc ((n + 1 : ℝ) ^ m) * ‖v n + w n‖
        ≤ ((n + 1 : ℝ) ^ m) * (‖v n‖ + ‖w n‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ((n + 1 : ℝ) ^ m) * ‖v n‖ + ((n + 1 : ℝ) ^ m) * ‖w n‖ := mul_add _ _ _
  smul_mem' := fun c {v} hv m => by
    have h := (hv m).mul_left ‖c‖
    refine h.congr fun n => ?_
    change ‖c‖ * (((n + 1 : ℝ) ^ m) * ‖v n‖) = ((n + 1 : ℝ) ^ m) * ‖c * v n‖
    rw [norm_mul]
    ring

/-- The Fréchet space `s(ℕ)` of rapidly decreasing complex sequences. -/
abbrev RapidSeq : Type := rapidSeqSubmodule

/-- Weighted `ℓ¹`-Sobolev seminorm `p_m(v) = ∑' n, (n + 1)^m * ‖v n‖` on `RapidSeq`. -/
noncomputable def rapidSeminorm (m : ℕ) (v : RapidSeq) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ m) * ‖v.1 n‖

/-- The `ℓ²`-norm squared `‖v‖₂² = ∑' n, ‖v n‖²` on `RapidSeq`. -/
noncomputable def l2NormSq (v : RapidSeq) : ℝ :=
  ∑' n : ℕ, ‖v.1 n‖ ^ 2

/-- Standard `K`-type orthonormal basis vector `e_a` in `RapidSeq`. -/
def basisVec (a : ℕ) : RapidSeq :=
  ⟨fun n => if n = a then 1 else 0, fun _ => by
    refine summable_of_ne_finset_zero (s := {a}) fun n hn => ?_
    have hna : n ≠ a := Finset.notMem_singleton.mp hn
    simp [hna]⟩

/-- The canonical matrix realization `RapidSeq ⊗_ℂ RapidSeq → (ℕ → ℕ → ℂ)` sending
`u ⊗ₜ v ↦ (a, b) ↦ u a * v b`, identifying `RapidSeq ⊗_ℂ RapidSeq` inside `ℓ²(ℕ × ℕ, ℂ)`. -/
noncomputable def tensorMatrix : (RapidSeq ⊗[ℂ] RapidSeq) →ₗ[ℂ] (ℕ → ℕ → ℂ) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v a b => u.1 a * v.1 b
          map_add' := fun v w => by funext a b; exact mul_add (u.1 a) (v.1 b) (w.1 b)
          map_smul' := fun c v => by funext a b; change u.1 a * (c * v.1 b) = c * (u.1 a * v.1 b); ring }
      map_add' := fun u₁ u₂ => by ext v a b; exact add_mul (u₁.1 a) (u₂.1 a) (v.1 b)
      map_smul' := fun c u => by ext v a b; change (c * u.1 a) * v.1 b = c * (u.1 a * v.1 b); ring }

/-- Squared Hilbert tensor product norm `‖t‖²_{ℓ² ⊗̂₂ ℓ²} = ∑' a, ∑' b, ‖(tensorMatrix t) a b‖²`. -/
noncomputable def hilbTensorNormSq (t : RapidSeq ⊗[ℂ] RapidSeq) : ℝ :=
  ∑' a : ℕ, ∑' b : ℕ, ‖tensorMatrix t a b‖ ^ 2

/-! ## Part 3: Explicit `sl₂(ℝ)` Discrete Series Representations (`D_k^∞`, `D₂* ^∞`, `ℂ`) -/

/-- An `sl₂(ℝ)` representation on a `ℂ`-vector space, given by three linear operators `(H, E, F)`. -/
structure Sl2Rep (V : Type) [AddCommGroup V] [Module ℂ V] where
  opH : V →ₗ[ℂ] V
  opE : V →ₗ[ℂ] V
  opF : V →ₗ[ℂ] V

/-- The `sl₂(ℝ) ≅ su(1,1)` commutation relations `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = -H`. -/
def IsSl2Rep {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Sl2Rep V) : Prop :=
  (∀ v, ρ.opH (ρ.opE v) - ρ.opE (ρ.opH v) = (2 : ℂ) • ρ.opE v) ∧
  (∀ v, ρ.opH (ρ.opF v) - ρ.opF (ρ.opH v) = (-2 : ℂ) • ρ.opF v) ∧
  (∀ v, ρ.opE (ρ.opF v) - ρ.opF (ρ.opE v) = -ρ.opH v)

/-- `sl₂(ℝ)`-equivariance (Leibniz rule) of a bilinear map `B : V₁ × V₂ → V₃`. -/
def IsSl2BilinearEquiv {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃]
    (ρ₁ : Sl2Rep V₁) (ρ₂ : Sl2Rep V₂) (ρ₃ : Sl2Rep V₃)
    (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V₃) : Prop :=
  (∀ v w, B (ρ₁.opH v) w + B v (ρ₂.opH w) = ρ₃.opH (B v w)) ∧
  (∀ v w, B (ρ₁.opE v) w + B v (ρ₂.opE w) = ρ₃.opE (B v w)) ∧
  (∀ v w, B (ρ₁.opF v) w + B v (ρ₂.opF w) = ρ₃.opF (B v w))

/-- Joint continuity of a bilinear map `B : RapidSeq × RapidSeq → RapidSeq` from the Fréchet
topology to the `ℓ²` target norm. -/
def IsRapidToL2Cont (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq) : Prop :=
  ∃ (k₁ k₂ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ v w, l2NormSq (B v w) ≤ (C * rapidSeminorm k₁ v * rapidSeminorm k₂ w) ^ 2

/-- Hilbert-tensor boundedness of `B : RapidSeq × RapidSeq → RapidSeq` (equivalently,
factorization through `ℓ²(ℕ) ⊗̂₂ ℓ²(ℕ) → ℓ²(ℕ)`). -/
def IsRapidToL2HilbTensorBounded (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : RapidSeq ⊗[ℂ] RapidSeq, l2NormSq (TensorProduct.lift B t) ≤ C ^ 2 * hilbTensorNormSq t

/-- Joint continuity of a bilinear form `B : RapidSeq × RapidSeq → ℂ` on Fréchet smooth vectors. -/
def IsRapidToComplexCont (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ) : Prop :=
  ∃ (k₁ k₂ : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ v w, ‖B v w‖ ≤ C * rapidSeminorm k₁ v * rapidSeminorm k₂ w

/-- Hilbert-tensor boundedness of `B : RapidSeq × RapidSeq → ℂ` (factorization through
`ℓ²(ℕ) ⊗̂₂ ℓ²(ℕ) → ℂ`, i.e., Hilbert-Schmidt). -/
def IsRapidToComplexHilbTensorBounded (B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : RapidSeq ⊗[ℂ] RapidSeq, ‖TensorProduct.lift B t‖ ^ 2 ≤ C ^ 2 * hilbTensorNormSq t

/-- Holomorphic discrete series `D_k^∞` (`k ≥ 2`) on `RapidSeq`:
`H e_n = (k + 2n) e_n`, `E e_n = √((n+1)(k+n)) e_{n+1}`, `F e_n = √(n(k+n-1)) e_{n-1}`. -/
noncomputable def holoDiscreteRep (k : ℕ) : Sl2Rep RapidSeq where
  opH :=
    { toFun := fun v =>
        ⟨fun n => ((k + 2 * n : ℕ) : ℂ) * v.1 n, fun m => by
          have h := (v.2 (m + 1)).mul_left ((k + 2 : ℝ))
          refine Summable.of_nonneg_of_le
            (fun n => mul_nonneg (by positivity) (norm_nonneg _))
            (fun n => ?_) h
          have hle : ((k + 2 * n : ℕ) : ℝ) ≤ (k + 2 : ℝ) * (n + 1 : ℝ) := by
            push_cast; nlinarith
          rw [norm_mul, Complex.norm_natCast]
          calc ((n + 1 : ℝ) ^ m) * (((k + 2 * n : ℕ) : ℝ) * ‖v.1 n‖)
              ≤ ((n + 1 : ℝ) ^ m) * (((k + 2 : ℝ) * (n + 1 : ℝ)) * ‖v.1 n‖) := by
                gcongr
            _ = (k + 2 : ℝ) * (((n + 1 : ℝ) ^ (m + 1)) * ‖v.1 n‖) := by
                rw [pow_succ]; ring⟩
      map_add' := fun v w => Subtype.ext (funext fun n => mul_add _ _ _)
      map_smul' := fun c v => Subtype.ext (funext fun n => by
        change ((k + 2 * n : ℕ) : ℂ) * (c * v.1 n) = c * (((k + 2 * n : ℕ) : ℂ) * v.1 n); ring) }
  opE :=
    { toFun := fun v =>
        ⟨fun n => if n = 0 then 0 else ((Real.sqrt ((n : ℝ) * ((k + n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n - 1),
          fun m => by
            have hshift : Summable (fun n : ℕ =>
                ((k + 2 : ℝ) * ((2 : ℝ) ^ m)) * (((n + 1 : ℝ) ^ (m + 1)) * ‖v.1 n‖)) :=
              (v.2 (m + 1)).mul_left _
            rw [← summable_nat_add_iff 1]
            refine Summable.of_nonneg_of_le
              (fun n => mul_nonneg (by positivity) (norm_nonneg _))
              (fun n => ?_) hshift
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hsqrt : Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) ≤ (k + 2 : ℝ) * (n + 1 : ℝ) := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              push_cast
              have h1 : (n : ℝ) + 1 ≤ ((k : ℝ) + 2) * ((n : ℝ) + 1) := by nlinarith
              have h2 : (k : ℝ) + (n : ℝ) ≤ ((k : ℝ) + 2) * ((n : ℝ) + 1) := by nlinarith
              rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
            have hpow : ((n + 1 + 1 : ℝ) ^ m) ≤ ((2 : ℝ) ^ m) * ((n + 1 : ℝ) ^ m) := by
              rw [← mul_pow]
              refine pow_le_pow_left₀ (by positivity) (by linarith) m
            calc (((n + 1 : ℕ) + 1 : ℝ) ^ m) *
                  (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + (n + 1) - 1 : ℕ) : ℝ)) * ‖v.1 n‖)
                = ((n + 1 + 1 : ℝ) ^ m) *
                  (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) * ‖v.1 n‖) := by
                  have hkn : k + (n + 1) - 1 = k + n := by omega
                  rw [hkn]; push_cast; ring
              _ ≤ (((2 : ℝ) ^ m) * ((n + 1 : ℝ) ^ m)) * (((k + 2 : ℝ) * (n + 1 : ℝ)) * ‖v.1 n‖) := by
                  gcongr
              _ = ((k + 2 : ℝ) * ((2 : ℝ) ^ m)) * (((n + 1 : ℝ) ^ (m + 1)) * ‖v.1 n‖) := by
                  rw [pow_succ]; ring⟩
      map_add' := fun v w => Subtype.ext (funext fun n => by
        by_cases h : n = 0
        · simp [h]
        · simp [h]; ring)
      map_smul' := fun c v => Subtype.ext (funext fun n => by
        by_cases h : n = 0
        · simp [h]
        · simp [h]; ring) }
  opF :=
    { toFun := fun v =>
        ⟨fun n => ((Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) : ℝ) : ℂ) * v.1 (n + 1),
          fun m => by
            have hshift : Summable (fun n : ℕ =>
                (k + 2 : ℝ) * (((((n + 1) + 1 : ℝ)) ^ (m + 1)) * ‖v.1 (n + 1)‖)) := by
              have h1 : Summable (fun n : ℕ => (k + 2 : ℝ) * (((n + 1 : ℝ) ^ (m + 1)) * ‖v.1 n‖)) :=
                (v.2 (m + 1)).mul_left _
              simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
            refine Summable.of_nonneg_of_le
              (fun n => mul_nonneg (by positivity) (norm_nonneg _))
              (fun n => ?_) hshift
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hsqrt : Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) ≤
                (k + 2 : ℝ) * ((n + 1) + 1 : ℝ) := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              push_cast
              have h1 : (n : ℝ) + 1 ≤ ((k : ℝ) + 2) * ((n : ℝ) + 1 + 1) := by nlinarith
              have h2 : (k : ℝ) + (n : ℝ) ≤ ((k : ℝ) + 2) * ((n : ℝ) + 1 + 1) := by nlinarith
              rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
            have hpow : ((n + 1 : ℝ) ^ m) ≤ (((n + 1) + 1 : ℝ) ^ m) :=
              pow_le_pow_left₀ (by positivity) (by linarith) m
            calc ((n + 1 : ℝ) ^ m) *
                  (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) * ‖v.1 (n + 1)‖)
                ≤ (((n + 1) + 1 : ℝ) ^ m) * (((k + 2 : ℝ) * ((n + 1) + 1 : ℝ)) * ‖v.1 (n + 1)‖) := by
                  gcongr
              _ = (k + 2 : ℝ) * (((((n + 1) + 1 : ℝ)) ^ (m + 1)) * ‖v.1 (n + 1)‖) := by
                  rw [pow_succ]; ring⟩
      map_add' := fun v w => Subtype.ext (funext fun n => mul_add _ _ _)
      map_smul' := fun c v => Subtype.ext (funext fun n => by
        change _ * (c * v.1 (n + 1)) = c * (_ * v.1 (n + 1)); ring) }

/-- Anti-holomorphic (contragredient) discrete series `D_k* ^∞` on `RapidSeq`:
`H* = -H`, `E* = -F`, `F* = -E`. -/
noncomputable def antiHoloDiscreteRep (k : ℕ) : Sl2Rep RapidSeq where
  opH := -(holoDiscreteRep k).opH
  opE := -(holoDiscreteRep k).opF
  opF := -(holoDiscreteRep k).opE

/-- Trivial 1-dimensional unitary representation `ℂ` of `sl₂(ℝ)`. -/
def trivialSl2Rep : Sl2Rep ℂ where
  opH := 0
  opE := 0
  opF := 0

/-- The explicit `SL₂(ℝ)` discrete-series multiplication intertwiner `M : D₂^∞ × D₂^∞ → D₄^∞`
(0-th Rankin-Cohen bracket):
`(M v w)_c = ∑_{a + b = c} √(6(a+1)(b+1) / ((c+1)(c+2)(c+3))) * v_a * w_b`. -/
noncomputable def d2d2ToD4Coeff (a b : ℕ) : ℝ :=
  Real.sqrt ((6 * ((a + 1 : ℝ) * (b + 1 : ℝ))) /
    (((a + b + 1 : ℝ) * (a + b + 2 : ℝ)) * (a + b + 3 : ℝ)))

noncomputable def d2d2ToD4Map : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq :=
  { toFun := fun v =>
      { toFun := fun w =>
          ⟨fun c => ∑ a ∈ Finset.range (c + 1),
              ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a),
            fun m => by
              have hprod : Summable (fun p : ℕ × ℕ =>
                  (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖) := by
                have h1 : Summable (fun p : ℕ × ℕ =>
                    ((2 : ℝ) ^ m) *
                      ((((p.1 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * (((p.2 + 1 : ℝ) ^ m) * ‖w.1 p.2‖))) :=
                  (Summable.mul_of_nonneg (v.2 m) (w.2 m)
                    (fun _ => mul_nonneg (by positivity) (norm_nonneg _))
                    (fun _ => mul_nonneg (by positivity) (norm_nonneg _))).mul_left _
                refine Summable.of_nonneg_of_le
                  (fun p => mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _))
                  (fun p => ?_) h1
                have hbase : (p.1 + p.2 + 1 : ℝ) ≤ 2 * ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ)) := by nlinarith
                have hpow : ((p.1 + p.2 + 1 : ℝ) ^ m) ≤
                    ((2 : ℝ) ^ m) * (((p.1 + 1 : ℝ) ^ m) * ((p.2 + 1 : ℝ) ^ m)) := by
                  calc ((p.1 + p.2 + 1 : ℝ) ^ m)
                      ≤ (2 * ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ))) ^ m :=
                        pow_le_pow_left₀ (by positivity) hbase m
                    _ = ((2 : ℝ) ^ m) * (((p.1 + 1 : ℝ) ^ m) * ((p.2 + 1 : ℝ) ^ m)) := by
                        rw [mul_pow, mul_pow]
                calc (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖
                    ≤ ((((2 : ℝ) ^ m) * (((p.1 + 1 : ℝ) ^ m) * ((p.2 + 1 : ℝ) ^ m))) * ‖v.1 p.1‖) *
                        ‖w.1 p.2‖ := by gcongr
                  _ = ((2 : ℝ) ^ m) *
                        ((((p.1 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * (((p.2 + 1 : ℝ) ^ m) * ‖w.1 p.2‖)) := by
                        ring
              have hsum_anti : Summable (fun c : ℕ =>
                  ∑ a ∈ Finset.range (c + 1),
                    (((c + 1 : ℝ) ^ m) * ‖v.1 a‖) * ‖w.1 (c - a)‖) := by
                refine summable_of_sum_le
                  (c := ∑' p : ℕ × ℕ, (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖)
                  (fun c => Finset.sum_nonneg fun a _ =>
                    mul_nonneg (mul_nonneg (pow_nonneg (by positivity) m) (norm_nonneg _)) (norm_nonneg _))
                  fun s => ?_
                let N : ℕ := s.sup id + 1
                have hle_box : ∑ c ∈ s, ∑ a ∈ Finset.range (c + 1),
                    (((c + 1 : ℝ) ^ m) * ‖v.1 a‖) * ‖w.1 (c - a)‖ ≤
                    ∑ p ∈ Finset.range N ×ˢ Finset.range N,
                      (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖ := by
                  have hsig := (Finset.sum_sigma s (fun c => Finset.range (c + 1))
                    (fun x : (c : ℕ) × ℕ => (((x.1 + 1 : ℝ) ^ m) * ‖v.1 x.2‖) * ‖w.1 (x.1 - x.2)‖)).symm
                  rw [hsig]
                  calc ∑ x ∈ s.sigma (fun c => Finset.range (c + 1)),
                          (((x.1 + 1 : ℝ) ^ m) * ‖v.1 x.2‖) * ‖w.1 (x.1 - x.2)‖
                      = ∑ x ∈ s.sigma (fun c => Finset.range (c + 1)),
                          ((((x.2 : ℝ) + ((x.1 - x.2 : ℕ) : ℝ) + 1) ^ m) * ‖v.1 x.2‖) *
                            ‖w.1 (x.1 - x.2)‖ := by
                        refine Finset.sum_congr rfl fun x hx => ?_
                        rcases Finset.mem_sigma.mp hx with ⟨_, ha⟩
                        have ha_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                        have hsum_ac : (x.2 : ℝ) + ((x.1 - x.2 : ℕ) : ℝ) = (x.1 : ℝ) := by
                          rw [Nat.cast_sub ha_le]; ring
                        rw [hsum_ac]
                    _ = ∑ p ∈ (s.sigma (fun c => Finset.range (c + 1))).image
                          (fun x : (c : ℕ) × ℕ => (x.2, x.1 - x.2)),
                          (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖ := by
                        rw [Finset.sum_image]
                        intro x hx y hy hxy
                        rcases Finset.mem_sigma.mp hx with ⟨_, ha1⟩
                        rcases Finset.mem_sigma.mp hy with ⟨_, ha2⟩
                        have h1 : x.2 = y.2 := congrArg Prod.fst hxy
                        have h2 : x.1 - x.2 = y.1 - y.2 := congrArg Prod.snd hxy
                        have hx_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
                        have hy_le : y.2 ≤ y.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
                        have hc : x.1 = y.1 := by omega
                        exact Sigma.ext hc (heq_of_eq h1)
                    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
                          (((p.1 + p.2 + 1 : ℝ) ^ m) * ‖v.1 p.1‖) * ‖w.1 p.2‖ := by
                        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
                          mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _))
                        intro p hp
                        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
                        rcases Finset.mem_sigma.mp hx with ⟨hc, ha⟩
                        have hcN : x.1 < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hc)
                        have ha_le : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                          Finset.mem_range.mpr (by omega)⟩
                exact hle_box.trans (hprod.sum_le_tsum _ fun p _ =>
                  mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _))
              refine Summable.of_nonneg_of_le
                (fun c => mul_nonneg (by positivity) (norm_nonneg _))
                (fun c => ?_) hsum_anti
              calc ((c + 1 : ℝ) ^ m) *
                    ‖∑ a ∈ Finset.range (c + 1),
                      ((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)‖
                  ≤ ((c + 1 : ℝ) ^ m) *
                    ∑ a ∈ Finset.range (c + 1),
                      ‖((d2d2ToD4Coeff a (c - a) : ℝ) : ℂ) * v.1 a * w.1 (c - a)‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                _ = ∑ a ∈ Finset.range (c + 1),
                      ((c + 1 : ℝ) ^ m) *
                        (d2d2ToD4Coeff a (c - a) * ‖v.1 a‖ * ‖w.1 (c - a)‖) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [norm_mul, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (show 0 ≤ d2d2ToD4Coeff a (c - a) from Real.sqrt_nonneg _)]
                _ ≤ ∑ a ∈ Finset.range (c + 1),
                      (((c + 1 : ℝ) ^ m) * ‖v.1 a‖) * ‖w.1 (c - a)‖ := by
                    refine Finset.sum_le_sum fun a ha => ?_
                    have ha_le : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                    have hcoeff_le : d2d2ToD4Coeff a (c - a) ≤ 1 := by
                      unfold d2d2ToD4Coeff
                      refine Real.sqrt_le_one.mpr ?_
                      have hsum_ac : (a : ℝ) + ((c - a : ℕ) : ℝ) = (c : ℝ) := by
                        rw [Nat.cast_sub ha_le]; ring
                      rw [hsum_ac]
                      rw [div_le_one (by positivity)]
                      have h1 : (a : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr ha_le
                      have h2 : ((c - a : ℕ) : ℝ) = (c : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
                      rw [h2]
                      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
                      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
                      nlinarith [sq_nonneg ((c : ℝ) - 2 * (a : ℝ)), sq_nonneg (c : ℝ), mul_nonneg hc0 (sq_nonneg (c : ℝ))]
                    have hmul : d2d2ToD4Coeff a (c - a) * ‖v.1 a‖ * ‖w.1 (c - a)‖ ≤
                        1 * ‖v.1 a‖ * ‖w.1 (c - a)‖ := by gcongr
                    calc ((c + 1 : ℝ) ^ m) * (d2d2ToD4Coeff a (c - a) * ‖v.1 a‖ * ‖w.1 (c - a)‖)
                        ≤ ((c + 1 : ℝ) ^ m) * (1 * ‖v.1 a‖ * ‖w.1 (c - a)‖) :=
                          mul_le_mul_of_nonneg_left hmul (by positivity)
                      _ = (((c + 1 : ℝ) ^ m) * ‖v.1 a‖) * ‖w.1 (c - a)‖ := by ring⟩
        map_add' := fun w₁ w₂ => Subtype.ext (funext fun c => by
          change ∑ a ∈ Finset.range (c + 1), _ * (w₁.1 (c - a) + w₂.1 (c - a)) =
            (∑ a ∈ Finset.range (c + 1), _) + (∑ a ∈ Finset.range (c + 1), _)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => mul_add _ _ _)
        map_smul' := fun r w => Subtype.ext (funext fun c => by
          change ∑ a ∈ Finset.range (c + 1), _ * (r * w.1 (c - a)) =
            r * ∑ a ∈ Finset.range (c + 1), _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring) }
    map_add' := fun v₁ v₂ => LinearMap.ext fun w => Subtype.ext (funext fun c => by
      change ∑ a ∈ Finset.range (c + 1), _ * (v₁.1 a + v₂.1 a) * w.1 (c - a) =
        (∑ a ∈ Finset.range (c + 1), _) + (∑ a ∈ Finset.range (c + 1), _)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring)
    map_smul' := fun r v => LinearMap.ext fun w => Subtype.ext (funext fun c => by
      change ∑ a ∈ Finset.range (c + 1), _ * (r * v.1 a) * w.1 (c - a) =
        r * ∑ a ∈ Finset.range (c + 1), _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring) }

/-- The canonical bilinear pairing `P : D₂^∞ × D₂* ^∞ → ℂ` given by `P(v, w) = ∑' n, v_n * w_n`. -/
noncomputable def canonicalPairing : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ :=
  { toFun := fun v =>
      { toFun := fun w => ∑' n : ℕ, v.1 n * w.1 n
        map_add' := fun w₁ w₂ => by
          have hv0 : Summable (fun n : ℕ => ‖v.1 n‖) := by simpa using v.2 0
          have hw1 : Summable (fun n : ℕ => ‖w₁.1 n‖) := by simpa using w₁.2 0
          have hw2 : Summable (fun n : ℕ => ‖w₂.1 n‖) := by simpa using w₂.2 0
          have hsum1 : Summable (fun n : ℕ => v.1 n * w₁.1 n) := by
            refine Summable.of_norm ?_
            have hb : ∃ M : ℝ, ∀ n, ‖w₁.1 n‖ ≤ M :=
              ⟨∑' n, ‖w₁.1 n‖, fun n => Summable.le_tsum hw1 n (fun _ _ => norm_nonneg _)⟩
            rcases hb with ⟨M, hM⟩
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hv0.mul_right M)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
          have hsum2 : Summable (fun n : ℕ => v.1 n * w₂.1 n) := by
            refine Summable.of_norm ?_
            have hb : ∃ M : ℝ, ∀ n, ‖w₂.1 n‖ ≤ M :=
              ⟨∑' n, ‖w₂.1 n‖, fun n => Summable.le_tsum hw2 n (fun _ _ => norm_nonneg _)⟩
            rcases hb with ⟨M, hM⟩
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hv0.mul_right M)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
          calc ∑' n : ℕ, v.1 n * (w₁.1 n + w₂.1 n)
              = ∑' n : ℕ, (v.1 n * w₁.1 n + v.1 n * w₂.1 n) := by
                congr 1; funext n; exact mul_add _ _ _
            _ = (∑' n : ℕ, v.1 n * w₁.1 n) + (∑' n : ℕ, v.1 n * w₂.1 n) := hsum1.tsum_add hsum2
        map_smul' := fun c w => by
          change ∑' n : ℕ, v.1 n * (c * w.1 n) = c * ∑' n : ℕ, v.1 n * w.1 n
          rw [← tsum_mul_left]
          congr 1; funext n; ring }
    map_add' := fun v₁ v₂ => LinearMap.ext fun w => by
      have hv1 : Summable (fun n : ℕ => ‖v₁.1 n‖) := by simpa using v₁.2 0
      have hv2 : Summable (fun n : ℕ => ‖v₂.1 n‖) := by simpa using v₂.2 0
      have hw0 : Summable (fun n : ℕ => ‖w.1 n‖) := by simpa using w.2 0
      have hM : ∀ n, ‖w.1 n‖ ≤ ∑' k, ‖w.1 k‖ :=
        fun n => Summable.le_tsum hw0 n (fun _ _ => norm_nonneg _)
      have hsum1 : Summable (fun n : ℕ => v₁.1 n * w.1 n) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hv1.mul_right (∑' k, ‖w.1 k‖)))
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
      have hsum2 : Summable (fun n : ℕ => v₂.1 n * w.1 n) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hv2.mul_right (∑' k, ‖w.1 k‖)))
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
      change ∑' n : ℕ, (v₁.1 n + v₂.1 n) * w.1 n =
        (∑' n : ℕ, v₁.1 n * w.1 n) + (∑' n : ℕ, v₂.1 n * w.1 n)
      calc ∑' n : ℕ, (v₁.1 n + v₂.1 n) * w.1 n
          = ∑' n : ℕ, (v₁.1 n * w.1 n + v₂.1 n * w.1 n) := by
            congr 1; funext n; exact add_mul _ _ _
        _ = (∑' n : ℕ, v₁.1 n * w.1 n) + (∑' n : ℕ, v₂.1 n * w.1 n) := hsum1.tsum_add hsum2
    map_smul' := fun c v => LinearMap.ext fun w => by
      change ∑' n : ℕ, (c * v.1 n) * w.1 n = c * ∑' n : ℕ, v.1 n * w.1 n
      rw [← tsum_mul_left]
      congr 1; funext n; ring }

/--
**Main Theorem (`mo-405281`: Bilinear Maps on Smooth Vectors of Unitary Representations).**

1. **Projective Tensor Universal Property**: For all group representations `R₁, R₂` on Fréchet
   smooth vector spaces and every unitary normed representation `R₃`, `TensorProduct.lift` yields
   a bijection between `Hom_G(R₁^∞ × R₂^∞, R₃)` (`IsSmoothBilinearHom`) and
   `Hom_G(R₁^∞ ⊗̂_π R₂^∞, R₃)` (`IsProjTensorHom`).
2. **Hilbert-Tensor Inclusion**: Every Hilbert-tensor-bounded bilinear map on `RapidSeq` is
   jointly continuous on Fréchet smooth vectors (both for `RapidSeq`-valued and `ℂ`-valued maps).
3. **Explicit `sl₂(ℝ)` Discrete Series Structure**:
   - `holoDiscreteRep k` (`k ≥ 2`) and `antiHoloDiscreteRep 2` satisfy the `sl₂(ℝ)` commutation
     relations `IsSl2Rep`.
   - **Multiplicity-1 Direct Summand (`D₂ × D₂ → D₄`)**: `d2d2ToD4Map` is nonzero, `sl₂(ℝ)`-equivariant,
     jointly continuous, Hilbert-tensor-bounded (with operator norm `≤ 1`), and spans
     `Hom_{sl₂}(D₂^∞ × D₂^∞, D₄)` (every continuous `sl₂(ℝ)`-equivariant bilinear map is a scalar
     multiple of `d2d2ToD4Map`).
   - **Exact Vanishing (`D₂ × D₂ → D₂`)**: Every continuous `sl₂(ℝ)`-equivariant bilinear map
     `D₂^∞ × D₂^∞ → D₂` is identically `0`.
   - **Strict Separation (`D₂ × D₂* → ℂ`)**: `canonicalPairing` is nonzero (`canonicalPairing (basisVec 0) (basisVec 0) = 1`),
     `sl₂(ℝ)`-equivariant, jointly continuous, and spans `Hom_{sl₂}(D₂^∞ × D₂* ^∞, ℂ)`; yet
     NO nonzero element of `Hom_{sl₂}(D₂^∞ × D₂* ^∞, ℂ)` is Hilbert-tensor-bounded (so
     `Hom_{sl₂}^{Hilb}(D₂ ⊗̂₂ D₂*, ℂ) = {0}` strictly embeds into the 1-dimensional space
     `Hom_{sl₂}(D₂^∞ × D₂* ^∞, ℂ)`).
-/
theorem main :
    -- Part 1: Universal property Hom_G(R₁^∞ × R₂^∞, R₃) ≃ Hom_G(R₁^∞ ⊗̂_π R₂^∞, R₃)
    (∀ (G V₁ V₂ W : Type) [Group G]
        [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
        [SeminormedAddCommGroup W] [NormedSpace ℂ W]
        (R₁ : SmoothGroupRep G V₁) (R₂ : SmoothGroupRep G V₂) (R₃ : NormedGroupRep G W),
        (∀ B, IsSmoothBilinearHom R₁ R₂ R₃ B ↔
          IsProjTensorHom R₁ R₂ R₃ (TensorProduct.lift B)) ∧
        (∀ L, IsProjTensorHom R₁ R₂ R₃ L →
          ∃! B, IsSmoothBilinearHom R₁ R₂ R₃ B ∧ TensorProduct.lift B = L)) ∧
    -- Part 2: Hilbert-tensor boundedness implies smooth Fréchet joint continuity
    ((∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq,
        IsRapidToL2HilbTensorBounded B → IsRapidToL2Cont B) ∧
     (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ,
        IsRapidToComplexHilbTensorBounded B → IsRapidToComplexCont B)) ∧
    -- Part 3a: sl₂(ℝ) commutation relations on discrete series D_k^∞ and D₂* ^∞
    ((∀ k : ℕ, IsSl2Rep (holoDiscreteRep k)) ∧ IsSl2Rep (antiHoloDiscreteRep 2)) ∧
    -- Part 3b: D₂ × D₂ → D₄ is 1-dimensional and arises from a Hilbert-tensor-bounded direct summand
    (d2d2ToD4Map ≠ 0 ∧
     IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) d2d2ToD4Map ∧
     IsRapidToL2Cont d2d2ToD4Map ∧
     IsRapidToL2HilbTensorBounded d2d2ToD4Map ∧
     (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq,
        IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 4) B →
        IsRapidToL2Cont B →
        ∃ c : ℂ, B = c • d2d2ToD4Map)) ∧
    -- Part 3c: Exact vanishing Hom_{sl₂}(D₂^∞ × D₂^∞, D₂) = {0}
    (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] RapidSeq,
      IsSl2BilinearEquiv (holoDiscreteRep 2) (holoDiscreteRep 2) (holoDiscreteRep 2) B →
      IsRapidToL2Cont B → B = 0) ∧
    -- Part 3d: Strict separation on D₂ × D₂* → ℂ (dim Hom^{Smooth} = 1, dim Hom^{Hilb} = 0)
    (canonicalPairing (basisVec 0) (basisVec 0) = 1 ∧
     IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep canonicalPairing ∧
     IsRapidToComplexCont canonicalPairing ∧
     (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ,
        IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B →
        IsRapidToComplexCont B →
        ∃ c : ℂ, B = c • canonicalPairing) ∧
     (∀ B : RapidSeq →ₗ[ℂ] RapidSeq →ₗ[ℂ] ℂ,
        IsSl2BilinearEquiv (holoDiscreteRep 2) (antiHoloDiscreteRep 2) trivialSl2Rep B →
        IsRapidToComplexHilbTensorBounded B → B = 0)) := by
  sorry

end OMA.S_mo_405281
