import Mathlib

/-!
# What is the suitable tensor product for Holder spaces (surjectivity for little Hölder exponents between zero and one on bounded open domains)

Source: https://mathoverflow.net/questions/328252 (Liding Yao, 17 April 2019)
Credit: @sobrien032

The conjecture addressed here is the one in the question body:
"For Holder spaces I believe we have $c^\alpha(\bar X\times\bar Y)=c^\alpha(\bar X)\hat\otimes_\varepsilon c^\alpha(\bar Y)$."

Scope: narrower than the question. main states only that every joint real-valued little Hölder function is represented by the natural injective-tensor completion map for each 0 < α < 1 and each pair of nonempty bounded open Euclidean domains of positive dimension. The reverse inclusion, other exponents and domains, and both questions about weak completion are outside the statement.

`main` states the surjectivity asserted by the displayed little Hölder identification in this range.

Conventions:
* `Euclidean m` is ordinary Euclidean space of dimension `m`. The function domains are the
  subtypes of the closures of the open sets. Boundedness makes each closure compact.
* For a positive exponent below one, `Little α f` is the vanishing small-scale isotropic
  Hölder modulus, with no boundary condition. On these compact sets this entails boundedness
  and a finite global Hölder seminorm. The product max metric is equivalent to the Euclidean
  product metric and defines the same regularity.
* `LittleSpace α X` is the real vector space of such functions on `X`. The norm used for
  the dual unit ball is the maximum of the uniform norm and the Hölder seminorm. This is
  equivalent to the sum norm, inducing the same tensor completion and function image.
* `DualUnit l` tests contractivity by all simultaneous upper bounds `C` on those two
  quantities. `EpsBound B z` is the upper-bound test for the question's injective norm,
  namely the supremum over the two continuous dual unit balls of the absolute value
  of the pairing. `TensorPair` extends multiplication of the two scalar evaluations
  from elementary tensors by linearity.
* `InInjectiveCompletion α F` means a Cauchy sequence for that norm has pointwise evaluation
  limit `F`. Every element of the norm completion has a Cauchy-sequence representative.
  Point evaluations are contractive, so the tensor evaluations extend to the completion,
  and their limits give exactly its image under the natural function map. An elementary
  tensor of functions is sent to their pointwise product on the two respective coordinates.
* The question ends by asking for a direct characterization of a weak completion and a
  general framework. Those requests are separate from the specific conjectured identity
  studied here and propose no characterization to formalize.
-/

namespace OMA.S_mo_328252

open Filter
open scoped TensorProduct Topology

abbrev Euclidean (m : ℕ) := EuclideanSpace ℝ (Fin m)

def Little {X : Type*} [MetricSpace X] (α : NNReal) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, dist x y < δ → |f x - f y| ≤ ε * dist x y ^ (α : ℝ)

def littleSubmodule (α : NNReal) (X : Type*) [MetricSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {f | Little α f}
  zero_mem' := by
    intro ε hε
    refine ⟨1, one_pos, fun x y _ => ?_⟩
    simp only [Pi.zero_apply, sub_self, abs_zero]
    positivity
  add_mem' := by
    intro f g hf hg ε hε
    obtain ⟨δf, hδf, hfb⟩ := hf (ε / 2) (by linarith)
    obtain ⟨δg, hδg, hgb⟩ := hg (ε / 2) (by linarith)
    refine ⟨min δf δg, lt_min hδf hδg, fun x y hxy => ?_⟩
    change |f x + g x - (f y + g y)| ≤ _
    have h := add_le_add (hfb x y (lt_of_lt_of_le hxy (min_le_left ..)))
      (hgb x y (lt_of_lt_of_le hxy (min_le_right ..)))
    calc
      _ = |(f x - f y) + (g x - g y)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (h.trans_eq (by ring))
  smul_mem' := by
    intro r f hf ε hε
    have hp : 0 < |r| + 1 := by positivity
    obtain ⟨δ, hδ, hb⟩ := hf (ε / (|r| + 1)) (div_pos hε hp)
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    change |r * f x - r * f y| ≤ _
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ |r| * (ε / (|r| + 1) * dist x y ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb x y hxy) (abs_nonneg _)
      _ ≤ (|r| + 1) * (ε / (|r| + 1) * dist x y ^ (α : ℝ)) := by
        gcongr
        linarith
      _ = _ := by field_simp

abbrev LittleSpace (α : NNReal) (X : Type*) [MetricSpace X] := ↥(littleSubmodule α X)

abbrev AlgebraicTensor (α : NNReal) (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  LittleSpace α X ⊗[ℝ] LittleSpace α Y

def DualUnit {α : NNReal} {X : Type*} [MetricSpace X] (l : LittleSpace α X →ₗ[ℝ] ℝ) :
    Prop :=
  ∀ (f : LittleSpace α X) (C : NNReal), HolderWith C α f.1 →
    (∀ x, |f.1 x| ≤ C) → |l f| ≤ C

noncomputable def TensorPair {α : NNReal} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (l : LittleSpace α X →ₗ[ℝ] ℝ) (m : LittleSpace α Y →ₗ[ℝ] ℝ) :
    AlgebraicTensor α X Y →ₗ[ℝ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂' ℝ ℝ (fun f g => l f * m g)
    (by intros; simp [add_mul]) (by intros; simp [smul_eq_mul, mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [smul_eq_mul]; ring))

def evalAt {α : NNReal} {X : Type*} [MetricSpace X] (x : X) : LittleSpace α X →ₗ[ℝ] ℝ where
  toFun f := f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def EpsBound {α : NNReal} {X Y : Type*} [MetricSpace X] [MetricSpace Y] (B : ℝ)
    (z : AlgebraicTensor α X Y) : Prop :=
  ∀ l m, DualUnit l → DualUnit m → |TensorPair l m z| ≤ B

def EpsCauchy {α : NNReal} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (z : ℕ → AlgebraicTensor α X Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, EpsBound ε (z n - z m)

def InInjectiveCompletion {X Y : Type*} [MetricSpace X] [MetricSpace Y] (α : NNReal)
    (F : X × Y → ℝ) : Prop :=
  ∃ z : ℕ → AlgebraicTensor α X Y, EpsCauchy z ∧
    ∀ x y, Tendsto (fun k => TensorPair (evalAt x) (evalAt y) (z k)) atTop (𝓝 (F (x, y)))

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (X : Set (Euclidean m)) (Y : Set (Euclidean n)),
      IsOpen X → IsOpen Y → X.Nonempty → Y.Nonempty →
      Bornology.IsBounded X → Bornology.IsBounded Y →
      ∀ (α : NNReal), 0 < α → α < 1 →
        ∀ F : (closure X) × (closure Y) → ℝ, Little α F → InInjectiveCompletion α F := by
  sorry

end OMA.S_mo_328252
