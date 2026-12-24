import Mathlib

/-!
# Smoothness of solution map for PDE

Source: https://mathoverflow.net/questions/357839

Suppose an order-`N` nonlinear differential operator `P : C∞ → C∞` extends smoothly
from `C^{k,α}` to `C^{k-N,α}` for every `k ≥ N`. Suppose it has a two-sided inverse
`Q : C∞ → C∞` that, for a fixed natural number `m`, has a unique continuous extension
from `C^{k,α}` to `C^{k+m,α}` for every `k ≥ 0`. Must each of these extensions be smooth?

The domain in the question is unspecified. The statement below uses nonempty compact
Euclidean domains with unique derivatives. The dimension and order can be zero. A
Hölder space is represented by a real Banach space whose elements correspond linearly
and bijectively to the Hölder functions. Its norm is the maximum of the derivative
sup norms and the last derivative's Hölder seminorm, an equivalent standard norm.
-/

namespace OMA.S_mo_357839

open scoped ContDiff NNReal

abbrev Coord (d : ℕ) := Fin d → ℝ

noncomputable def extendByZero {d : ℕ} {K : Set (Coord d)} (f : K → ℝ) :
    Coord d → ℝ := by
  classical
  exact fun x => if hx : x ∈ K then f ⟨x, hx⟩ else 0

noncomputable def derivative {d : ℕ} {K : Set (Coord d)} (j : ℕ) (f : K → ℝ) (x : K) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => Coord d) ℝ :=
  iteratedFDerivWithin ℝ j (extendByZero f) K x

def SmoothFunctions {d : ℕ} (K : Set (Coord d)) :=
  {f : K → ℝ // ContDiffOn ℝ ∞ (extendByZero f) K}

def IsHolder {d : ℕ} {K : Set (Coord d)} (k : ℕ) (α : ℝ≥0) (f : K → ℝ) : Prop :=
  ContDiffOn ℝ k (extendByZero f) K ∧ MemHolder α (derivative k f)

structure HolderSpace {d : ℕ} (K : Set (Coord d)) (k : ℕ) (α : ℝ≥0) where
  carrier : Type
  [addGroup : NormedAddCommGroup carrier]
  [scalar : NormedSpace ℝ carrier]
  [complete : CompleteSpace carrier]
  values : carrier →ₗ[ℝ] (K → ℝ)
  values_injective : Function.Injective values
  values_range : ∀ f, f ∈ Set.range values ↔ IsHolder k α f
  norm_le_iff : ∀ (u : carrier) (C : ℝ≥0), ‖u‖ ≤ (C : ℝ) ↔
    (∀ j ≤ k, ∀ x : K, ‖derivative j (values u) x‖ ≤ (C : ℝ)) ∧
    HolderWith C α (derivative k (values u))

instance {d : ℕ} {K : Set (Coord d)} {k : ℕ} {α : ℝ≥0} (S : HolderSpace K k α) :
    NormedAddCommGroup S.carrier := S.addGroup

instance {d : ℕ} {K : Set (Coord d)} {k : ℕ} {α : ℝ≥0} (S : HolderSpace K k α) :
    NormedSpace ℝ S.carrier := S.scalar

instance {d : ℕ} {K : Set (Coord d)} {k : ℕ} {α : ℝ≥0} (S : HolderSpace K k α) :
    CompleteSpace S.carrier := S.complete

abbrev Jets (d N : ℕ) :=
  (j : Fin (N + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => Coord d) ℝ

def HasOrderAtMost {d : ℕ} {K : Set (Coord d)} (N : ℕ)
    (P : SmoothFunctions K → SmoothFunctions K) : Prop :=
  ∃ F : Coord d × Jets d N → ℝ, ContDiffOn ℝ ∞ F (K ×ˢ Set.univ) ∧
    ∀ (u : SmoothFunctions K) (x : K), (P u).val x = F (x, fun j => derivative j u.val x)

def Extends {d : ℕ} {K : Set (Coord d)} {α : ℝ≥0} {a b : ℕ}
    {A : HolderSpace K a α} {B : HolderSpace K b α}
    (ia : SmoothFunctions K → A.carrier) (ib : SmoothFunctions K → B.carrier)
    (F : SmoothFunctions K → SmoothFunctions K) (G : A.carrier → B.carrier) : Prop :=
  ∀ u, G (ia u) = ib (F u)

theorem main :
    ∀ (d : ℕ) (K : Set (Coord d)), IsCompact K → K.Nonempty → UniqueDiffOn ℝ K →
    ∀ (N m : ℕ) (α : ℝ≥0), 0 < α → α ≤ 1 →
    ∀ (S : (k : ℕ) → HolderSpace K k α)
      (i : (k : ℕ) → SmoothFunctions K → (S k).carrier),
    (∀ k u, (S k).values (i k u) = u.val) →
    ∀ (P Q : SmoothFunctions K → SmoothFunctions K),
    HasOrderAtMost N P → (∀ j < N, ¬ HasOrderAtMost j P) →
    Function.LeftInverse Q P → Function.RightInverse Q P →
    (∀ k, N ≤ k → ∃ Pk : (S k).carrier → (S (k - N)).carrier,
      Extends (i k) (i (k - N)) P Pk ∧ ContDiff ℝ ∞ Pk) →
    (∀ k, ∃! Qk : (S k).carrier → (S (k + m)).carrier,
      Extends (i k) (i (k + m)) Q Qk ∧ Continuous Qk) →
    ∀ k (Qk : (S k).carrier → (S (k + m)).carrier),
      Extends (i k) (i (k + m)) Q Qk → Continuous Qk → ContDiff ℝ ∞ Qk := by
  sorry

end OMA.S_mo_357839
