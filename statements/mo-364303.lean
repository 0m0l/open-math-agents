import Mathlib

/-!
# Invertible bimodule for hereditary algebras

Source: https://mathoverflow.net/questions/364303

Let `A = kQ` be the path algebra over a field `k` of a finite acyclic quiver `Q`,
and let `Aᵉ = A ⊗_k Aᵐᵒᵖ` be its enveloping algebra. The question asks: when is
the Auslander–Reiten translate `τ_{Aᵉ}(A) = D Tr_{Aᵉ}(A)` isomorphic to `A` both
as a left `A`-module and as a right `A`-module?

We formalize:
* Finite acyclic quivers using Mathlib's `Quiver` and `Quiver.Path` (finite vertex
  type, finite arrow sets, and no closed paths of positive length).
* The path algebra `PathAlgebra k V` on `QPath V = Σ u v, Quiver.Path u v` with
  path concatenation multiplication, its enveloping algebra
  `EnvelopingAlgebra k V = A ⊗[k] Aᵐᵒᵖ`, and the regular `Aᵉ`-module structure on `A`.
* Minimal projective presentations `P₁ → P₀ → M → 0` (exact with projective `P₀, P₁`
  and superfluous kernels), the transpose `Tr = coker(f* : Hom(P₀, R) → Hom(P₁, R))`,
  and the Auslander–Reiten translate `τ = D Tr = Hom_k(Tr, k)` as a left `R`-module,
  together with its restricted left `A`-module and right `A`-module (left `Aᵐᵒᵖ`-module)
  structures.
* The exact classification: `τ_{Aᵉ}(A) ≅ A` as a left and right `A`-module if and only
  if every weakly connected component of `Q` is isomorphic as a quiver to either the
  3-vertex sink quiver `0 → 1 ← 2` (`ThreeSink`) or its opposite `0 ← 1 → 2`
  (`ThreeSource`). (In particular, for connected `Q`, the only two quivers are
  `0 → 1 ← 2` and `0 ← 1 → 2`.)
-/

namespace OMA.S_mo_364303

open scoped TensorProduct

/-- A quiver `V` is acyclic if it has no closed directed path of positive length. -/
def IsAcyclic (V : Type) [Quiver.{0} V] : Prop :=
  ∀ v : V, ∀ p : Quiver.Path v v, p.length = 0

/-- The type of all directed paths in a quiver `V`. -/
abbrev QPath (V : Type) [Quiver.{0} V] : Type :=
  Σ u v : V, Quiver.Path u v

/-- Concatenation of two paths when the target of the first equals the source of the second. -/
noncomputable def pathCompOption {V : Type} [Quiver.{0} V] :
    QPath V → QPath V → Option (QPath V)
  | ⟨u₁, v₁, p⟩, ⟨u₂, v₂, q⟩ =>
    open Classical in
    if h : v₁ = u₂ then
      some ⟨u₁, v₂, p.comp (h ▸ q)⟩
    else none

/-- The path algebra `kQ` as finitely supported `k`-linear combinations of paths in `V`. -/
structure PathAlgebra (k V : Type) [Field k] [Quiver.{0} V] : Type where
  toFinsupp : QPath V →₀ k

namespace PathAlgebra

variable {k V : Type} [Field k] [Quiver.{0} V]

/-- Product of two basis paths in `QPath V →₀ k`. -/
noncomputable def singleMul (p q : QPath V) (a b : k) : QPath V →₀ k :=
  match pathCompOption p q with
  | some r => Finsupp.single r (a * b)
  | none => 0

/-- Underlying path concatenation multiplication on `QPath V →₀ k`. -/
noncomputable def mulFinsupp (x y : QPath V →₀ k) : QPath V →₀ k :=
  x.sum fun p a => y.sum fun q b => singleMul p q a b

/-- Basis element of `PathAlgebra k V` corresponding to a path `p : Quiver.Path u v`. -/
noncomputable def ofPath {u v : V} (p : Quiver.Path u v) (c : k) : PathAlgebra k V :=
  ⟨Finsupp.single ⟨u, v, p⟩ c⟩

/-- Multiplicative identity `1 = ∑ v, e_v` on `QPath V →₀ k` for finite `V`. -/
noncomputable def oneFinsupp [Fintype V] : QPath V →₀ k :=
  ∑ v : V, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QPath V) (1 : k)

noncomputable instance : AddCommGroup (PathAlgebra k V) where
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  add_assoc x y z := congrArg PathAlgebra.mk (_root_.add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add x := by cases x; exact congrArg PathAlgebra.mk (_root_.zero_add _)
  add_zero x := by cases x; exact congrArg PathAlgebra.mk (_root_.add_zero _)
  nsmul n x := ⟨n • x.toFinsupp⟩
  nsmul_zero x := congrArg PathAlgebra.mk (zero_nsmul x.toFinsupp)
  nsmul_succ n x := congrArg PathAlgebra.mk (succ_nsmul x.toFinsupp n)
  neg x := ⟨-x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  zsmul_zero' x := congrArg PathAlgebra.mk (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := congrArg PathAlgebra.mk (by
    change ((n.succ : ℕ) : ℤ) • x.toFinsupp = (n : ℤ) • x.toFinsupp + x.toFinsupp
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg PathAlgebra.mk (by
    change (Int.negSucc n) • x.toFinsupp = -(((n + 1 : ℕ) : ℤ) • x.toFinsupp)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel x := congrArg PathAlgebra.mk (_root_.neg_add_cancel _)
  add_comm x y := congrArg PathAlgebra.mk (_root_.add_comm _ _)

noncomputable instance : Module k (PathAlgebra k V) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul x := by cases x; exact congrArg PathAlgebra.mk (_root_.one_smul k _)
  mul_smul c₁ c₂ x := congrArg PathAlgebra.mk (smul_smul c₁ c₂ x.toFinsupp).symm
  smul_zero c := congrArg PathAlgebra.mk (_root_.smul_zero c)
  smul_add c x y := congrArg PathAlgebra.mk (_root_.smul_add c x.toFinsupp y.toFinsupp)
  add_smul c₁ c₂ x := congrArg PathAlgebra.mk (_root_.add_smul c₁ c₂ x.toFinsupp)
  zero_smul x := congrArg PathAlgebra.mk (_root_.zero_smul k x.toFinsupp)

noncomputable instance [Fintype V] : Ring (PathAlgebra k V) where
  mul x y := ⟨mulFinsupp x.toFinsupp y.toFinsupp⟩
  one := ⟨oneFinsupp⟩
  left_distrib x y z := congrArg PathAlgebra.mk <| by
    change mulFinsupp x.toFinsupp (y.toFinsupp + z.toFinsupp) =
      mulFinsupp x.toFinsupp y.toFinsupp + mulFinsupp x.toFinsupp z.toFinsupp
    have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
      unfold singleMul; cases pathCompOption p q <;> simp
    have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
        singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
      fun p q a b₁ b₂ => by
        unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
    unfold mulFinsupp
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun p _ =>
      Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
  right_distrib x y z := congrArg PathAlgebra.mk <| by
    change mulFinsupp (x.toFinsupp + y.toFinsupp) z.toFinsupp =
      mulFinsupp x.toFinsupp z.toFinsupp + mulFinsupp y.toFinsupp z.toFinsupp
    have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
      unfold singleMul; cases pathCompOption p q <;> simp
    have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
        singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
      fun p q a₁ a₂ b => by
        unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
    unfold mulFinsupp
    rw [Finsupp.sum_add_index']
    · intro p
      unfold Finsupp.sum
      exact Finset.sum_eq_zero fun q _ => hzl p q _
    · intro p a₁ a₂
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
  zero_mul x := congrArg PathAlgebra.mk (by change mulFinsupp 0 x.toFinsupp = 0; simp [mulFinsupp])
  mul_zero x := congrArg PathAlgebra.mk (by change mulFinsupp x.toFinsupp 0 = 0; simp [mulFinsupp])
  mul_assoc x y z := congrArg PathAlgebra.mk <| by
    change mulFinsupp (mulFinsupp x.toFinsupp y.toFinsupp) z.toFinsupp =
      mulFinsupp x.toFinsupp (mulFinsupp y.toFinsupp z.toFinsupp)
    have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
      unfold singleMul; cases pathCompOption p q <;> simp
    have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
      unfold singleMul; cases pathCompOption p q <;> simp
    have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
        singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
      fun p q a₁ a₂ b => by
        unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
    have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
        singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
      fun p q a b₁ b₂ => by
        unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
    have hss : ∀ (p q : QPath V) (a b : k),
        mulFinsupp (Finsupp.single p a) (Finsupp.single q b) = singleMul p q a b := by
      intro p q a b
      unfold mulFinsupp
      rw [Finsupp.sum_single_index]
      · rw [Finsupp.sum_single_index]; exact hzr p q a
      · unfold Finsupp.sum; exact Finset.sum_eq_zero fun r _ => hzl p r _
    have hma : ∀ u v w : QPath V →₀ k, mulFinsupp u (v + w) = mulFinsupp u v + mulFinsupp u w := by
      intro u v w; unfold mulFinsupp; rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun p _ =>
        Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
    have ham : ∀ u v w : QPath V →₀ k, mulFinsupp (u + v) w = mulFinsupp u w + mulFinsupp v w := by
      intro u v w; unfold mulFinsupp; rw [Finsupp.sum_add_index']
      · intro p; unfold Finsupp.sum; exact Finset.sum_eq_zero fun q _ => hzl p q _
      · intro p a₁ a₂; rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
    have hmz : ∀ u : QPath V →₀ k, mulFinsupp u 0 = 0 := fun u => by simp [mulFinsupp]
    have hzm : ∀ u : QPath V →₀ k, mulFinsupp 0 u = 0 := fun u => by simp [mulFinsupp]
    generalize x.toFinsupp = fx
    generalize y.toFinsupp = fy
    generalize z.toFinsupp = fz
    induction fx using Finsupp.induction_linear with
    | zero => simp [hzm]
    | add x₁ x₂ h₁ h₂ => simp only [ham, h₁, h₂]
    | single p a =>
      induction fy using Finsupp.induction_linear with
      | zero => simp [hmz, hzm]
      | add y₁ y₂ h₁ h₂ => simp only [hma, ham, h₁, h₂]
      | single q b =>
        induction fz using Finsupp.induction_linear with
        | zero => simp [hmz]
        | add z₁ z₂ h₁ h₂ => simp only [hma, h₁, h₂]
        | single r c =>
          rcases p with ⟨u₁, v₁, p⟩
          rcases q with ⟨u₂, v₂, q⟩
          rcases r with ⟨u₃, v₃, r⟩
          rw [hss, hss]
          unfold singleMul pathCompOption
          classical
          by_cases h1 : v₁ = u₂ <;> by_cases h2 : v₂ = u₃
          · subst h1; subst h2
            simp only [↓reduceDIte, hss, singleMul, pathCompOption,
              Quiver.Path.comp_assoc, _root_.mul_assoc]
          · subst h1
            simp only [↓reduceDIte, h2, hss, singleMul, pathCompOption, hmz]
          · subst h2
            simp only [h1, ↓reduceDIte, hss, singleMul, pathCompOption, hzm]
          · simp only [h1, h2, ↓reduceDIte, hmz, hzm]
  one_mul x := by
    cases x with
    | mk fx =>
      refine congrArg PathAlgebra.mk ?_
      change mulFinsupp oneFinsupp fx = fx
      classical
      have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
          singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
        fun p q a₁ a₂ b => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
      have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
          singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
        fun p q a b₁ b₂ => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
      have hss : ∀ (p q : QPath V) (a b : k),
          mulFinsupp (Finsupp.single p a) (Finsupp.single q b) = singleMul p q a b := by
        intro p q a b; unfold mulFinsupp; rw [Finsupp.sum_single_index]
        · rw [Finsupp.sum_single_index]; exact hzr p q a
        · unfold Finsupp.sum; exact Finset.sum_eq_zero fun r _ => hzl p r _
      have hma : ∀ u v w : QPath V →₀ k, mulFinsupp u (v + w) = mulFinsupp u v + mulFinsupp u w := by
        intro u v w; unfold mulFinsupp; rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun p _ =>
          Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
      have ham : ∀ u v w : QPath V →₀ k, mulFinsupp (u + v) w = mulFinsupp u w + mulFinsupp v w := by
        intro u v w; unfold mulFinsupp; rw [Finsupp.sum_add_index']
        · intro p; unfold Finsupp.sum; exact Finset.sum_eq_zero fun q _ => hzl p q _
        · intro p a₁ a₂; rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
      induction fx using Finsupp.induction_linear with
      | zero => simp [mulFinsupp]
      | add x₁ x₂ h₁ h₂ => rw [hma, h₁, h₂]
      | single p a =>
        rcases p with ⟨u, v, p⟩
        unfold oneFinsupp
        have hsum : ∀ (s : Finset V),
            mulFinsupp (∑ w ∈ s, Finsupp.single (⟨w, w, Quiver.Path.nil⟩ : QPath V) (1 : k))
              (Finsupp.single ⟨u, v, p⟩ a) =
            ∑ w ∈ s, mulFinsupp (Finsupp.single (⟨w, w, Quiver.Path.nil⟩ : QPath V) (1 : k))
              (Finsupp.single ⟨u, v, p⟩ a) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mulFinsupp]
          | insert w s hw ih => rw [Finset.sum_insert hw, ham, ih, Finset.sum_insert hw]
        rw [hsum, Finset.sum_eq_single u]
        · rw [hss]; unfold singleMul pathCompOption; simp
        · intro w _ hwu; rw [hss]; unfold singleMul pathCompOption; simp [hwu]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
  mul_one x := by
    cases x with
    | mk fx =>
      refine congrArg PathAlgebra.mk ?_
      change mulFinsupp fx oneFinsupp = fx
      classical
      have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
          singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
        fun p q a₁ a₂ b => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
      have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
          singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
        fun p q a b₁ b₂ => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
      have hss : ∀ (p q : QPath V) (a b : k),
          mulFinsupp (Finsupp.single p a) (Finsupp.single q b) = singleMul p q a b := by
        intro p q a b; unfold mulFinsupp; rw [Finsupp.sum_single_index]
        · rw [Finsupp.sum_single_index]; exact hzr p q a
        · unfold Finsupp.sum; exact Finset.sum_eq_zero fun r _ => hzl p r _
      have hma : ∀ u v w : QPath V →₀ k, mulFinsupp u (v + w) = mulFinsupp u v + mulFinsupp u w := by
        intro u v w; unfold mulFinsupp; rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun p _ =>
          Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
      have ham : ∀ u v w : QPath V →₀ k, mulFinsupp (u + v) w = mulFinsupp u w + mulFinsupp v w := by
        intro u v w; unfold mulFinsupp; rw [Finsupp.sum_add_index']
        · intro p; unfold Finsupp.sum; exact Finset.sum_eq_zero fun q _ => hzl p q _
        · intro p a₁ a₂; rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
      induction fx using Finsupp.induction_linear with
      | zero => simp [mulFinsupp]
      | add x₁ x₂ h₁ h₂ => rw [ham, h₁, h₂]
      | single p a =>
        rcases p with ⟨u, v, p⟩
        unfold oneFinsupp
        have hsum : ∀ (s : Finset V),
            mulFinsupp (Finsupp.single ⟨u, v, p⟩ a)
              (∑ w ∈ s, Finsupp.single (⟨w, w, Quiver.Path.nil⟩ : QPath V) (1 : k)) =
            ∑ w ∈ s, mulFinsupp (Finsupp.single ⟨u, v, p⟩ a)
              (Finsupp.single (⟨w, w, Quiver.Path.nil⟩ : QPath V) (1 : k)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [mulFinsupp]
          | insert w s hw ih => rw [Finset.sum_insert hw, hma, ih, Finset.sum_insert hw]
        rw [hsum, Finset.sum_eq_single v]
        · rw [hss]; unfold singleMul pathCompOption; simp
        · intro w _ hwv; rw [hss]; unfold singleMul pathCompOption; simp [Ne.symm hwv]
        · intro hv; exact (hv (Finset.mem_univ v)).elim

noncomputable instance [Fintype V] : Algebra k (PathAlgebra k V) :=
  Algebra.ofModule
    (fun c x y => congrArg PathAlgebra.mk <| by
      change mulFinsupp (c • x.toFinsupp) y.toFinsupp = c • mulFinsupp x.toFinsupp y.toFinsupp
      have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
          singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
        fun p q a₁ a₂ b => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
      have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
          singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
        fun p q a b₁ b₂ => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
      have hss : ∀ (p q : QPath V) (a b : k),
          mulFinsupp (Finsupp.single p a) (Finsupp.single q b) = singleMul p q a b := by
        intro p q a b; unfold mulFinsupp; rw [Finsupp.sum_single_index]
        · rw [Finsupp.sum_single_index]; exact hzr p q a
        · unfold Finsupp.sum; exact Finset.sum_eq_zero fun r _ => hzl p r _
      have hma : ∀ u v w : QPath V →₀ k, mulFinsupp u (v + w) = mulFinsupp u v + mulFinsupp u w := by
        intro u v w; unfold mulFinsupp; rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun p _ =>
          Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
      have ham : ∀ u v w : QPath V →₀ k, mulFinsupp (u + v) w = mulFinsupp u w + mulFinsupp v w := by
        intro u v w; unfold mulFinsupp; rw [Finsupp.sum_add_index']
        · intro p; unfold Finsupp.sum; exact Finset.sum_eq_zero fun q _ => hzl p q _
        · intro p a₁ a₂; rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
      generalize x.toFinsupp = fx
      generalize y.toFinsupp = fy
      induction fx using Finsupp.induction_linear with
      | zero => simp [mulFinsupp]
      | add x₁ x₂ h₁ h₂ => rw [smul_add, ham, ham, smul_add, h₁, h₂]
      | single p a =>
        induction fy using Finsupp.induction_linear with
        | zero => simp [mulFinsupp]
        | add y₁ y₂ h₁ h₂ => rw [hma, hma, smul_add, h₁, h₂]
        | single q b =>
          rw [Finsupp.smul_single, hss, hss]
          unfold singleMul
          cases pathCompOption p q with
          | none => simp
          | some r => dsimp; rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_assoc])
    (fun c x y => congrArg PathAlgebra.mk <| by
      change mulFinsupp x.toFinsupp (c • y.toFinsupp) = c • mulFinsupp x.toFinsupp y.toFinsupp
      have hzl : ∀ (p q : QPath V) (b : k), singleMul (k := k) p q 0 b = 0 := fun p q b => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hzr : ∀ (p q : QPath V) (a : k), singleMul (k := k) p q a 0 = 0 := fun p q a => by
        unfold singleMul; cases pathCompOption p q <;> simp
      have hal : ∀ (p q : QPath V) (a₁ a₂ b : k),
          singleMul (k := k) p q (a₁ + a₂) b = singleMul p q a₁ b + singleMul p q a₂ b :=
        fun p q a₁ a₂ b => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.add_mul, Finsupp.single_add]
      have har : ∀ (p q : QPath V) (a b₁ b₂ : k),
          singleMul (k := k) p q a (b₁ + b₂) = singleMul p q a b₁ + singleMul p q a b₂ :=
        fun p q a b₁ b₂ => by
          unfold singleMul; cases pathCompOption p q <;> simp [_root_.mul_add, Finsupp.single_add]
      have hss : ∀ (p q : QPath V) (a b : k),
          mulFinsupp (Finsupp.single p a) (Finsupp.single q b) = singleMul p q a b := by
        intro p q a b; unfold mulFinsupp; rw [Finsupp.sum_single_index]
        · rw [Finsupp.sum_single_index]; exact hzr p q a
        · unfold Finsupp.sum; exact Finset.sum_eq_zero fun r _ => hzl p r _
      have hma : ∀ u v w : QPath V →₀ k, mulFinsupp u (v + w) = mulFinsupp u v + mulFinsupp u w := by
        intro u v w; unfold mulFinsupp; rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun p _ =>
          Finsupp.sum_add_index' (fun q => hzr p q _) (fun q => har p q _)
      have ham : ∀ u v w : QPath V →₀ k, mulFinsupp (u + v) w = mulFinsupp u w + mulFinsupp v w := by
        intro u v w; unfold mulFinsupp; rw [Finsupp.sum_add_index']
        · intro p; unfold Finsupp.sum; exact Finset.sum_eq_zero fun q _ => hzl p q _
        · intro p a₁ a₂; rw [← Finsupp.sum_add]
          exact Finsupp.sum_congr fun q _ => hal p q a₁ a₂ _
      generalize x.toFinsupp = fx
      generalize y.toFinsupp = fy
      induction fx using Finsupp.induction_linear with
      | zero => simp [mulFinsupp]
      | add x₁ x₂ h₁ h₂ => rw [ham, ham, smul_add, h₁, h₂]
      | single p a =>
        induction fy using Finsupp.induction_linear with
        | zero => simp [mulFinsupp]
        | add y₁ y₂ h₁ h₂ => rw [smul_add, hma, hma, smul_add, h₁, h₂]
        | single q b =>
          rw [Finsupp.smul_single, hss, hss]
          unfold singleMul
          cases pathCompOption p q with
          | none => simp
          | some r => dsimp; rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm])

end PathAlgebra

/-- The enveloping algebra `Aᵉ = A ⊗_k Aᵐᵒᵖ` of `A = PathAlgebra k V`. -/
abbrev EnvelopingAlgebra (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] : Type :=
  (PathAlgebra k V) ⊗[k] (PathAlgebra k V)ᵐᵒᵖ

/-- The regular action of `Aᵉ = A ⊗_k Aᵐᵒᵖ` on `A = PathAlgebra k V`:
`(a ⊗ bᵒᵖ) • x = a * x * b`. -/
noncomputable def regularAction (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] :
    EnvelopingAlgebra k V →ₐ[k] Module.End k (PathAlgebra k V) :=
  Algebra.TensorProduct.lift
    (Algebra.lmul k (PathAlgebra k V))
    { toFun := fun b => LinearMap.mulRight k b.unop
      map_one' := by ext x; simp
      map_mul' := fun b₁ b₂ => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by ext x; simp [mul_add]
      commutes' := fun c => by ext x; simp [Algebra.smul_def, Algebra.commutes] }
    (fun a b => by ext x; simp [mul_assoc])

noncomputable instance instModuleEnvelopingPathAlgebra
    (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] :
    Module (EnvelopingAlgebra k V) (PathAlgebra k V) :=
  Module.compHom (PathAlgebra k V) (regularAction k V).toRingHom

/-- A submodule `K` of an `R`-module `P` is superfluous (small) if `N ⊔ K = ⊤ → N = ⊤`. -/
def IsSuperfluous {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (K : Submodule R P) : Prop :=
  ∀ N : Submodule R P, N ⊔ K = ⊤ → N = ⊤

/-- A minimal projective presentation `P₁ →[f] P₀ →[g] M → 0` of a left `R`-module `M`. -/
structure MinProjPresentation (R M : Type) [Ring R] [AddCommGroup M] [Module R M] where
  P₀ : Type
  P₁ : Type
  [instAdd₀ : AddCommGroup P₀]
  [instMod₀ : Module R P₀]
  [instAdd₁ : AddCommGroup P₁]
  [instMod₁ : Module R P₁]
  [proj₀ : Module.Projective R P₀]
  [proj₁ : Module.Projective R P₁]
  g : P₀ →ₗ[R] M
  f : P₁ →ₗ[R] P₀
  surj_g : Function.Surjective g
  exact_fg : LinearMap.range f = LinearMap.ker g
  sup_g : IsSuperfluous (LinearMap.ker g)
  sup_f : IsSuperfluous (LinearMap.ker f)

instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : AddCommGroup P.P₀ := P.instAdd₀
instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Module R P.P₀ := P.instMod₀
instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : AddCommGroup P.P₁ := P.instAdd₁
instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Module R P.P₁ := P.instMod₁
instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Module.Projective R P.P₀ := P.proj₀
instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Module.Projective R P.P₁ := P.proj₁

/-- The right `R`-module (i.e. left `Rᵐᵒᵖ`-module) `Hom_R(P, R)` with `(rᵒᵖ • φ)(p) = φ(p) * r`. -/
structure HomToSelf (R P : Type) [Ring R] [AddCommGroup P] [Module R P] : Type where
  toLinearMap : P →ₗ[R] R

namespace HomToSelf

variable {R P : Type} [Ring R] [AddCommGroup P] [Module R P]

instance : AddCommGroup (HomToSelf R P) where
  add φ ψ := ⟨φ.toLinearMap + ψ.toLinearMap⟩
  add_assoc _ _ _ := congrArg HomToSelf.mk (LinearMap.ext fun _ => _root_.add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add φ := by cases φ; exact congrArg HomToSelf.mk (LinearMap.ext fun _ => _root_.zero_add _)
  add_zero φ := by cases φ; exact congrArg HomToSelf.mk (LinearMap.ext fun _ => _root_.add_zero _)
  nsmul n φ := ⟨n • φ.toLinearMap⟩
  nsmul_zero φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change (0 • φ.toLinearMap) p = 0; simp)
  nsmul_succ n φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change ((n + 1) • φ.toLinearMap) p = (n • φ.toLinearMap) p + φ.toLinearMap p
    simp [add_nsmul])
  neg φ := ⟨-φ.toLinearMap⟩
  zsmul n φ := ⟨n • φ.toLinearMap⟩
  zsmul_zero' φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change ((0 : ℤ) • φ.toLinearMap) p = 0; simp)
  zsmul_succ' n φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change (((n.succ : ℕ) : ℤ) • φ.toLinearMap) p = ((n : ℤ) • φ.toLinearMap) p + φ.toLinearMap p
    rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change ((Int.negSucc n) • φ.toLinearMap) p = -((((n + 1 : ℕ) : ℤ) • φ.toLinearMap) p)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]; rfl)
  neg_add_cancel _ := congrArg HomToSelf.mk (LinearMap.ext fun _ => _root_.neg_add_cancel _)
  add_comm _ _ := congrArg HomToSelf.mk (LinearMap.ext fun _ => _root_.add_comm _ _)

instance : Module Rᵐᵒᵖ (HomToSelf R P) where
  smul r φ :=
    ⟨{ toFun := fun p => φ.toLinearMap p * r.unop
       map_add' := fun x y => by simp [add_mul]
       map_smul' := fun s x => by simp [smul_eq_mul, mul_assoc] }⟩
  one_smul φ := by
    cases φ with
    | mk f => exact congrArg HomToSelf.mk (LinearMap.ext fun p => by change f p * 1 = f p; simp)
  mul_smul r₁ r₂ φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change φ.toLinearMap p * (r₂.unop * r₁.unop) = (φ.toLinearMap p * r₂.unop) * r₁.unop
    exact (mul_assoc _ _ _).symm)
  smul_zero r := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change (0 : R) * r.unop = 0; simp)
  smul_add r φ₁ φ₂ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change (φ₁.toLinearMap p + φ₂.toLinearMap p) * r.unop =
      φ₁.toLinearMap p * r.unop + φ₂.toLinearMap p * r.unop
    exact add_mul _ _ _)
  add_smul r₁ r₂ φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change φ.toLinearMap p * (r₁.unop + r₂.unop) =
      φ.toLinearMap p * r₁.unop + φ.toLinearMap p * r₂.unop
    exact mul_add _ _ _)
  zero_smul φ := congrArg HomToSelf.mk (LinearMap.ext fun p => by
    change φ.toLinearMap p * 0 = 0; simp)

/-- Precomposition `f* : Hom_R(P₀, R) → Hom_R(P₁, R)` as an `Rᵐᵒᵖ`-linear map. -/
def dualMap {P₀ P₁ : Type} [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    (f : P₁ →ₗ[R] P₀) : HomToSelf R P₀ →ₗ[Rᵐᵒᵖ] HomToSelf R P₁ where
  toFun φ := ⟨φ.toLinearMap.comp f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end HomToSelf

/-- The Auslander–Bridger transpose `Tr(M) = coker(f* : Hom_R(P₀, R) → Hom_R(P₁, R))`
as a left `Rᵐᵒᵖ`-module. -/
def Transpose {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Type :=
  HomToSelf R P.P₁ ⧸ LinearMap.range (HomToSelf.dualMap P.f)

instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : AddCommGroup (Transpose P) :=
  inferInstanceAs (AddCommGroup (HomToSelf R P.P₁ ⧸ LinearMap.range (HomToSelf.dualMap P.f)))

instance {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : MinProjPresentation R M) : Module Rᵐᵒᵖ (Transpose P) :=
  inferInstanceAs (Module Rᵐᵒᵖ (HomToSelf R P.P₁ ⧸ LinearMap.range (HomToSelf.dualMap P.f)))

instance instModuleKTranspose (k : Type) [Field k] {R M : Type} [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] (P : MinProjPresentation R M) :
    Module k (Transpose P) :=
  Module.compHom (Transpose P) (algebraMap k Rᵐᵒᵖ)

/-- The Auslander–Reiten translate `τ = D Tr = Hom_k(Tr, k)` with left `R`-module structure
`(r • ψ)(x) = ψ(rᵒᵖ • x)`. -/
structure AuslanderReitenTranslate (k : Type) [Field k] {R M : Type} [Ring R] [Algebra k R]
    [AddCommGroup M] [Module R M] (P : MinProjPresentation R M) : Type where
  toLinearMap : Transpose P →ₗ[k] k

namespace AuslanderReitenTranslate

variable {k R M : Type} [Field k] [Ring R] [Algebra k R] [AddCommGroup M] [Module R M]
  {P : MinProjPresentation R M}

instance : AddCommGroup (AuslanderReitenTranslate k P) where
  add ψ₁ ψ₂ := ⟨ψ₁.toLinearMap + ψ₂.toLinearMap⟩
  add_assoc _ _ _ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun _ => _root_.add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add ψ := by
    cases ψ; exact congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun _ => _root_.zero_add _)
  add_zero ψ := by
    cases ψ; exact congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun _ => _root_.add_zero _)
  nsmul n ψ := ⟨n • ψ.toLinearMap⟩
  nsmul_zero ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change (0 • ψ.toLinearMap) x = 0; simp)
  nsmul_succ n ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ((n + 1) • ψ.toLinearMap) x = (n • ψ.toLinearMap) x + ψ.toLinearMap x
    simp [add_nsmul])
  neg ψ := ⟨-ψ.toLinearMap⟩
  zsmul n ψ := ⟨n • ψ.toLinearMap⟩
  zsmul_zero' ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ((0 : ℤ) • ψ.toLinearMap) x = 0; simp)
  zsmul_succ' n ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change (((n.succ : ℕ) : ℤ) • ψ.toLinearMap) x = ((n : ℤ) • ψ.toLinearMap) x + ψ.toLinearMap x
    rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ((Int.negSucc n) • ψ.toLinearMap) x = -((((n + 1 : ℕ) : ℤ) • ψ.toLinearMap) x)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]; rfl)
  neg_add_cancel _ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun _ => _root_.neg_add_cancel _)
  add_comm _ _ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun _ => _root_.add_comm _ _)

instance : Module R (AuslanderReitenTranslate k P) where
  smul r ψ :=
    ⟨{ toFun := fun x => ψ.toLinearMap (MulOpposite.op r • x)
       map_add' := fun x y => by simp
       map_smul' := fun c x => by
         change ψ.toLinearMap (MulOpposite.op r • (algebraMap k Rᵐᵒᵖ c • x)) =
           c • ψ.toLinearMap (MulOpposite.op r • x)
         rw [← mul_smul, ← Algebra.commutes, mul_smul]
         exact ψ.toLinearMap.map_smul c (MulOpposite.op r • x) }⟩
  one_smul ψ := by
    cases ψ with
    | mk f => exact congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
      change f (1 • x) = f x; simp)
  mul_smul r₁ r₂ ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ψ.toLinearMap (MulOpposite.op (r₁ * r₂) • x) =
      ψ.toLinearMap (MulOpposite.op r₂ • (MulOpposite.op r₁ • x))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero r := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change (0 : Transpose P →ₗ[k] k) (MulOpposite.op r • x) = 0; simp)
  smul_add r ψ₁ ψ₂ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change (ψ₁.toLinearMap + ψ₂.toLinearMap) (MulOpposite.op r • x) =
      ψ₁.toLinearMap (MulOpposite.op r • x) + ψ₂.toLinearMap (MulOpposite.op r • x)
    rfl)
  add_smul r₁ r₂ ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ψ.toLinearMap (MulOpposite.op (r₁ + r₂) • x) =
      ψ.toLinearMap (MulOpposite.op r₁ • x) + ψ.toLinearMap (MulOpposite.op r₂ • x)
    rw [MulOpposite.op_add, add_smul, map_add])
  zero_smul ψ := congrArg AuslanderReitenTranslate.mk (LinearMap.ext fun x => by
    change ψ.toLinearMap ((0 : Rᵐᵒᵖ) • x) = 0; simp)

end AuslanderReitenTranslate

/-- Restrict a left `Aᵉ`-module `M` to a left `A`-module via `a ↦ a ⊗ 1ᵒᵖ`. -/
def RestrictLeft (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] (M : Type) : Type := M

instance {k V M : Type} [Field k] [Quiver.{0} V] [Fintype V] [AddCommGroup M] :
    AddCommGroup (RestrictLeft k V M) := ‹AddCommGroup M›

noncomputable instance {k V M : Type} [Field k] [Quiver.{0} V] [Fintype V]
    [AddCommGroup M] [Module (EnvelopingAlgebra k V) M] :
    Module (PathAlgebra k V) (RestrictLeft k V M) :=
  Module.compHom M
    (Algebra.TensorProduct.includeLeftRingHom
      (R := k) (A := PathAlgebra k V) (B := (PathAlgebra k V)ᵐᵒᵖ))

/-- Restrict a left `Aᵉ`-module `M` to a right `A`-module (left `Aᵐᵒᵖ`-module) via `bᵒᵖ ↦ 1 ⊗ bᵒᵖ`. -/
def RestrictRight (k V : Type) [Field k] [Quiver.{0} V] [Fintype V] (M : Type) : Type := M

instance {k V M : Type} [Field k] [Quiver.{0} V] [Fintype V] [AddCommGroup M] :
    AddCommGroup (RestrictRight k V M) := ‹AddCommGroup M›

noncomputable instance {k V M : Type} [Field k] [Quiver.{0} V] [Fintype V]
    [AddCommGroup M] [Module (EnvelopingAlgebra k V) M] :
    Module (PathAlgebra k V)ᵐᵒᵖ (RestrictRight k V M) :=
  Module.compHom M
    (Algebra.TensorProduct.includeRight
      (R := k) (A := PathAlgebra k V) (B := (PathAlgebra k V)ᵐᵒᵖ)).toRingHom

/-- An isomorphism of quivers: a bijection on vertices together with bijections on arrow sets. -/
structure QuiverIso (V W : Type) [Quiver.{0} V] [Quiver.{0} W] where
  toEquiv : V ≃ W
  homEquiv : ∀ u v : V, (u ⟶ v) ≃ (toEquiv u ⟶ toEquiv v)

/-- The full subquiver on a weakly connected component `c` of `V`. -/
def ComponentSubquiver {V : Type} [Quiver.{0} V]
    (c : Quiver.WeaklyConnectedComponent V) : Type :=
  {v : V // Quiver.WeaklyConnectedComponent.mk v = c}

instance {V : Type} [Quiver.{0} V] (c : Quiver.WeaklyConnectedComponent V) :
    Quiver.{0} (ComponentSubquiver c) where
  Hom u v := u.1 ⟶ v.1

/-- The 3-vertex quiver `v0 → v1 ← v2` (arrows `v0 → v1` and `v2 → v1`). -/
inductive ThreeSink : Type
  | v0 | v1 | v2

instance : Quiver.{0} ThreeSink where
  Hom u v := PLift ((u = .v0 ∧ v = .v1) ∨ (u = .v2 ∧ v = .v1))

/-- The 3-vertex quiver `v0 ← v1 → v2` (arrows `v1 → v0` and `v1 → v2`). -/
inductive ThreeSource : Type
  | v0 | v1 | v2

instance : Quiver.{0} ThreeSource where
  Hom u v := PLift ((u = .v1 ∧ v = .v0) ∨ (u = .v1 ∧ v = .v2))

/-- Classification answering MathOverflow 364303: for a finite acyclic quiver `Q` and path algebra
`A = kQ` over a field `k`, a minimal projective presentation of `A` over `Aᵉ` exists, and its
Auslander–Reiten translate `τ_{Aᵉ}(A)` is isomorphic to `A` both as a left `A`-module and as a
right `A`-module if and only if every weakly connected component of `Q` is isomorphic to either
`v0 → v1 ← v2` or `v0 ← v1 → v2`. -/
theorem main :
    ∀ (k : Type) [Field k] (V : Type) [Quiver.{0} V] [Fintype V]
      [∀ u v : V, Fintype (u ⟶ v)],
      IsAcyclic V →
      Nonempty (MinProjPresentation (EnvelopingAlgebra k V) (PathAlgebra k V)) ∧
      ∀ (P : MinProjPresentation (EnvelopingAlgebra k V) (PathAlgebra k V)),
        (Nonempty (RestrictLeft k V (AuslanderReitenTranslate k P) ≃ₗ[PathAlgebra k V]
                     RestrictLeft k V (PathAlgebra k V)) ∧
         Nonempty (RestrictRight k V (AuslanderReitenTranslate k P) ≃ₗ[(PathAlgebra k V)ᵐᵒᵖ]
                     RestrictRight k V (PathAlgebra k V))) ↔
        ∀ c : Quiver.WeaklyConnectedComponent V,
          Nonempty (QuiverIso (ComponentSubquiver c) ThreeSink) ∨
          Nonempty (QuiverIso (ComponentSubquiver c) ThreeSource) := by
  sorry

end OMA.S_mo_364303
