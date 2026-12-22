import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2
-- Credit: @KimChi-1226

/-!
# Splitting 2-primary Sha stabilization over number fields into 2-torsion finiteness and no 2-tower

Splits `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2` (that `#Ш(E/K)[2ⁿ]` is eventually nonzero
and constant for every elliptic curve `E` over a `Type 0` number field `K`) into two orthogonal
mathematical hypotheses:

* `H1`: for every elliptic curve `E` over a number field `K`, the 2-torsion subgroup `Ш(E/K)[2]` is
  finite (a classical theorem via 2-descent / finiteness of the 2-Selmer group over number fields).
* `H2`: for every elliptic curve `E` over a number field `K`, `Ш(E/K)` contains no compatible
  2-division tower `x 0, x 1, ...` with `x 0 ≠ 0`, `2 • x 0 = 0`, and `2 • x (n + 1) = x n`
  (excluding a `ℚ₂/ℤ₂`-divisible subgroup, the open core of 2-primary Sha finiteness).

`main` uses pure abelian group theory (following the finite-branching pigeonhole method of
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1` by `@carterleffen`): finiteness of `A[2]` implies
every doubling fiber and hence every torsion layer `A[2ⁿ]` is finite; if the chain `A[2ⁿ]` never
stabilizes, pigeonhole on the finite set `A[2] \ {0}` produces a nonzero `2`-torsion element
divisible by every `2ⁿ`, and repeated pigeonhole on finite doubling fibers builds a compatible
2-division tower, contradicting `H2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R1

/-- Finiteness of the 2-torsion subgroup `Ш(E/K)[2]` over every `Type 0` number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Absence of a compatible 2-division tower in `Ш(E/K)` over every `Type 0` number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n

lemma pow_two_smul_sub {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) (y : A) :
    2 ^ m • 2 ^ (n - m) • y = 2 ^ n • y := by
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

lemma pow_two_torsion_mono {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) {a : A}
    (ha : 2 ^ m • a = 0) : 2 ^ n • a = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, ha, smul_zero]

lemma doubling_fiber_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (z : A) : {w : A | 2 • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, 2 • w₀ = z
  · obtain ⟨w₀, hw₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, by abel⟩
    change 2 • (w - w₀) = 0
    rw [nsmul_sub, show 2 • w = z from hw, hw₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

lemma torsion_layer_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (n : ℕ) : {a : A | 2 ^ n • a = 0}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
  | succ n ih =>
    refine (ih.preimage' (f := fun a : A ↦ 2 • a) fun b _ ↦ doubling_fiber_finite hK b).subset
      fun a ha ↦ ?_
    change 2 ^ n • 2 • a = 0
    rw [smul_smul, ← pow_succ]
    exact ha

lemma exists_infinitely_two_divisible {A : Type*} [AddCommGroup A] {F : Set A} (hF : F.Finite)
    (h : ∀ N : ℕ, ∃ u ∈ F, ∃ y : A, 2 ^ N • y = u) :
    ∃ u ∈ F, ∀ n : ℕ, ∃ y : A, 2 ^ n • y = u := by
  by_contra hc
  have hc' : ∀ u ∈ F, ∃ n : ℕ, ∀ y : A, 2 ^ n • y ≠ u := by
    intro u hu
    by_contra hn
    refine hc ⟨u, hu, fun n ↦ ?_⟩
    by_contra hy
    exact hn ⟨n, fun y hyu ↦ hy ⟨y, hyu⟩⟩
  choose! m hm using hc'
  obtain ⟨M, hM⟩ := (hF.image m).bddAbove
  obtain ⟨u, hu, y, rfl⟩ := h M
  have hle : m (2 ^ M • y) ≤ M := hM ⟨_, hu, rfl⟩
  exact hm _ hu (2 ^ (M - m (2 ^ M • y)) • y) (pow_two_smul_sub hle y)

lemma exists_divisible_preimage {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {z : A} (hz : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z) :
    ∃ w : A, (∀ n : ℕ, ∃ y : A, 2 ^ n • y = w) ∧ 2 • w = z := by
  obtain ⟨w, hw, hd⟩ := exists_infinitely_two_divisible (doubling_fiber_finite hK z) fun N ↦ by
    obtain ⟨y, hy⟩ := hz (N + 1)
    refine ⟨2 ^ N • y, ?_, y, rfl⟩
    change 2 • 2 ^ N • y = z
    rw [smul_smul, ← pow_succ']
    exact hy
  exact ⟨w, hd, hw⟩

lemma build_two_tower {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {x : A} (hx0 : x ≠ 0) (hx2 : 2 • x = 0) (hx : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x) :
    ∃ t : ℕ → A, t 0 ≠ 0 ∧ 2 • t 0 = 0 ∧ ∀ n, 2 • t (n + 1) = t n := by
  choose half hhalf using fun z : {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} ↦
    exists_divisible_preimage hK z.2
  let t : ℕ → {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} :=
    fun n ↦ Nat.rec ⟨x, hx⟩ (fun _ z ↦ ⟨half z, (hhalf z).1⟩) n
  exact ⟨fun n ↦ (t n).1, hx0, hx2, fun n ↦ (hhalf (t n)).2⟩

lemma two_torsion_stabilizes {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (hT : ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n) :
    ∃ N : ℕ, ∀ n, N ≤ n → Nat.card {a : A // 2 ^ n • a = 0} ≠ 0 ∧
      Nat.card {a : A // 2 ^ (n + 1) • a = 0} = Nat.card {a : A // 2 ^ n • a = 0} := by
  have hstab : ∃ N : ℕ, ∀ n ≥ N, {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
    by_contra hc
    refine hT ?_
    have hc' : ∀ N : ℕ, ∃ n ≥ N,
        ¬ {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
      intro N
      by_contra hn
      exact hc ⟨N, fun n hn' ↦ by
        by_contra hs
        exact hn ⟨n, hn', hs⟩⟩
    obtain ⟨u, ⟨hu2, hu0⟩, hud⟩ := exists_infinitely_two_divisible
      (F := {a : A | 2 • a = 0} \ {0}) (hK.subset Set.sdiff_subset) fun N ↦ by
        obtain ⟨n, hn, hs⟩ := hc' N
        obtain ⟨y, hy1, hy0⟩ := Set.not_subset.mp hs
        refine ⟨2 ^ n • y, ⟨?_, hy0⟩, 2 ^ (n - N) • y, pow_two_smul_sub hn y⟩
        change 2 • 2 ^ n • y = 0
        rw [smul_smul, ← pow_succ']
        exact hy1
    exact build_two_tower hK hu0 hu2 hud
  obtain ⟨N, hN⟩ := hstab
  refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hfin : Finite {a : A // 2 ^ n • a = 0} :=
      Set.finite_coe_iff.mpr (torsion_layer_finite hK n)
    have hne : Nonempty {a : A // 2 ^ n • a = 0} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  · have he : {a : A | 2 ^ (n + 1) • a = 0} = {a : A | 2 ^ n • a = 0} :=
      (hN n hn).antisymm fun a ha ↦ pow_two_torsion_mono n.le_succ ha
    change Nat.card {a : A | 2 ^ (n + 1) • a = 0} = Nat.card {a : A | 2 ^ n • a = 0}
    rw [he]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  exact two_torsion_stabilizes (Set.finite_coe_iff.mp (h1 K E)) (h2 K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R1
