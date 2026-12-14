-- Credit: @longvvy
import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos52.erdos_52.R3.H1.R1.H1.R1.H1`

Bounded multiplicative doubling (`|A * A| ≤ 4 * |A|`) for finite sets of positive integers
implies a quadratic sumset lower bound `|A + A| ≥ c * |A|^2` (hence `C * |A|^(2 - ε) ≤ |A + A|`
for every `0 < ε < 1/2`), proved completely elementarily:

1. **Freiman's Lemma** (`freiman_lemma`) in `ℝ^d`: if a finite set `X ⊆ ℝ^d` has affine dimension
   `d`, then `2 * (d + 1) * |X| ≤ 2 * |X + X| + d * (d + 1)`. Applied to the prime-factorization
   embedding `φ : A ↪ (P → ℝ)`, `|A * A| ≤ 4 * |A|` with `|A| ≥ 65` forces `affDim(φ(A)) ≤ 3`.
2. **Ruzsa's Asymmetric 2D Lemma** (`ruzsa_2d`): for `A ⊆ B ⊆ ℝ^2` with `A` nonempty and
   `affDim(B) = 2`, `|B| + 2 * |A| ≤ |A + B| + 3`.
3. **3D Hyperplane Theorem** (`hyperplane_of_doubling_four`): for `X ⊆ ℝ^3` with `|X| ≥ 300`,
   `affDim(X) = 3`, and `|X + X| ≤ 4 * |X|`, Cauchy–Schwarz yields a popular difference `v ≠ 0`
   with `|X ∩ (X + v)| ≥ |X|/4 - 1`. Projecting along `v` into `ℝ^2` and applying layer-cake
   summation with 2D Freiman and Ruzsa lemmas yields a 2D affine hyperplane `H` containing at
   least `|X| / 75` points of `X`.
4. **Rank-≤2 `p`-adic + `2`-lacunarity Sumset Bound** (`sumset_quadratic_of_dim_le_two`):
   any finite set `B ⊆ ℕ_{>0}` with `affDim(φ(B)) ≤ 2` satisfies `576 * |B + B| ≥ |B|^2`,
   using ultrametric `p`-adic valuations and `2`-lacunarity of fibers.
-/

namespace OMA.Proof_Erdos52_erdos_52_R3_H1_R1_H1_R1_H1

open Finset
open scoped Pointwise BigOperators Classical

/- ### Section 1: Elementary Linear Algebra & Affine Dimension in `ℝ^d` -/

private def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

private lemma dot_comm {d : ℕ} (u v : Fin d → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

private lemma dot_add_right {d : ℕ} (u x y : Fin d → ℝ) :
    dot u (x + y) = dot u x + dot u y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_add_left {d : ℕ} (u v x : Fin d → ℝ) :
    dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_sub_right {d : ℕ} (u x y : Fin d → ℝ) :
    dot u (x - y) = dot u x - dot u y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot_sub_left {d : ℕ} (u v x : Fin d → ℝ) :
    dot (u - v) x = dot u x - dot v x := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_smul_left {d : ℕ} (t : ℝ) (u x : Fin d → ℝ) :
    dot (t • u) x = t * dot u x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {d : ℕ} (t : ℝ) (u x : Fin d → ℝ) :
    dot u (t • x) = t * dot u x := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_neg_left {d : ℕ} (u x : Fin d → ℝ) :
    dot (-u) x = -dot u x := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_self_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ dot u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma dot_self_eq_zero {d : ℕ} {u : Fin d → ℝ} : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have h0 : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp h i (mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    simp [dot]

private lemma dot_self_pos {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < dot u u :=
  lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm (mt dot_self_eq_zero.mp hu))

private def dotLin {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dot u x
  map_add' x y := dot_add_right u x y
  map_smul' t x := by simpa using dot_smul_right t u x

/-- Any proper subspace of `Fin d → ℝ` has a nonzero orthogonal vector. -/
private lemma exists_orth_ne_zero {d : ℕ} (M : Submodule ℝ (Fin d → ℝ))
    (hM : Module.finrank ℝ M < d) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧ ∀ m ∈ M, dot w m = 0 := by
  let Φ : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ M := {
    toFun := fun w => {
      toFun := fun m => dot w m.1
      map_add' := fun x y => dot_add_right w x.1 y.1
      map_smul' := fun t x => by simpa using dot_smul_right t w x.1
    }
    map_add' := fun u v => by ext m; exact dot_add_left u v m.1
    map_smul' := fun t u => by ext m; exact dot_smul_left t u m.1
  }
  have hlt : Module.finrank ℝ (Module.Dual ℝ M) < Module.finrank ℝ (Fin d → ℝ) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    exact hM
  have hnotinj : ¬ Function.Injective Φ := fun hinj =>
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨w, hw0, hne⟩ := hnotinj
  refine ⟨w, hne, fun m hm => ?_⟩
  exact LinearMap.congr_fun hw0 ⟨m, hm⟩

/-- Difference subspace `span_ℝ {x - y | x, y ∈ X}` of a finite set `X`. -/
private noncomputable def diffSpan {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (X : Finset V) :
    Submodule ℝ V :=
  Submodule.span ℝ (((X ×ˢ X).image fun p => p.1 - p.2 : Finset V) : Set V)

private noncomputable def affDim {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] (X : Finset V) : ℕ :=
  Module.finrank ℝ (diffSpan X)

private lemma sub_mem_diffSpan {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {X : Finset V} {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    x - y ∈ diffSpan X :=
  Submodule.subset_span (by
    rw [mem_coe, mem_image]
    exact ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)

private lemma diffSpan_mono {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {X Y : Finset V} (h : X ⊆ Y) : diffSpan X ≤ diffSpan Y := by
  apply Submodule.span_le.mpr
  intro z hz
  rw [mem_coe, mem_image] at hz
  rcases hz with ⟨⟨a, b⟩, hab, rfl⟩
  rw [mem_product] at hab
  exact sub_mem_diffSpan (h hab.1) (h hab.2)

private lemma diffSpan_eq_span_sub {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {X : Finset V} {x₀ : V} (hx₀ : x₀ ∈ X) :
    diffSpan X = Submodule.span ℝ ((X.image (fun x => x - x₀) : Finset V) : Set V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    rw [mem_coe, mem_image] at hz
    rcases hz with ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab
    have h1 : a - x₀ ∈ Submodule.span ℝ ((X.image (fun x => x - x₀) : Finset V) : Set V) :=
      Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨a, hab.1, rfl⟩)
    have h2 : b - x₀ ∈ Submodule.span ℝ ((X.image (fun x => x - x₀) : Finset V) : Set V) :=
      Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨b, hab.2, rfl⟩)
    have heq : a - b = (a - x₀) - (b - x₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  · apply Submodule.span_le.mpr
    intro z hz
    rw [mem_coe, mem_image] at hz
    rcases hz with ⟨a, ha, rfl⟩
    exact sub_mem_diffSpan ha hx₀

private lemma affDim_le_card_sub_one {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    [FiniteDimensional ℝ V] {X : Finset V} (hX : X.Nonempty) :
    affDim X ≤ X.card - 1 := by
  obtain ⟨x₀, hx₀⟩ := hX
  rw [affDim, diffSpan_eq_span_sub hx₀]
  have hsub : Submodule.span ℝ ((X.image (fun x => x - x₀) : Finset V) : Set V) ≤
      Submodule.span ℝ (((X.erase x₀).image (fun x => x - x₀) : Finset V) : Set V) := by
    apply Submodule.span_le.mpr
    intro z hz
    rw [mem_coe, mem_image] at hz
    rcases hz with ⟨a, ha, rfl⟩
    by_cases hax : a = x₀
    · subst hax; simp
    · exact Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨a, mem_erase.mpr ⟨hax, ha⟩, rfl⟩)
  calc
    Module.finrank ℝ (Submodule.span ℝ ((X.image (fun x => x - x₀) : Finset V) : Set V))
      ≤ Module.finrank ℝ (Submodule.span ℝ (((X.erase x₀).image (fun x => x - x₀) : Finset V) : Set V)) :=
        Submodule.finrank_mono hsub
    _ ≤ ((X.erase x₀).image (fun x => x - x₀)).card := by
      set S := (X.erase x₀).image (fun x => x - x₀)
      have h := finrank_span_le_card (R := ℝ) (S : Set V)
      simpa using h
    _ ≤ (X.erase x₀).card := card_image_le
    _ = X.card - 1 := card_erase_of_mem hx₀

private lemma affDim_le_erase_add_one {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    [FiniteDimensional ℝ V] {X : Finset V} {v : V} (hv : v ∈ X) (hX' : (X.erase v).Nonempty) :
    affDim X ≤ affDim (X.erase v) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hX'
  have hx₀X : x₀ ∈ X := (mem_erase.mp hx₀).2
  have hle : diffSpan X ≤ diffSpan (X.erase v) ⊔ Submodule.span ℝ ({v - x₀} : Set V) := by
    rw [diffSpan_eq_span_sub hx₀X]
    apply Submodule.span_le.mpr
    intro z hz
    rw [mem_coe, mem_image] at hz
    rcases hz with ⟨a, ha, rfl⟩
    by_cases hav : a = v
    · subst hav
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (sub_mem_diffSpan (mem_erase.mpr ⟨hav, ha⟩) hx₀)
  calc
    affDim X ≤ Module.finrank ℝ (diffSpan (X.erase v) ⊔ Submodule.span ℝ ({v - x₀} : Set V) : Submodule ℝ V) :=
      Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (diffSpan (X.erase v)) + Module.finrank ℝ (Submodule.span ℝ ({v - x₀} : Set V)) := by
      linarith [Submodule.finrank_sup_add_finrank_inf_eq (diffSpan (X.erase v)) (Submodule.span ℝ ({v - x₀} : Set V))]
    _ ≤ affDim (X.erase v) + 1 := Nat.add_le_add_left (by simpa using finrank_span_le_card ({v - x₀} : Set V)) _

private lemma card_add_ge_add_sub_one_of_linear {V : Type*} [AddCommGroup V] [DecidableEq V]
    (f : V →+ ℝ) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hinjA : Set.InjOn f (A : Set V)) (_hinjB : Set.InjOn f (B : Set V)) :
    A.card + B.card - 1 ≤ (A + B).card := by
  obtain ⟨a₀, ha₀, hminA⟩ := A.exists_min_image f hA
  obtain ⟨b₀, hb₀, hmaxB⟩ := B.exists_max_image f hB
  let L : Finset V := B.image (a₀ + ·)
  let R : Finset V := (A.erase a₀).image (· + b₀)
  have hLsub : L ⊆ A + B := fun z hz => by
    rcases mem_image.mp hz with ⟨b, hb, rfl⟩
    exact mem_add.mpr ⟨a₀, ha₀, b, hb, rfl⟩
  have hRsub : R ⊆ A + B := fun z hz => by
    rcases mem_image.mp hz with ⟨a, ha, rfl⟩
    exact mem_add.mpr ⟨a, (mem_erase.mp ha).2, b₀, hb₀, rfl⟩
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro z hzL hzR
    rcases mem_image.mp hzL with ⟨b, hb, rfl⟩
    rcases mem_image.mp hzR with ⟨a, ha, heq⟩
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hane : a ≠ a₀ := (mem_erase.mp ha).1
    have hltA : f a₀ < f a := lt_of_le_of_ne (hminA a haA) (fun he => hane (hinjA haA ha₀ he.symm))
    have hleB : f b ≤ f b₀ := hmaxB b hb
    have hfeq := congrArg f heq
    rw [map_add, map_add] at hfeq
    linarith
  have hLcard : L.card = B.card := card_image_of_injective B (add_right_injective a₀)
  have hRcard : R.card = A.card - 1 := by
    rw [card_image_of_injective _ (add_left_injective b₀), card_erase_of_mem ha₀]
  have hle : L.card + R.card ≤ (A + B).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hLsub hRsub)
  have hpos : 1 ≤ A.card := card_pos.mpr hA
  omega

private lemma exists_injOn_dot {d : ℕ} (S : Finset (Fin d → ℝ)) :
    ∃ u : Fin d → ℝ, Set.InjOn (fun x => dot u x) (S : Set (Fin d → ℝ)) := by
  have hall : ∀ D : Finset (Fin d → ℝ), (∀ z ∈ D, z ≠ 0) →
      ∃ u : Fin d → ℝ, ∀ z ∈ D, dot u z ≠ 0 := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert z₀ D hz₀ ih =>
      intro hnz
      obtain ⟨u, hu⟩ := ih fun z hz => hnz z (mem_insert_of_mem hz)
      have hz₀_ne : z₀ ≠ 0 := hnz z₀ (mem_insert_self z₀ D)
      have hpos : 0 < dot z₀ z₀ := dot_self_pos hz₀_ne
      by_cases h0 : dot u z₀ ≠ 0
      · exact ⟨u, fun z hz => by rcases mem_insert.mp hz with rfl | hzD; exact h0; exact hu z hzD⟩
      · push Not at h0
        obtain ⟨t, ht0, htlt⟩ : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ D, t < |dot u z| / (|dot z₀ z| + 1) := by
          by_cases hD : D.Nonempty
          · obtain ⟨z₁, hz₁, hmin⟩ := D.exists_min_image (fun z => |dot u z| / (|dot z₀ z| + 1)) hD
            have h1pos : 0 < |dot u z₁| / (|dot z₀ z₁| + 1) := by
              apply div_pos (abs_pos.mpr (hu z₁ hz₁))
              linarith [abs_nonneg (dot z₀ z₁)]
            refine ⟨(|dot u z₁| / (|dot z₀ z₁| + 1)) / 2, by linarith, fun z hz => ?_⟩
            linarith [hmin z hz]
          · rw [not_nonempty_iff_eq_empty] at hD; subst hD
            exact ⟨1, zero_lt_one, by simp⟩
        refine ⟨u + t • z₀, fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl | hzD
        · rw [dot_add_left, dot_smul_left, h0, zero_add]
          exact ne_of_gt (mul_pos ht0 hpos)
        · rw [dot_add_left, dot_smul_left]
          intro heq
          have habs : |dot u z| = t * |dot z₀ z| := by
            have h1 : dot u z = -(t * dot z₀ z) := by linarith
            rw [h1, abs_neg, abs_mul, abs_of_pos ht0]
          have hlt := htlt z hzD
          have hden : 0 < |dot z₀ z| + 1 := by linarith [abs_nonneg (dot z₀ z)]
          have h2 : t * (|dot z₀ z| + 1) < |dot u z| := (lt_div_iff₀ hden).mp hlt
          linarith
  let D : Finset (Fin d → ℝ) := ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2
  have hD : ∀ z ∈ D, z ≠ 0 := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    exact sub_ne_zero.mpr (mem_filter.mp hxy).2
  obtain ⟨u, hu⟩ := hall D hD
  refine ⟨u, fun x hx y hy hxy => ?_⟩
  by_contra hne
  have hmem : x - y ∈ D := mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
  dsimp only at hxy
  have h0 : dot u (x - y) = 0 := by rw [dot_sub_right, hxy, sub_self]
  exact hu (x - y) hmem h0

private lemma card_add_ge_add_sub_one {d : ℕ} {A B : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  obtain ⟨u, hu⟩ := exists_injOn_dot (A ∪ B)
  exact card_add_ge_add_sub_one_of_linear (dotLin u).toAddMonoidHom hA hB
    (hu.mono (coe_subset.mpr subset_union_left))
    (hu.mono (coe_subset.mpr subset_union_right))

/- ### Section 2: Visible Facet Lemma, Freiman's Lemma, and Ruzsa's 2D Lemma -/

private lemma visible_facet {d : ℕ} {Y : Finset (Fin d → ℝ)}
    (hspan : Submodule.span ℝ (Y : Set (Fin d → ℝ)) = ⊤)
    {v₀ : Fin d → ℝ} (hneg : ∀ y ∈ Y, dot v₀ y < 0) :
    ∃ u : Fin d → ℝ, (∀ y ∈ Y, dot u y ≤ -1) ∧
      d ≤ (Y.filter fun y => dot u y = -1).card := by
  by_cases hY : Y.Nonempty
  · obtain ⟨y_max, hy_max, hmax⟩ := Y.exists_max_image (fun y => dot v₀ y) hY
    have hm_neg : dot v₀ y_max < 0 := hneg y_max hy_max
    let c : ℝ := 1 / (-dot v₀ y_max)
    let u₀ : Fin d → ℝ := c • v₀
    have hu₀ : ∀ y ∈ Y, dot u₀ y ≤ -1 := by
      intro y hy
      rw [dot_smul_left]
      have hle : dot v₀ y ≤ dot v₀ y_max := hmax y hy
      dsimp [c]
      rw [one_div_mul_eq_div, div_le_iff₀ (show 0 < -dot v₀ y_max by linarith)]
      linarith
    have hstep : ∀ r : ℕ, ∀ u : Fin d → ℝ, (∀ y ∈ Y, dot u y ≤ -1) →
        d - Module.finrank ℝ (Submodule.span ℝ ((Y.filter fun y => dot u y = -1 : Finset _) : Set (Fin d → ℝ))) ≤ r →
        ∃ u' : Fin d → ℝ, (∀ y ∈ Y, dot u' y ≤ -1) ∧
          Module.finrank ℝ (Submodule.span ℝ ((Y.filter fun y => dot u' y = -1 : Finset _) : Set (Fin d → ℝ))) = d := by
      intro r
      induction r with
      | zero =>
        intro u hu hr
        have hle : Module.finrank ℝ (Submodule.span ℝ ((Y.filter fun y => dot u y = -1 : Finset _) : Set (Fin d → ℝ))) ≤ d := by
          simpa using Submodule.finrank_le (Submodule.span ℝ ((Y.filter fun y => dot u y = -1 : Finset _) : Set (Fin d → ℝ)))
        exact ⟨u, hu, by omega⟩
      | succ r ih =>
        intro u hu hr
        let S := Y.filter fun y => dot u y = -1
        let M := Submodule.span ℝ (S : Set (Fin d → ℝ))
        by_cases hfull : Module.finrank ℝ M = d
        · exact ⟨u, hu, hfull⟩
        · have hle_d : Module.finrank ℝ M ≤ d := by simpa using Submodule.finrank_le M
          have hlt_d : Module.finrank ℝ M < d := by omega
          obtain ⟨w0, hw0_ne, hw0_orth⟩ := exists_orth_ne_zero M hlt_d
          have hex : ∃ y ∈ Y, dot w0 y ≠ 0 := by
            by_contra hall
            push Not at hall
            have htop : ∀ x : Fin d → ℝ, dot w0 x = 0 := by
              intro x
              have hx : x ∈ Submodule.span ℝ (Y : Set (Fin d → ℝ)) := by rw [hspan]; trivial
              induction hx using Submodule.span_induction with
              | mem y hy => exact hall y hy
              | zero => simp [dot]
              | add a b _ _ ha hb => rw [dot_add_right, ha, hb, add_zero]
              | smul a b _ hb => rw [dot_smul_right, hb, mul_zero]
            exact hw0_ne (dot_self_eq_zero.mp (htop w0))
          obtain ⟨y₁, hy₁, hy₁_ne⟩ := hex
          obtain ⟨w, hw_orth, T_ne⟩ :
              ∃ w : Fin d → ℝ, (∀ m ∈ M, dot w m = 0) ∧ (Y.filter fun y => 0 < dot w y).Nonempty := by
            rcases lt_or_gt_of_ne hy₁_ne with hlt | hgt
            · refine ⟨-w0, fun m hm => by rw [dot_neg_left, hw0_orth m hm, neg_zero],
                ⟨y₁, mem_filter.mpr ⟨hy₁, by rw [dot_neg_left]; linarith⟩⟩⟩
            · exact ⟨w0, hw0_orth, ⟨y₁, mem_filter.mpr ⟨hy₁, hgt⟩⟩⟩
          let T := Y.filter fun y => 0 < dot w y
          obtain ⟨y_star, hy_star, hmin_t⟩ :=
            T.exists_min_image (fun y => (-1 - dot u y) / dot w y) T_ne
          have hy_star_Y : y_star ∈ Y := (mem_filter.mp hy_star).1
          have hy_star_pos : 0 < dot w y_star := (mem_filter.mp hy_star).2
          have hy_star_not_M : y_star ∉ M := fun hmem => ne_of_gt hy_star_pos (hw_orth y_star hmem)
          have hy_star_lt : dot u y_star < -1 := by
            have hle := hu y_star hy_star_Y
            have hne : dot u y_star ≠ -1 := fun heq =>
              hy_star_not_M (Submodule.subset_span (by rw [mem_coe, mem_filter]; exact ⟨hy_star_Y, heq⟩))
            exact lt_of_le_of_ne hle hne
          let t_star : ℝ := (-1 - dot u y_star) / dot w y_star
          have ht_pos : 0 < t_star := div_pos (by linarith) hy_star_pos
          let u' : Fin d → ℝ := u + t_star • w
          have hu' : ∀ y ∈ Y, dot u' y ≤ -1 := by
            intro y hy
            rw [dot_add_left, dot_smul_left]
            by_cases hwy : 0 < dot w y
            · have hle_t : t_star ≤ (-1 - dot u y) / dot w y :=
                hmin_t y (mem_filter.mpr ⟨hy, hwy⟩)
              have hmul : t_star * dot w y ≤ -1 - dot u y := (le_div_iff₀ hwy).mp hle_t
              linarith
            · push Not at hwy
              have hmul : t_star * dot w y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hwy
              linarith [hu y hy]
          let S' := Y.filter fun y => dot u' y = -1
          let M' := Submodule.span ℝ (S' : Set (Fin d → ℝ))
          have hSS' : S ⊆ S' := by
            intro y hy
            have hyY := (mem_filter.mp hy).1
            have hyu := (mem_filter.mp hy).2
            have hyM : y ∈ M := Submodule.subset_span (mem_coe.mpr hy)
            refine mem_filter.mpr ⟨hyY, ?_⟩
            rw [dot_add_left, dot_smul_left, hw_orth y hyM, mul_zero, add_zero, hyu]
          have hy_star_S' : y_star ∈ S' := by
            refine mem_filter.mpr ⟨hy_star_Y, ?_⟩
            rw [dot_add_left, dot_smul_left]
            dsimp [t_star]
            rw [div_mul_cancel₀ _ (ne_of_gt hy_star_pos)]
            ring
          have hMM' : M < M' := lt_of_le_of_ne (Submodule.span_mono (coe_subset.mpr hSS')) fun heq =>
            hy_star_not_M (heq ▸ Submodule.subset_span (mem_coe.mpr hy_star_S'))
          have hrank_lt : Module.finrank ℝ M < Module.finrank ℝ M' :=
            Submodule.finrank_lt_finrank_of_lt hMM'
          dsimp only [M, M', S, S'] at hrank_lt
          exact ih u' hu' (by omega)
    obtain ⟨u, hu, hrank⟩ := hstep d u₀ hu₀ (Nat.sub_le d _)
    refine ⟨u, hu, ?_⟩
    calc
      d = Module.finrank ℝ (Submodule.span ℝ ((Y.filter fun y => dot u y = -1 : Finset _) : Set (Fin d → ℝ))) := hrank.symm
      _ ≤ (Y.filter fun y => dot u y = -1).card := by simpa using finrank_span_le_card ((Y.filter fun y => dot u y = -1 : Finset _) : Set (Fin d → ℝ))
  · rw [not_nonempty_iff_eq_empty] at hY
    subst hY
    have hd : d = 0 := by
      have h0 : Module.finrank ℝ (Submodule.span ℝ (∅ : Set (Fin d → ℝ))) = 0 := by simp
      rw [show ((∅ : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = ∅ by simp] at hspan
      rw [hspan, finrank_top, Module.finrank_fin_fun] at h0
      exact h0
    subst hd
    exact ⟨0, by simp, by simp⟩

private lemma freiman_base_card {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hcard : X.card = d + 1) (hdim : affDim X = d) :
    (d + 1) * (d + 2) ≤ 2 * (X + X).card := by
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.mp (by omega)
  let X' := X.erase x₀
  have hX'_card : X'.card = d := by rw [card_erase_of_mem hx₀, hcard]; omega
  let f : X' → (Fin d → ℝ) := fun x => x.1 - x₀
  have hspan_f : Submodule.span ℝ (Set.range f) = ⊤ := by
    have htop : diffSpan X = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
    rw [← htop, diffSpan_eq_span_sub hx₀]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨⟨x, hx⟩, rfl⟩
      exact Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨x, (mem_erase.mp hx).2, rfl⟩)
    · apply Submodule.span_le.mpr
      intro z hz
      rw [mem_coe, mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩
      by_cases hxx : x = x₀
      · subst hxx; simp
      · exact Submodule.subset_span ⟨⟨x, mem_erase.mpr ⟨hxx, hx⟩⟩, rfl⟩
  have hli : LinearIndependent ℝ f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_f.symm)
      (by rw [Fintype.card_coe, hX'_card, Module.finrank_fin_fun])
  have hadd_eq : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ e ∈ X, a + b = c + e →
      (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
    intro a ha b hb c hc e he hsum
    have hdiff : (a - x₀) + (b - x₀) = (c - x₀) + (e - x₀) := by
      have : (a + b) - (x₀ + x₀) = (c + e) - (x₀ + x₀) := congrArg (· - (x₀ + x₀)) hsum
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    let ind (u : Fin d → ℝ) (hu : u ∈ X) : X' →₀ ℝ :=
      if h : u = x₀ then 0 else Finsupp.single ⟨u, mem_erase.mpr ⟨h, hu⟩⟩ 1
    have hind_eval (u : Fin d → ℝ) (hu : u ∈ X) :
        Finsupp.linearCombination ℝ f (ind u hu) = u - x₀ := by
      dsimp [ind]
      split_ifs with h
      · subst h; simp
      · rw [Finsupp.linearCombination_single, one_smul]
    have heq_f : ind a ha + ind b hb = ind c hc + ind e he := by
      apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hli)
      rw [map_add, map_add, hind_eval a ha, hind_eval b hb, hind_eval c hc, hind_eval e he, hdiff]
    by_cases ha0 : a = x₀ <;> by_cases hb0 : b = x₀ <;>
      by_cases hc0 : c = x₀ <;> by_cases he0 : e = x₀
    · left; exact ⟨ha0.trans hc0.symm, hb0.trans he0.symm⟩
    · exfalso
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨e, mem_erase.mpr ⟨he0, he⟩⟩) heq_f
      simp [ind, ha0, hb0, hc0, he0] at h1
    · exfalso
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨c, mem_erase.mpr ⟨hc0, hc⟩⟩) heq_f
      simp [ind, ha0, hb0, hc0, he0] at h1
    · exfalso
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨c, mem_erase.mpr ⟨hc0, hc⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, zero_add, Finsupp.add_apply,
        Finsupp.single_apply, Subtype.mk.injEq, ite_true] at h1
      split_ifs at h1 <;> norm_num at h1
    · exfalso
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨b, mem_erase.mpr ⟨hb0, hb⟩⟩) heq_f
      simp [ind, ha0, hb0, hc0, he0] at h1
    · left
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨b, mem_erase.mpr ⟨hb0, hb⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, zero_add, Finsupp.single_apply,
        Subtype.mk.injEq, ite_true] at h1
      have hbe : b = e := by
        by_contra hne
        simp [Ne.symm hne] at h1
      exact ⟨ha0.trans hc0.symm, hbe⟩
    · right
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨b, mem_erase.mpr ⟨hb0, hb⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, zero_add, add_zero, Finsupp.single_apply,
        Subtype.mk.injEq, ite_true] at h1
      have hbc : b = c := by
        by_contra hne
        simp [Ne.symm hne] at h1
      exact ⟨ha0.trans he0.symm, hbc⟩
    · exfalso
      have hsum_coef := congrArg (fun g : X' →₀ ℝ => g.sum fun _ v => v) heq_f
      simp [ind, ha0, hb0, hc0, he0, Finsupp.sum_add_index'] at hsum_coef
    · exfalso
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨a, mem_erase.mpr ⟨ha0, ha⟩⟩) heq_f
      simp [ind, ha0, hb0, hc0, he0] at h1
    · right
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨a, mem_erase.mpr ⟨ha0, ha⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, zero_add, add_zero, Finsupp.single_apply,
        Subtype.mk.injEq, ite_true] at h1
      have hae : a = e := by
        by_contra hne
        simp [Ne.symm hne] at h1
      exact ⟨hae, hb0.trans hc0.symm⟩
    · left
      have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨a, mem_erase.mpr ⟨ha0, ha⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, add_zero, Finsupp.single_apply,
        Subtype.mk.injEq, ite_true] at h1
      have hac : a = c := by
        by_contra hne
        simp [Ne.symm hne] at h1
      exact ⟨hac, hb0.trans he0.symm⟩
    · exfalso
      have hsum_coef := congrArg (fun g : X' →₀ ℝ => g.sum fun _ v => v) heq_f
      simp [ind, ha0, hb0, hc0, he0, Finsupp.sum_add_index'] at hsum_coef
    · exfalso
      have hsum_coef := congrArg (fun g : X' →₀ ℝ => g.sum fun _ v => v) heq_f
      simp [ind, ha0, hb0, hc0, he0, Finsupp.sum_add_index'] at hsum_coef
    · exfalso
      have hsum_coef := congrArg (fun g : X' →₀ ℝ => g.sum fun _ v => v) heq_f
      simp [ind, ha0, hb0, hc0, he0, Finsupp.sum_add_index'] at hsum_coef
    · exfalso
      have hsum_coef := congrArg (fun g : X' →₀ ℝ => g.sum fun _ v => v) heq_f
      simp [ind, ha0, hb0, hc0, he0, Finsupp.sum_add_index'] at hsum_coef
    · have h1 := congrArg (fun g : X' →₀ ℝ => g ⟨a, mem_erase.mpr ⟨ha0, ha⟩⟩) heq_f
      simp only [ind, ha0, hb0, hc0, he0, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply,
        Subtype.mk.injEq, ite_true] at h1
      by_cases hac : c = a
      · left
        subst hac
        exact ⟨rfl, add_left_cancel hsum⟩
      · right
        have hae : e = a := by
          by_contra hne
          simp [hac, hne] at h1
          split_ifs at h1 <;> norm_num at h1
        subst hae
        exact ⟨rfl, by rw [add_comm] at hsum; exact add_right_cancel hsum⟩
  let D := X.image (fun x => x + x)
  let O := ((X ×ˢ X).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2
  have hDsub : D ⊆ X + X := fun z hz => by
    rcases mem_image.mp hz with ⟨x, hx, rfl⟩
    exact mem_add.mpr ⟨x, hx, x, hx, rfl⟩
  have hOsub : O ⊆ X + X := fun z hz => by
    rcases mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have h := (mem_filter.mp hab).1
    exact mem_add.mpr ⟨a, (mem_product.mp h).1, b, (mem_product.mp h).2, rfl⟩
  have hdisj : Disjoint D O := by
    rw [disjoint_left]
    intro z hzD hzO
    rcases mem_image.mp hzD with ⟨x, hx, rfl⟩
    rcases mem_image.mp hzO with ⟨⟨a, b⟩, hab, heq⟩
    have hmem := mem_product.mp (mem_filter.mp hab).1
    have hne := (mem_filter.mp hab).2
    rcases hadd_eq a hmem.1 b hmem.2 x hx x hx heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
  have hDcard : D.card = X.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    rcases hadd_eq x hx x hx y hy y hy hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hOcard : ((X ×ˢ X).filter fun p => p.1 ≠ p.2).card ≤ 2 * O.card := by
    let P := (X ×ˢ X).filter fun p => p.1 ≠ p.2
    calc
      P.card = ∑ s ∈ O, (P.filter fun p => p.1 + p.2 = s).card :=
        card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
      _ ≤ ∑ _s ∈ O, 2 := by
        apply sum_le_sum
        intro s hs
        rcases mem_image.mp hs with ⟨⟨a, b⟩, hab, rfl⟩
        have hsub : P.filter (fun p => p.1 + p.2 = a + b) ⊆ {(a, b), (b, a)} := by
          intro ⟨c, e⟩ hce
          have hP := (mem_filter.mp hce).1
          have heq := (mem_filter.mp hce).2
          have hceM := mem_product.mp (mem_filter.mp hP).1
          have habM := mem_product.mp (mem_filter.mp hab).1
          rcases hadd_eq c hceM.1 e hceM.2 a habM.1 b habM.2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        exact (card_le_card hsub).trans card_le_two
      _ = 2 * O.card := by simp [mul_comm]
  have hPcard : ((X ×ˢ X).filter fun p => p.1 ≠ p.2).card = X.card * (X.card - 1) := by
    have h1 : ((X ×ˢ X).filter fun p => p.1 ≠ p.2) = X.offDiag := by ext ⟨a, b⟩; simp [mem_offDiag, and_assoc]
    rw [h1, offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hunion : D.card + O.card ≤ (X + X).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hDsub hOsub)
  rw [hDcard, hcard] at hunion
  rw [hPcard, hcard, Nat.add_sub_cancel] at hOcard
  have hmul : (d + 1) * (d + 2) = 2 * (d + 1) + (d + 1) * d := by ring
  omega

/-- Freiman's Lemma in `ℝ^d`: `2 * (d + 1) * |X| ≤ 2 * |X + X| + d * (d + 1)`. -/
private lemma freiman_lemma :
    ∀ d : ℕ, ∀ X : Finset (Fin d → ℝ), affDim X = d →
      2 * (d + 1) * X.card ≤ 2 * (X + X).card + d * (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro X _
    have hcard : X.card ≤ 1 := by simpa using card_le_univ X
    by_cases hne : X.Nonempty
    · have h1 : X.card = 1 := le_antisymm hcard (card_pos.mpr hne)
      have hadd : 1 ≤ (X + X).card := card_pos.mpr (hne.add hne)
      omega
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      simp
  | succ d ih_d =>
    intro X
    induction hsz : X.card using Nat.strong_induction_on generalizing X with
    | h n ih_n =>
      intro hdim
      have hne : X.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        subst hempty
        have : affDim (∅ : Finset (Fin (d + 1) → ℝ)) = 0 := by
          have h0 : diffSpan (∅ : Finset (Fin (d + 1) → ℝ)) = ⊥ := by
            rw [diffSpan, empty_product, image_empty, Finset.coe_empty, Submodule.span_empty]
          rw [affDim, h0, finrank_bot]
        omega
      have hge : d + 2 ≤ X.card := by
        have := affDim_le_card_sub_one hne
        omega
      by_cases hbase : X.card = d + 2
      · have h := freiman_base_card hbase hdim
        rw [← hsz, hbase]
        have : 2 * (d + 1 + 1) * (d + 2) = (d + 1 + 1) * (d + 1 + 2) + (d + 1) * (d + 1 + 1) := by ring
        omega
      · have hgt : d + 2 < X.card := by omega
        obtain ⟨v, hv, hv_max⟩ := X.exists_max_image (fun x => dot x x) hne
        let X' := X.erase v
        have hX'_card : X'.card = X.card - 1 := card_erase_of_mem hv
        have hX'_ne : X'.Nonempty := card_pos.mp (by omega)
        have hsep : ∀ x ∈ X', dot v (x - v) < 0 := by
          intro x hx
          have hxX : x ∈ X := (mem_erase.mp hx).2
          have hne_vx : v - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hx).1)
          have hpos : 0 < dot (v - x) (v - x) := dot_self_pos hne_vx
          have hexp : dot (v - x) (v - x) = dot v v - 2 * dot v x + dot x x := by
            rw [dot_sub_right, dot_sub_left, dot_sub_left, dot_comm x v]; ring
          have hle : dot x x ≤ dot v v := hv_max x hxX
          rw [dot_sub_right]
          linarith
        have hdim_le : affDim X' ≤ d + 1 := by
          simpa [affDim] using Submodule.finrank_le (diffSpan X')
        by_cases hdim_full : affDim X' = d + 1
        · let Y := X'.image (· - v)
          have hspanY : Submodule.span ℝ (Y : Set (Fin (d + 1) → ℝ)) = ⊤ := by
            have htop : diffSpan X' = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim_full)
            apply le_antisymm le_top
            rw [← htop]
            apply Submodule.span_le.mpr
            intro z hz
            rw [mem_coe, mem_image] at hz
            rcases hz with ⟨⟨a, b⟩, hab, rfl⟩
            rw [mem_product] at hab
            have h1 : a - v ∈ Submodule.span ℝ (Y : Set (Fin (d + 1) → ℝ)) :=
              Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨a, hab.1, rfl⟩)
            have h2 : b - v ∈ Submodule.span ℝ (Y : Set (Fin (d + 1) → ℝ)) :=
              Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨b, hab.2, rfl⟩)
            have heq : a - b = (a - v) - (b - v) := by abel
            rw [heq]; exact Submodule.sub_mem _ h1 h2
          have hnegY : ∀ y ∈ Y, dot v y < 0 := fun y hy => by
            rcases mem_image.mp hy with ⟨x, hx, rfl⟩; exact hsep x hx
          obtain ⟨u, hu_le, hu_card⟩ := visible_facet hspanY hnegY
          let F := X'.filter fun x => dot u (x - v) = -1
          have hF_card : d + 1 ≤ F.card := by
            have hmap : Y.filter (fun y => dot u y = -1) = F.image (· - v) := by
              ext y; simp only [Y, F, mem_filter, mem_image]
              exact ⟨fun ⟨⟨x, hx, hxy⟩, hd⟩ => ⟨x, ⟨hx, hxy ▸ hd⟩, hxy⟩,
                fun ⟨x, ⟨hx, hd⟩, hxy⟩ => ⟨⟨x, hx, hxy⟩, hxy ▸ hd⟩⟩
            rw [hmap, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)] at hu_card
            exact hu_card
          have hux_le : ∀ x ∈ X', dot u x ≤ dot u v - 1 := fun x hx => by
            have h := hu_le (x - v) (mem_image_of_mem _ hx)
            rw [dot_sub_right] at h; linarith
          let S_old := X' + X'
          let S_mid := F.image (v + ·)
          let S_top : Finset (Fin (d + 1) → ℝ) := {v + v}
          have hsub1 : S_old ⊆ X + X := add_subset_add (erase_subset v X) (erase_subset v X)
          have hsub2 : S_mid ⊆ X + X := fun z hz => by
            rcases mem_image.mp hz with ⟨x, hx, rfl⟩
            exact mem_add.mpr ⟨v, hv, x, (mem_erase.mp (mem_filter.mp hx).1).2, rfl⟩
          have hsub3 : S_top ⊆ X + X := fun z hz => by
            rw [mem_singleton.mp hz]; exact mem_add.mpr ⟨v, hv, v, hv, rfl⟩
          have hdisj12 : Disjoint S_old S_mid := by
            rw [disjoint_left]; intro z h1 h2
            rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
            rcases mem_image.mp h2 with ⟨x, hx, heq⟩
            have hxm := (mem_filter.mp hx).2; rw [dot_sub_right] at hxm
            have hd := congrArg (dot u) heq; rw [dot_add_right, dot_add_right] at hd
            linarith [hux_le a ha, hux_le b hb]
          have hdisj13 : Disjoint S_old S_top := by
            rw [disjoint_left]; intro z h1 h3
            rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
            have hd := congrArg (dot u) (mem_singleton.mp h3); rw [dot_add_right, dot_add_right] at hd
            linarith [hux_le a ha, hux_le b hb]
          have hdisj23 : Disjoint S_mid S_top := by
            rw [disjoint_left]; intro z h2 h3
            rcases mem_image.mp h2 with ⟨x, hx, rfl⟩
            have hxm := (mem_filter.mp hx).2; rw [dot_sub_right] at hxm
            have hd := congrArg (dot u) (mem_singleton.mp h3); rw [dot_add_right, dot_add_right] at hd
            linarith
          have hcard_sum : S_old.card + F.card + 1 ≤ (X + X).card := by
            have hd1 : Disjoint (S_old ∪ S_mid) S_top := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
            have hmid : S_mid.card = F.card := card_image_of_injective F (add_right_injective v)
            calc
              S_old.card + F.card + 1 = (S_old ∪ S_mid).card + S_top.card := by
                rw [card_union_of_disjoint hdisj12, hmid, card_singleton]
              _ = (S_old ∪ S_mid ∪ S_top).card := (card_union_of_disjoint hd1).symm
              _ ≤ (X + X).card := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
          have hih := ih_n X'.card (by omega) X' rfl hdim_full
          dsimp only [S_old] at hcard_sum
          have hstep : 2 * (d + 1 + 1) * n = 2 * (d + 1 + 1) * X'.card + 2 * (d + 1 + 1) := by
            have hn : n = X'.card + 1 := by omega
            rw [hn]; ring
          omega
        · have hdim_X' : affDim X' = d := by
            have := affDim_le_erase_add_one hv hX'_ne
            change affDim X ≤ affDim X' + 1 at this
            omega
          have hlt_d1 : Module.finrank ℝ (diffSpan X') < d + 1 := by
            change affDim X' < d + 1; omega
          obtain ⟨w0, hw0_ne, hw0_orth⟩ := exists_orth_ne_zero (diffSpan X') hlt_d1
          obtain ⟨x₀, hx₀⟩ := hX'_ne
          have hconst : ∀ x ∈ X', dot w0 x = dot w0 x₀ := fun x hx => by
            have := hw0_orth (x - x₀) (sub_mem_diffSpan hx hx₀)
            rw [dot_sub_right] at this; linarith
          have hv_ne_c : dot w0 v ≠ dot w0 x₀ := by
            intro heq
            have htop : diffSpan X = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)
            have h0 : ∀ z ∈ diffSpan X, dot w0 z = 0 := by
              rw [diffSpan_eq_span_sub (mem_erase.mp hx₀).2]
              intro z hz
              induction hz using Submodule.span_induction with
              | mem u hu =>
                rw [mem_coe, mem_image] at hu; rcases hu with ⟨a, ha, rfl⟩
                rw [dot_sub_right]
                by_cases hav : a = v
                · subst hav; linarith
                · linarith [hconst a (mem_erase.mpr ⟨hav, ha⟩)]
              | zero => simp [dot]
              | add a b _ _ ha hb => rw [dot_add_right, ha, hb, add_zero]
              | smul a b _ hb => rw [dot_smul_right, hb, mul_zero]
            exact hw0_ne (dot_self_eq_zero.mp (h0 w0 (by rw [htop]; trivial)))
          obtain ⟨w, hw_const, hw_gt⟩ :
              ∃ w : Fin (d + 1) → ℝ, (∀ x ∈ X', dot w x = dot w x₀) ∧ dot w x₀ < dot w v := by
            rcases lt_or_gt_of_ne hv_ne_c with hlt | hgt
            · exact ⟨-w0, fun x hx => by rw [dot_neg_left, dot_neg_left, hconst x hx],
                by rw [dot_neg_left, dot_neg_left]; linarith⟩
            · exact ⟨w0, hconst, hgt⟩
          let S_old := X' + X'
          let S_mid := X'.image (v + ·)
          let S_top : Finset (Fin (d + 1) → ℝ) := {v + v}
          have hsub1 : S_old ⊆ X + X := add_subset_add (erase_subset v X) (erase_subset v X)
          have hsub2 : S_mid ⊆ X + X := fun z hz => by
            rcases mem_image.mp hz with ⟨x, hx, rfl⟩
            exact mem_add.mpr ⟨v, hv, x, (mem_erase.mp hx).2, rfl⟩
          have hsub3 : S_top ⊆ X + X := fun z hz => by
            rw [mem_singleton.mp hz]; exact mem_add.mpr ⟨v, hv, v, hv, rfl⟩
          have hdisj12 : Disjoint S_old S_mid := by
            rw [disjoint_left]; intro z h1 h2
            rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
            rcases mem_image.mp h2 with ⟨x, hx, heq⟩
            have hd := congrArg (dot w) heq
            rw [dot_add_right, dot_add_right, hw_const a ha, hw_const b hb, hw_const x hx] at hd
            linarith
          have hdisj13 : Disjoint S_old S_top := by
            rw [disjoint_left]; intro z h1 h3
            rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
            have hd := congrArg (dot w) (mem_singleton.mp h3)
            rw [dot_add_right, dot_add_right, hw_const a ha, hw_const b hb] at hd
            linarith
          have hdisj23 : Disjoint S_mid S_top := by
            rw [disjoint_left]; intro z h2 h3
            rcases mem_image.mp h2 with ⟨x, hx, rfl⟩
            have hd := congrArg (dot w) (mem_singleton.mp h3)
            rw [dot_add_right, dot_add_right, hw_const x hx] at hd
            linarith
          have hcard_sum : S_old.card + X'.card + 1 ≤ (X + X).card := by
            have hd1 : Disjoint (S_old ∪ S_mid) S_top := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
            have hmid : S_mid.card = X'.card := card_image_of_injective X' (add_right_injective v)
            calc
              S_old.card + X'.card + 1 = (S_old ∪ S_mid).card + S_top.card := by
                rw [card_union_of_disjoint hdisj12, hmid, card_singleton]
              _ = (S_old ∪ S_mid ∪ S_top).card := (card_union_of_disjoint hd1).symm
              _ ≤ (X + X).card := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
          let e : diffSpan X' ≃ₗ[ℝ] (Fin d → ℝ) :=
            LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; exact hdim_X')
          let f : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun x =>
            if hx : x - x₀ ∈ diffSpan X' then e ⟨x - x₀, hx⟩ else 0
          let Z : Finset (Fin d → ℝ) := X'.image f
          have hf_inj : Set.InjOn f (X' : Set (Fin (d + 1) → ℝ)) := by
            intro a ha b hb hab
            have ha' : a - x₀ ∈ diffSpan X' := sub_mem_diffSpan ha hx₀
            have hb' : b - x₀ ∈ diffSpan X' := sub_mem_diffSpan hb hx₀
            simp only [f, ha', hb', ↓reduceDIte] at hab
            exact sub_left_inj.mp (congrArg Subtype.val (e.injective hab))
          have hZ_card : Z.card = X'.card := card_image_of_injOn hf_inj
          have hZ_add : (Z + Z).card ≤ (X' + X').card := by
            have hsub : Z + Z ⊆ (X' + X').image (fun z =>
                if hz : z - (x₀ + x₀) ∈ diffSpan X' then e ⟨z - (x₀ + x₀), hz⟩ else 0) := by
              intro w hw
              rcases mem_add.mp hw with ⟨u, hu, u', hu', rfl⟩
              rcases mem_image.mp hu with ⟨a, ha, rfl⟩
              rcases mem_image.mp hu' with ⟨b, hb, rfl⟩
              have ha' : a - x₀ ∈ diffSpan X' := sub_mem_diffSpan ha hx₀
              have hb' : b - x₀ ∈ diffSpan X' := sub_mem_diffSpan hb hx₀
              have hab' : (a + b) - (x₀ + x₀) ∈ diffSpan X' := by
                have : (a + b) - (x₀ + x₀) = (a - x₀) + (b - x₀) := by abel
                rw [this]; exact Submodule.add_mem _ ha' hb'
              refine mem_image.mpr ⟨a + b, mem_add.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
              simp only [f, ha', hb', hab', ↓reduceDIte]
              rw [← map_add]; congr 1; ext; dsimp; abel
            exact (card_le_card hsub).trans card_image_le
          have hZ_dim : affDim Z = d := by
            have htop : diffSpan Z = ⊤ := by
              rw [eq_top_iff]
              intro y _
              obtain ⟨⟨v', hv'⟩, rfl⟩ := e.surjective y
              rw [diffSpan_eq_span_sub hx₀] at hv'
              induction hv' using Submodule.span_induction with
              | mem u hu =>
                rw [mem_coe, mem_image] at hu
                rcases hu with ⟨a, ha, rfl⟩
                have ha' : a - x₀ ∈ diffSpan X' := sub_mem_diffSpan ha hx₀
                have hx0' : x₀ - x₀ ∈ diffSpan X' := by rw [sub_self]; exact Submodule.zero_mem _
                have hfa : f a ∈ Z := mem_image_of_mem f ha
                have hfx0 : f x₀ ∈ Z := mem_image_of_mem f hx₀
                have hdiff : f a - f x₀ = e ⟨a - x₀, ha'⟩ := by
                  simp only [f, ha', hx0', ↓reduceDIte]
                  have : (⟨x₀ - x₀, hx0'⟩ : diffSpan X') = 0 := by ext; simp
                  rw [this, map_zero, sub_zero]
                rw [← hdiff]
                exact sub_mem_diffSpan hfa hfx0
              | zero =>
                have h0 : (⟨0, Submodule.zero_mem _⟩ : diffSpan X') = 0 := rfl
                rw [h0, map_zero]; exact Submodule.zero_mem _
              | add a b ha_m hb_m ha_ih hb_ih =>
                rw [← diffSpan_eq_span_sub hx₀] at ha_m hb_m
                have : (⟨a + b, Submodule.add_mem _ ha_m hb_m⟩ : diffSpan X') =
                    ⟨a, ha_m⟩ + ⟨b, hb_m⟩ := rfl
                rw [this, map_add]
                exact Submodule.add_mem _ (ha_ih ha_m trivial) (hb_ih hb_m trivial)
              | smul t a ha_m ha_ih =>
                rw [← diffSpan_eq_span_sub hx₀] at ha_m
                have : (⟨t • a, Submodule.smul_mem _ t ha_m⟩ : diffSpan X') =
                    t • ⟨a, ha_m⟩ := rfl
                rw [this, map_smul]
                exact Submodule.smul_mem _ t (ha_ih ha_m trivial)
            rw [affDim, htop, finrank_top, Module.finrank_fin_fun]
          have hih := ih_d Z hZ_dim
          rw [hZ_card] at hih
          dsimp only [S_old] at hcard_sum
          have hstep : 2 * (d + 1 + 1) * n = 2 * (d + 1) * X'.card + 2 * X'.card + 2 * (d + 1 + 1) := by
            have hn : n = X'.card + 1 := by omega
            rw [hn]; ring
          have hquad : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
          omega

/-- Ruzsa's asymmetric 2D lemma: `|B| + 2 * |A| ≤ |A + B| + 3` for `A ⊆ B ⊆ ℝ^2`, `A ≠ ∅`, `affDim B = 2`. -/
private lemma ruzsa_2d :
    ∀ n : ℕ, ∀ B A : Finset (Fin 2 → ℝ), B.card = n → A ⊆ B → A.Nonempty → affDim B = 2 →
      B.card + 2 * A.card ≤ (A + B).card + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B A hBn hAB hAne hBdim
    by_cases hA1 : A.card = 1
    · obtain ⟨a, ha⟩ := hAne
      have hle : B.card ≤ (A + B).card := by
        have hsub : B.image (a + ·) ⊆ A + B := fun z hz => by
          rcases mem_image.mp hz with ⟨b, hb, rfl⟩
          exact mem_add.mpr ⟨a, ha, b, hb, rfl⟩
        rw [← card_image_of_injective B (add_right_injective a)]
        exact card_le_card hsub
      omega
    by_cases hAdim : affDim A ≤ 1
    · have hlt2 : Module.finrank ℝ (diffSpan A) < 2 := by change affDim A < 2; omega
      obtain ⟨w, hw_ne, hw_orth⟩ := exists_orth_ne_zero (diffSpan A) hlt2
      have ⟨a₀, ha₀⟩ := hAne
      have hAconst : ∀ a ∈ A, dot w a = dot w a₀ := fun a ha => by
        have := hw_orth (a - a₀) (sub_mem_diffSpan ha ha₀)
        rw [dot_sub_right] at this; linarith
      let vals := B.image (dot w)
      have hvals_ge2 : 2 ≤ vals.card := by
        by_contra hlt
        have hBne : B.Nonempty := Finset.Nonempty.mono hAB hAne
        have h1 : vals.card = 1 := le_antisymm (by omega) (card_pos.mpr (hBne.image _))
        obtain ⟨c, hc⟩ := card_eq_one.mp h1
        have hBconst : ∀ b ∈ B, dot w b = c := fun b hb =>
          mem_singleton.mp (hc ▸ mem_image_of_mem (dot w) hb)
        have htop : diffSpan B = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hBdim)
        have h0 : ∀ z ∈ diffSpan B, dot w z = 0 := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem u hu =>
            rw [mem_coe, mem_image] at hu; rcases hu with ⟨⟨x, y⟩, hxy, rfl⟩
            rw [mem_product] at hxy
            rw [dot_sub_right, hBconst x hxy.1, hBconst y hxy.2, sub_self]
          | zero => simp [dot]
          | add x y _ _ hx hy => rw [dot_add_right, hx, hy, add_zero]
          | smul t x _ hx => rw [dot_smul_right, hx, mul_zero]
        exact hw_ne (dot_self_eq_zero.mp (h0 w (by rw [htop]; trivial)))
      have hdisj : (vals : Set ℝ).PairwiseDisjoint (fun c => A + B.filter (fun b => dot w b = c)) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, disjoint_left]; intro z hz1 hz2
        rcases mem_add.mp hz1 with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
        rcases mem_add.mp hz2 with ⟨a₂, ha₂, b₂, hb₂, heq⟩
        have hd := congrArg (dot w) heq
        rw [dot_add_right, dot_add_right, hAconst a₁ ha₁, hAconst a₂ ha₂,
          (mem_filter.mp hb₁).2, (mem_filter.mp hb₂).2] at hd
        exact hne (by linarith)
      have hsub : vals.biUnion (fun c => A + B.filter (fun b => dot w b = c)) ⊆ A + B := by
        intro z hz
        rcases mem_biUnion.mp hz with ⟨c, _, hzc⟩
        exact add_subset_add Subset.rfl (filter_subset _ B) hzc
      have hsum_ge : ∑ c ∈ vals, (A.card + (B.filter (fun b => dot w b = c)).card - 1) ≤ (A + B).card := by
        calc
          ∑ c ∈ vals, (A.card + (B.filter (fun b => dot w b = c)).card - 1)
            ≤ ∑ c ∈ vals, (A + B.filter (fun b => dot w b = c)).card := by
              apply sum_le_sum
              intro c hc
              rcases mem_image.mp hc with ⟨b, hb, rfl⟩
              exact card_add_ge_add_sub_one hAne ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
          _ = (vals.biUnion (fun c => A + B.filter (fun b => dot w b = c))).card :=
              (card_biUnion hdisj).symm
          _ ≤ (A + B).card := card_le_card hsub
      have hBpart : ∑ c ∈ vals, (B.filter (fun b => dot w b = c)).card = B.card :=
        (card_eq_sum_card_fiberwise (f := dot w) fun b hb => mem_image_of_mem _ hb).symm
      have h1 : vals.card * (A.card - 1) + B.card ≤
          ∑ c ∈ vals, (A.card + (B.filter (fun b => dot w b = c)).card - 1) := by
        have hposA : 1 ≤ A.card := card_pos.mpr hAne
        have heq : ∀ c ∈ vals, A.card + (B.filter (fun b => dot w b = c)).card - 1 =
            (A.card - 1) + (B.filter (fun b => dot w b = c)).card := fun c _ => by omega
        rw [sum_congr rfl heq, sum_add_distrib, sum_const, smul_eq_mul, hBpart]
      have hmul : 2 * (A.card - 1) ≤ vals.card * (A.card - 1) := Nat.mul_le_mul_right _ hvals_ge2
      omega
    · have hAdim2 : affDim A = 2 := by
        have hle : affDim A ≤ 2 := by simpa [affDim] using Submodule.finrank_le (diffSpan A)
        omega
      by_cases hABeq : A = B
      · subst hABeq
        have h := freiman_lemma 2 A hBdim
        omega
      · have hA_lt_B : A.card < B.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hABeq⟩)
        have hBne : B.Nonempty := Finset.Nonempty.mono hAB hAne
        obtain ⟨v, hvB, hv_max⟩ := B.exists_max_image (fun x => dot x x) hBne
        let B' := B.erase v
        have hB'_card : B'.card = B.card - 1 := card_erase_of_mem hvB
        have hB'_lt : B'.card < n := by omega
        have hsep : ∀ x ∈ B', dot v (x - v) < 0 := by
          intro x hx
          have hxB : x ∈ B := (mem_erase.mp hx).2
          have hne_vx : v - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hx).1)
          have hpos : 0 < dot (v - x) (v - x) := dot_self_pos hne_vx
          have hexp : dot (v - x) (v - x) = dot v v - 2 * dot v x + dot x x := by
            rw [dot_sub_right, dot_sub_left, dot_sub_left, dot_comm x v]; ring
          have hle := hv_max x hxB
          rw [dot_sub_right]; linarith
        by_cases hvA : v ∈ A
        · let A' := A.erase v
          have hA'_card : A'.card = A.card - 1 := card_erase_of_mem hvA
          have hA'_ne : A'.Nonempty := card_pos.mp (by have := hAne.card_pos; omega)
          have hA'B' : A' ⊆ B' := erase_subset_erase v hAB
          have hB'_ne : B'.Nonempty := Finset.Nonempty.mono hA'B' hA'_ne
          by_cases hB'dim : affDim B' = 2
          · let Y := B'.image (· - v)
            have hspanY : Submodule.span ℝ (Y : Set (Fin 2 → ℝ)) = ⊤ := by
              have htop : diffSpan B' = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hB'dim)
              apply le_antisymm le_top
              rw [← htop]
              apply Submodule.span_le.mpr
              intro z hz
              rw [mem_coe, mem_image] at hz; rcases hz with ⟨⟨a, b⟩, hab, rfl⟩
              rw [mem_product] at hab
              have h1 : a - v ∈ Submodule.span ℝ (Y : Set (Fin 2 → ℝ)) :=
                Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨a, hab.1, rfl⟩)
              have h2 : b - v ∈ Submodule.span ℝ (Y : Set (Fin 2 → ℝ)) :=
                Submodule.subset_span (by rw [mem_coe, mem_image]; exact ⟨b, hab.2, rfl⟩)
              have heq : a - b = (a - v) - (b - v) := by abel
              rw [heq]; exact Submodule.sub_mem _ h1 h2
            have hnegY : ∀ y ∈ Y, dot v y < 0 := fun y hy => by
              rcases mem_image.mp hy with ⟨x, hx, rfl⟩; exact hsep x hx
            obtain ⟨u, hu_le, hu_card⟩ := visible_facet hspanY hnegY
            let F := B'.filter fun x => dot u (x - v) = -1
            have hF_card : 2 ≤ F.card := by
              have hmap : Y.filter (fun y => dot u y = -1) = F.image (· - v) := by
                ext y; simp only [Y, F, mem_filter, mem_image]
                exact ⟨fun ⟨⟨x, hx, hxy⟩, hd⟩ => ⟨x, ⟨hx, hxy ▸ hd⟩, hxy⟩,
                  fun ⟨x, ⟨hx, hd⟩, hxy⟩ => ⟨⟨x, hx, hxy⟩, hxy ▸ hd⟩⟩
              rw [hmap, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)] at hu_card
              exact hu_card
            have hux_le : ∀ x ∈ B', dot u x ≤ dot u v - 1 := fun x hx => by
              have h := hu_le (x - v) (mem_image_of_mem _ hx)
              rw [dot_sub_right] at h; linarith
            let S_old := A' + B'
            let S_mid := F.image (v + ·)
            let S_top : Finset (Fin 2 → ℝ) := {v + v}
            have hsub1 : S_old ⊆ A + B := add_subset_add (erase_subset v A) (erase_subset v B)
            have hsub2 : S_mid ⊆ A + B := fun z hz => by
              rcases mem_image.mp hz with ⟨x, hx, rfl⟩
              exact mem_add.mpr ⟨v, hvA, x, (mem_erase.mp (mem_filter.mp hx).1).2, rfl⟩
            have hsub3 : S_top ⊆ A + B := fun z hz => by
              rw [mem_singleton.mp hz]; exact mem_add.mpr ⟨v, hvA, v, hvB, rfl⟩
            have hdisj12 : Disjoint S_old S_mid := by
              rw [disjoint_left]; intro z h1 h2
              rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
              rcases mem_image.mp h2 with ⟨x, hx, heq⟩
              have hxm := (mem_filter.mp hx).2; rw [dot_sub_right] at hxm
              have hd := congrArg (dot u) heq; rw [dot_add_right, dot_add_right] at hd
              linarith [hux_le a (hA'B' ha), hux_le b hb]
            have hdisj13 : Disjoint S_old S_top := by
              rw [disjoint_left]; intro z h1 h3
              rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
              have hd := congrArg (dot u) (mem_singleton.mp h3); rw [dot_add_right, dot_add_right] at hd
              linarith [hux_le a (hA'B' ha), hux_le b hb]
            have hdisj23 : Disjoint S_mid S_top := by
              rw [disjoint_left]; intro z h2 h3
              rcases mem_image.mp h2 with ⟨x, hx, rfl⟩
              have hxm := (mem_filter.mp hx).2; rw [dot_sub_right] at hxm
              have hd := congrArg (dot u) (mem_singleton.mp h3); rw [dot_add_right, dot_add_right] at hd
              linarith
            have hcard_sum : S_old.card + F.card + 1 ≤ (A + B).card := by
              have hd1 : Disjoint (S_old ∪ S_mid) S_top := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
              have hmid : S_mid.card = F.card := card_image_of_injective F (add_right_injective v)
              calc
                S_old.card + F.card + 1 = (S_old ∪ S_mid).card + S_top.card := by
                  rw [card_union_of_disjoint hdisj12, hmid, card_singleton]
                _ = (S_old ∪ S_mid ∪ S_top).card := (card_union_of_disjoint hd1).symm
                _ ≤ (A + B).card := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
            have hih := ih B'.card hB'_lt B' A' rfl hA'B' hA'_ne hB'dim
            dsimp only [S_old] at hcard_sum
            omega
          · have hdim_le : affDim B' ≤ 2 := by simpa [affDim] using Submodule.finrank_le (diffSpan B')
            have hlt2 : Module.finrank ℝ (diffSpan B') < 2 := by change affDim B' < 2; omega
            obtain ⟨w0, hw0_ne, hw0_orth⟩ := exists_orth_ne_zero (diffSpan B') hlt2
            obtain ⟨b₀, hb₀⟩ := hB'_ne
            have hconst : ∀ x ∈ B', dot w0 x = dot w0 b₀ := fun x hx => by
              have := hw0_orth (x - b₀) (sub_mem_diffSpan hx hb₀)
              rw [dot_sub_right] at this; linarith
            have hv_ne_c : dot w0 v ≠ dot w0 b₀ := by
              intro heq
              have htop : diffSpan B = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hBdim)
              have h0 : ∀ z ∈ diffSpan B, dot w0 z = 0 := by
                rw [diffSpan_eq_span_sub (mem_erase.mp hb₀).2]
                intro z hz
                induction hz using Submodule.span_induction with
                | mem u hu =>
                  rw [mem_coe, mem_image] at hu; rcases hu with ⟨a, ha, rfl⟩
                  rw [dot_sub_right]
                  by_cases hav : a = v
                  · subst hav; linarith
                  · linarith [hconst a (mem_erase.mpr ⟨hav, ha⟩)]
                | zero => simp [dot]
                | add x y _ _ hx hy => rw [dot_add_right, hx, hy, add_zero]
                | smul t x _ hx => rw [dot_smul_right, hx, mul_zero]
              exact hw0_ne (dot_self_eq_zero.mp (h0 w0 (by rw [htop]; trivial)))
            obtain ⟨w, hw_const, hw_gt⟩ :
                ∃ w : Fin 2 → ℝ, (∀ x ∈ B', dot w x = dot w b₀) ∧ dot w b₀ < dot w v := by
              rcases lt_or_gt_of_ne hv_ne_c with hlt | hgt
              · exact ⟨-w0, fun x hx => by rw [dot_neg_left, dot_neg_left, hconst x hx],
                  by rw [dot_neg_left, dot_neg_left]; linarith⟩
              · exact ⟨w0, hconst, hgt⟩
            let S_old := A' + B'
            let S_mid := B'.image (v + ·)
            let S_top : Finset (Fin 2 → ℝ) := {v + v}
            have hsub1 : S_old ⊆ A + B := add_subset_add (erase_subset v A) (erase_subset v B)
            have hsub2 : S_mid ⊆ A + B := fun z hz => by
              rcases mem_image.mp hz with ⟨x, hx, rfl⟩
              exact mem_add.mpr ⟨v, hvA, x, (mem_erase.mp hx).2, rfl⟩
            have hsub3 : S_top ⊆ A + B := fun z hz => by
              rw [mem_singleton.mp hz]; exact mem_add.mpr ⟨v, hvA, v, hvB, rfl⟩
            have hdisj12 : Disjoint S_old S_mid := by
              rw [disjoint_left]; intro z h1 h2
              rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
              rcases mem_image.mp h2 with ⟨x, hx, heq⟩
              have hd := congrArg (dot w) heq
              rw [dot_add_right, dot_add_right, hw_const a (hA'B' ha), hw_const b hb, hw_const x hx] at hd
              linarith
            have hdisj13 : Disjoint S_old S_top := by
              rw [disjoint_left]; intro z h1 h3
              rcases mem_add.mp h1 with ⟨a, ha, b, hb, rfl⟩
              have hd := congrArg (dot w) (mem_singleton.mp h3)
              rw [dot_add_right, dot_add_right, hw_const a (hA'B' ha), hw_const b hb] at hd
              linarith
            have hdisj23 : Disjoint S_mid S_top := by
              rw [disjoint_left]; intro z h2 h3
              rcases mem_image.mp h2 with ⟨x, hx, rfl⟩
              have hd := congrArg (dot w) (mem_singleton.mp h3)
              rw [dot_add_right, dot_add_right, hw_const x hx] at hd
              linarith
            have hcard_sum : S_old.card + B'.card + 1 ≤ (A + B).card := by
              have hd1 : Disjoint (S_old ∪ S_mid) S_top := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
              have hmid : S_mid.card = B'.card := card_image_of_injective B' (add_right_injective v)
              calc
                S_old.card + B'.card + 1 = (S_old ∪ S_mid).card + S_top.card := by
                  rw [card_union_of_disjoint hdisj12, hmid, card_singleton]
                _ = (S_old ∪ S_mid ∪ S_top).card := (card_union_of_disjoint hd1).symm
                _ ≤ (A + B).card := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
            have h1d := card_add_ge_add_sub_one hA'_ne (Finset.Nonempty.mono hA'B' hA'_ne)
            have hA'leB' : A'.card ≤ B'.card := card_le_card hA'B'
            dsimp only [S_old] at hcard_sum
            omega
        · have hAB' : A ⊆ B' := fun a ha => mem_erase.mpr ⟨fun h => hvA (h ▸ ha), hAB ha⟩
          have hB'dim : affDim B' = 2 := by
            have hle : affDim B' ≤ 2 := by simpa [affDim] using Submodule.finrank_le (diffSpan B')
            have hge : 2 ≤ affDim B' := by
              calc 2 = affDim A := hAdim2.symm
                _ ≤ affDim B' := Submodule.finrank_mono (diffSpan_mono hAB')
            omega
          obtain ⟨a_max, ha_max, ha_max_spec⟩ := A.exists_max_image (fun a => dot v a) hAne
          have hnew : a_max + v ∉ A + B' := by
            intro hmem
            rcases mem_add.mp hmem with ⟨a, ha, b, hb, heq⟩
            have hd := congrArg (dot v) heq
            rw [dot_add_right, dot_add_right] at hd
            have h1 : dot v a ≤ dot v a_max := ha_max_spec a ha
            have h2 : dot v b < dot v v := by
              have := hsep b hb; rw [dot_sub_right] at this; linarith
            linarith
          have hsub : insert (a_max + v) (A + B') ⊆ A + B :=
            insert_subset (mem_add.mpr ⟨a_max, ha_max, v, hvB, rfl⟩)
              (add_subset_add Subset.rfl (erase_subset v B))
          have hstep : (A + B').card + 1 ≤ (A + B).card := by
            rw [← card_insert_of_notMem hnew]
            exact card_le_card hsub
          have hih := ih B'.card hB'_lt B' A rfl hAB' hAne hB'dim
          omega

/- ### Section 3: 3D Hyperplane Theorem for Doubling ≤ 4 -/

private lemma exists_popular_diff {d : ℕ} {X : Finset (Fin d → ℝ)}
    (hX_ge : 5 ≤ X.card) (hdoubl : (X + X).card ≤ 4 * X.card) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧
      X.card ≤ 4 * (X.filter fun x => x + v ∈ X).card + 4 := by
  let S := X + X
  have hsum_r : ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card = X.card ^ 2 := by
    rw [← card_eq_sum_card_fiberwise (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2)
      (fun p hp => mem_add.mpr ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, rfl⟩)]
    rw [card_product, sq]
  have hcs : (X.card ^ 2) ^ 2 ≤ S.card * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2 := by
    have hR : ((∑ s ∈ S, (((X ×ˢ X).filter fun p => p.1 + p.2 = s).card : ℝ)) ^ 2) ≤
        (S.card : ℝ) * ∑ s ∈ S, (((X ×ˢ X).filter fun p => p.1 + p.2 = s).card : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun s => (((X ×ˢ X).filter fun p => p.1 + p.2 = s).card : ℝ))
    have hnat : (∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card) ^ 2 ≤
        S.card * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2 := by
      exact_mod_cast hR
    rwa [hsum_r] at hnat
  let Q := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hQ_eq_sum : Q.card = ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2 := by
    have h1 := card_eq_sum_card_fiberwise (s := Q) (t := S)
      (f := fun q => q.1.1 + q.1.2)
      (fun q hq => by
        have hmem := (mem_product.mp (mem_filter.mp hq).1).1
        exact mem_add.mpr ⟨q.1.1, (mem_product.mp hmem).1, q.1.2, (mem_product.mp hmem).2, rfl⟩)
    rw [h1]
    apply sum_congr rfl
    intro s _
    rw [sq, ← card_product]
    congr 1
    ext ⟨p1, p2⟩
    simp only [Q, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩
      exact ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩
    · rintro ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩
  let D := X - X
  have hQ_eq_diff : Q.card = ∑ v ∈ D, (X.filter fun x => x + v ∈ X).card ^ 2 := by
    have h1 := card_eq_sum_card_fiberwise (s := Q) (t := D)
      (f := fun q => q.2.1 - q.1.1)
      (fun q hq => by
        have hmem := mem_product.mp (mem_filter.mp hq).1
        exact mem_sub.mpr ⟨q.2.1, (mem_product.mp hmem.2).1, q.1.1, (mem_product.mp hmem.1).1, rfl⟩)
    rw [h1]
    apply sum_congr rfl
    intro v _
    rw [sq, ← card_product]
    apply Finset.card_bij (fun q _ => (q.1.1, q.2.2))
    · intro q hq
      have hQ' := (mem_filter.mp hq).1
      have hv := (mem_filter.mp hq).2
      have hmem := mem_product.mp (mem_filter.mp hQ').1
      have heq := (mem_filter.mp hQ').2
      have h1 : q.1.1 + v = q.2.1 := by rw [← hv]; abel
      have h2 : q.2.2 + v = q.1.2 := by
        have : q.2.2 + (q.2.1 - q.1.1) = q.1.2 := by
          have hsub : q.2.2 + q.2.1 - q.1.1 = q.1.2 := by
            rw [add_comm q.2.2 q.2.1, ← heq, add_sub_cancel_left]
          simpa [add_sub_assoc] using hsub
        rwa [hv] at this
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hmem.1).1, h1 ▸ (mem_product.mp hmem.2).1⟩,
        mem_filter.mpr ⟨(mem_product.mp hmem.2).2, h2 ▸ (mem_product.mp hmem.1).2⟩⟩
    · intro q₁ hq₁ q₂ hq₂ hpair
      have hv₁ := (mem_filter.mp hq₁).2
      have hv₂ := (mem_filter.mp hq₂).2
      have heq₁ := (mem_filter.mp (mem_filter.mp hq₁).1).2
      have heq₂ := (mem_filter.mp (mem_filter.mp hq₂).1).2
      obtain ⟨h11, h22⟩ := Prod.mk.inj hpair
      have h21 : q₁.2.1 = q₂.2.1 := by
        have a1 : q₁.2.1 = q₁.1.1 + v := by rw [← hv₁]; abel
        have a2 : q₂.2.1 = q₂.1.1 + v := by rw [← hv₂]; abel
        rw [a1, a2, h11]
      have h12 : q₁.1.2 = q₂.1.2 := by
        have : q₁.1.1 + q₁.1.2 = q₁.1.1 + q₂.1.2 := by rw [heq₁, h21, h22, ← heq₂, ← h11]
        exact add_left_cancel this
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    · intro ⟨a, b⟩ hab
      have ha := mem_filter.mp (mem_product.mp hab).1
      have hb := mem_filter.mp (mem_product.mp hab).2
      refine ⟨((a, b + v), (a + v, b)), ?_, rfl⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha.1, hb.2⟩,
        mem_product.mpr ⟨ha.2, hb.1⟩⟩, ?_⟩, ?_⟩
      · ext i; simp; ring
      · ext i; simp
  have hQ_ge : X.card ^ 3 ≤ 4 * Q.card := by
    rw [hQ_eq_sum]
    have h1 : X.card * X.card ^ 3 ≤ X.card * (4 * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2) := by
      calc
        X.card * X.card ^ 3 = (X.card ^ 2) ^ 2 := by ring
        _ ≤ S.card * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2 := hcs
        _ ≤ (4 * X.card) * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2 :=
          Nat.mul_le_mul_right _ hdoubl
        _ = X.card * (4 * ∑ s ∈ S, ((X ×ˢ X).filter fun p => p.1 + p.2 = s).card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have h0D : (0 : Fin d → ℝ) ∈ D := by
    obtain ⟨x, hx⟩ : X.Nonempty := card_pos.mp (by omega)
    exact mem_sub.mpr ⟨x, hx, x, hx, sub_self x⟩
  let D' := D.erase 0
  have hD'_ne : D'.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < X.card)
    exact ⟨x - y, mem_erase.mpr ⟨sub_ne_zero.mpr hxy, mem_sub.mpr ⟨x, hx, y, hy, rfl⟩⟩⟩
  have h0_card : (X.filter fun x => x + 0 ∈ X).card = X.card := by
    simp only [add_zero]
    rw [filter_true_of_mem fun x hx => hx]
  have hsum_nz_sq : X.card ^ 3 ≤ 4 * (X.card ^ 2 + ∑ v ∈ D', (X.filter fun x => x + v ∈ X).card ^ 2) := by
    have hsplitD : Q.card = X.card ^ 2 + ∑ v ∈ D', (X.filter fun x => x + v ∈ X).card ^ 2 := by
      rw [hQ_eq_diff, ← add_sum_erase _ _ h0D, h0_card]
    omega
  have hsum_nz : ∑ v ∈ D', (X.filter fun x => x + v ∈ X).card ≤ X.card ^ 2 := by
    have hall : ∑ v ∈ D, (X.filter fun x => x + v ∈ X).card = X.card ^ 2 := by
      have h1 := card_eq_sum_card_fiberwise (s := X ×ˢ X) (t := D)
        (f := fun p => p.2 - p.1)
        (fun p hp => mem_sub.mpr ⟨p.2, (mem_product.mp hp).2, p.1, (mem_product.mp hp).1, rfl⟩)
      rw [card_product, ← sq] at h1
      rw [h1]
      symm
      apply sum_congr rfl
      intro v _
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        have hpM := mem_product.mp (mem_filter.mp hp).1
        have hpv := (mem_filter.mp hp).2
        have : p.1 + v = p.2 := by rw [← hpv]; abel
        exact mem_filter.mpr ⟨hpM.1, this ▸ hpM.2⟩
      · intro p₁ hp₁ p₂ hp₂ h11
        have hpv₁ := (mem_filter.mp hp₁).2
        have hpv₂ := (mem_filter.mp hp₂).2
        have h2 : p₁.2 = p₂.2 := by
          have a1 : p₁.2 = p₁.1 + v := by rw [← hpv₁]; abel
          have a2 : p₂.2 = p₂.1 + v := by rw [← hpv₂]; abel
          rw [a1, a2, h11]
        exact Prod.ext h11 h2
      · intro a ha
        have haM := mem_filter.mp ha
        exact ⟨(a, a + v), mem_filter.mpr ⟨mem_product.mpr ⟨haM.1, haM.2⟩, add_sub_cancel_left a v⟩, rfl⟩
    calc
      ∑ v ∈ D', (X.filter fun x => x + v ∈ X).card
        ≤ ∑ v ∈ D, (X.filter fun x => x + v ∈ X).card :=
          sum_le_sum_of_subset (erase_subset 0 D)
      _ = X.card ^ 2 := hall
  obtain ⟨v, hvD', hv_max⟩ := D'.exists_max_image (fun v => (X.filter fun x => x + v ∈ X).card) hD'_ne
  refine ⟨v, (mem_erase.mp hvD').1, ?_⟩
  let M := (X.filter fun x => x + v ∈ X).card
  have hsq_le : ∑ u ∈ D', (X.filter fun x => x + u ∈ X).card ^ 2 ≤ M * X.card ^ 2 := by
    calc
      ∑ u ∈ D', (X.filter fun x => x + u ∈ X).card ^ 2
        ≤ ∑ u ∈ D', M * (X.filter fun x => x + u ∈ X).card := by
          apply sum_le_sum; intro u hu
          rw [sq]; exact Nat.mul_le_mul_right _ (hv_max u hu)
      _ = M * ∑ u ∈ D', (X.filter fun x => x + u ∈ X).card := (mul_sum _ _ _).symm
      _ ≤ M * X.card ^ 2 := Nat.mul_le_mul_left M hsum_nz
  have hkey : X.card ^ 2 * X.card ≤ X.card ^ 2 * (4 * M + 4) := by
    calc
      X.card ^ 2 * X.card = X.card ^ 3 := by ring
      _ ≤ 4 * (X.card ^ 2 + M * X.card ^ 2) := by
        exact hsum_nz_sq.trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hsq_le _))
      _ = X.card ^ 2 * (4 * M + 4) := by ring
  exact Nat.le_of_mul_le_mul_left hkey (by positivity)

/-- Explicit projection `π : ℝ^3 →ₗ ℝ^2` with kernel `ℝ ∙ v`. -/
private noncomputable def projAlong (v : Fin 3 → ℝ) (_hv : v ≠ 0) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  if h0 : v 0 ≠ 0 then
    { toFun := fun x => ![x 1 - (v 1 / v 0) * x 0, x 2 - (v 2 / v 0) * x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
  else if h1 : v 1 ≠ 0 then
    { toFun := fun x => ![x 0 - (v 0 / v 1) * x 1, x 2 - (v 2 / v 1) * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }
  else
    { toFun := fun x => ![x 0 - (v 0 / v 2) * x 2, x 1 - (v 1 / v 2) * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun t x => by ext i; fin_cases i <;> simp <;> ring }

private lemma projAlong_apply_self (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    projAlong v hv v = 0 := by
  unfold projAlong
  split_ifs with h0 h1
  · ext i; fin_cases i <;> simp [div_mul_cancel₀ _ h0]
  · ext i; fin_cases i <;> simp [div_mul_cancel₀ _ h1]
  · have h2 : v 2 ≠ 0 := by
      intro h2; apply hv; ext i; fin_cases i
      · exact not_ne_iff.mp h0
      · exact not_ne_iff.mp h1
      · exact h2
    ext i; fin_cases i <;> simp [div_mul_cancel₀ _ h2]

private lemma projAlong_surjective (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    Function.Surjective (projAlong v hv) := by
  intro u
  unfold projAlong
  split_ifs with h0 h1
  · refine ⟨![0, u 0, u 1], ?_⟩
    ext i; fin_cases i <;> simp
  · refine ⟨![u 0, 0, u 1], ?_⟩
    ext i; fin_cases i <;> simp
  · refine ⟨![u 0, u 1, 0], ?_⟩
    ext i; fin_cases i <;> simp

private lemma projAlong_eq_zero_iff (v : Fin 3 → ℝ) (hv : v ≠ 0) (x : Fin 3 → ℝ) :
    projAlong v hv x = 0 → ∃ t : ℝ, x = t • v := by
  unfold projAlong
  split_ifs with h0 h1
  · intro hx
    have e0 := congrFun hx 0; have e1 := congrFun hx 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
    refine ⟨x 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · change x 1 = (x 0 / v 0) * v 1; linarith [show v 1 / v 0 * x 0 = x 0 / v 0 * v 1 by ring]
    · change x 2 = (x 0 / v 0) * v 2; linarith [show v 2 / v 0 * x 0 = x 0 / v 0 * v 2 by ring]
  · intro hx
    have e0 := congrFun hx 0; have e1 := congrFun hx 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
    refine ⟨x 1 / v 1, ?_⟩
    ext i; fin_cases i
    · change x 0 = (x 1 / v 1) * v 0; linarith [show v 0 / v 1 * x 1 = x 1 / v 1 * v 0 by ring]
    · simp [div_mul_cancel₀ _ h1]
    · change x 2 = (x 1 / v 1) * v 2; linarith [show v 2 / v 1 * x 1 = x 1 / v 1 * v 2 by ring]
  · intro hx
    have h2 : v 2 ≠ 0 := by
      intro h2; apply hv; ext i; fin_cases i
      · exact not_ne_iff.mp h0
      · exact not_ne_iff.mp h1
      · exact h2
    have e0 := congrFun hx 0; have e1 := congrFun hx 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1
    refine ⟨x 2 / v 2, ?_⟩
    ext i; fin_cases i
    · change x 0 = (x 2 / v 2) * v 0; linarith [show v 0 / v 2 * x 2 = x 2 / v 2 * v 0 by ring]
    · change x 1 = (x 2 / v 2) * v 1; linarith [show v 1 / v 2 * x 2 = x 2 / v 2 * v 1 by ring]
    · simp [div_mul_cancel₀ _ h2]

/-- If `Q ⊆ ℝ^2` is nonempty with `affDim Q ≤ 1` or `Q.card ≤ 3`, some affine line captures at
least `2/3` of any nonnegative weight on `Q`. -/
private lemma line_captures_two_thirds {Q : Finset (Fin 2 → ℝ)} (hQ : Q.Nonempty)
    (hsmall : affDim Q ≤ 1 ∨ Q.card ≤ 3) (wgt : (Fin 2 → ℝ) → ℕ) :
    ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∃ c : ℝ,
      2 * ∑ u ∈ Q, wgt u ≤ 3 * ∑ u ∈ Q.filter (fun u => dot w u = c), wgt u := by
  have hcol : ∀ S : Finset (Fin 2 → ℝ), S.Nonempty → affDim S ≤ 1 →
      ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∃ c : ℝ, ∀ u ∈ S, dot w u = c := by
    intro S hSne hSdim
    have hlt2 : Module.finrank ℝ (diffSpan S) < 2 := by change affDim S < 2; omega
    obtain ⟨w, hw_ne, hw_orth⟩ := exists_orth_ne_zero (diffSpan S) hlt2
    obtain ⟨s₀, hs₀⟩ := hSne
    refine ⟨w, hw_ne, dot w s₀, fun u hu => ?_⟩
    have := hw_orth (u - s₀) (sub_mem_diffSpan hu hs₀)
    rw [dot_sub_right] at this; linarith
  rcases hsmall with hdim1 | hcard3
  · obtain ⟨w, hw, c, hc⟩ := hcol Q hQ hdim1
    refine ⟨w, hw, c, ?_⟩
    rw [filter_true_of_mem hc]
    omega
  · by_cases hle2 : Q.card ≤ 2
    · have hdim1 : affDim Q ≤ 1 := (affDim_le_card_sub_one hQ).trans (by omega)
      obtain ⟨w, hw, c, hc⟩ := hcol Q hQ hdim1
      refine ⟨w, hw, c, ?_⟩
      rw [filter_true_of_mem hc]
      omega
    · have h3 : Q.card = 3 := by omega
      obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := card_eq_three.mp h3
      have htot : ∑ u ∈ ({u₁, u₂, u₃} : Finset (Fin 2 → ℝ)), wgt u = wgt u₁ + wgt u₂ + wgt u₃ := by
        simp [h12, h13, h23, add_assoc]
      have hpair : ∃ a b : Fin 2 → ℝ, a ∈ ({u₁, u₂, u₃} : Finset _) ∧ b ∈ ({u₁, u₂, u₃} : Finset _) ∧
          a ≠ b ∧ 2 * (wgt u₁ + wgt u₂ + wgt u₃) ≤ 3 * (wgt a + wgt b) := by
        by_cases h1 : 2 * (wgt u₁ + wgt u₂ + wgt u₃) ≤ 3 * (wgt u₁ + wgt u₂)
        · exact ⟨u₁, u₂, by simp, by simp, h12, h1⟩
        · by_cases h2 : 2 * (wgt u₁ + wgt u₂ + wgt u₃) ≤ 3 * (wgt u₁ + wgt u₃)
          · exact ⟨u₁, u₃, by simp, by simp, h13, h2⟩
          · exact ⟨u₂, u₃, by simp, by simp, h23, by omega⟩
      obtain ⟨a, b, ha, hb, hab, hineq⟩ := hpair
      have hdim_ab : affDim ({a, b} : Finset (Fin 2 → ℝ)) ≤ 1 := by
        have := affDim_le_card_sub_one (X := ({a, b} : Finset (Fin 2 → ℝ))) (by simp)
        rw [card_pair hab] at this; exact this
      obtain ⟨w, hw, c, hc⟩ := hcol {a, b} (by simp) hdim_ab
      refine ⟨w, hw, c, ?_⟩
      have hsub : ({a, b} : Finset (Fin 2 → ℝ)) ⊆ ({u₁, u₂, u₃} : Finset _).filter (fun u => dot w u = c) := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨ha, hc u (by simp)⟩
        · exact mem_filter.mpr ⟨hb, hc u (by simp)⟩
      have hsum_le : wgt a + wgt b ≤
          ∑ u ∈ ({u₁, u₂, u₃} : Finset _).filter (fun u => dot w u = c), wgt u := by
        calc
          wgt a + wgt b = ∑ u ∈ ({a, b} : Finset (Fin 2 → ℝ)), wgt u := by rw [sum_pair hab]
          _ ≤ ∑ u ∈ ({u₁, u₂, u₃} : Finset _).filter (fun u => dot w u = c), wgt u :=
            sum_le_sum_of_subset hsub
      rw [htot]; omega

/-- 3D Hyperplane Theorem: if `X ⊆ ℝ^3` has `|X| ≥ 300`, `affDim X = 3`, and `|X + X| ≤ 4 * |X|`,
there exists a subset `Y ⊆ X` with `affDim Y ≤ 2` and `75 * |Y| ≥ |X|`. -/
private lemma hyperplane_of_doubling_four {X : Finset (Fin 3 → ℝ)}
    (hX_ge : 300 ≤ X.card) (hdoubl : (X + X).card ≤ 4 * X.card) :
    ∃ Y ⊆ X, affDim Y ≤ 2 ∧ X.card ≤ 75 * Y.card := by
  obtain ⟨v, hv_ne, hv_pop⟩ := exists_popular_diff (by omega) hdoubl
  let π := projAlong v hv_ne
  let P : Finset (Fin 2 → ℝ) := X.image π
  let fib (u : Fin 2 → ℝ) : Finset (Fin 3 → ℝ) := X.filter fun x => π x = u
  let a (u : Fin 2 → ℝ) : ℕ := (fib u).card
  -- Helper: any affine line `dot w u = c` (`w ≠ 0`) pulls back to a subset `Y ⊆ X` of `affDim Y ≤ 2`
  have pullback_dim : ∀ (w : Fin 2 → ℝ), w ≠ 0 → ∀ c : ℝ,
      affDim (X.filter fun x => dot w (π x) = c) ≤ 2 := by
    intro w hw c
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (dotLin w).comp π
    have hf_ne : f ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := projAlong_surjective v hv_ne w
      have := LinearMap.congr_fun h0 x
      simp only [f, LinearMap.comp_apply, LinearMap.zero_apply, dotLin, LinearMap.coe_mk,
        AddHom.coe_mk] at this
      change dot w (π x) = 0 at this
      rw [hx] at this
      exact hw (dot_self_eq_zero.mp this)
    have hle_ker : diffSpan (X.filter fun x => dot w (π x) = c) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [mem_coe, mem_image] at hz
      rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_product] at hxy
      change f (x - y) = 0
      rw [map_sub]
      change dot w (π x) - dot w (π y) = 0
      rw [(mem_filter.mp hxy.1).2, (mem_filter.mp hxy.2).2, sub_self]
    have hker_lt : LinearMap.ker f < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hf_ne
      apply LinearMap.ext; intro x
      have hx : x ∈ LinearMap.ker f := by rw [htop]; trivial
      exact hx
    have hker_rk : Module.finrank ℝ (LinearMap.ker f) < 3 := by
      have h := Submodule.finrank_lt_finrank_of_lt hker_lt
      simpa [finrank_top, Module.finrank_fin_fun] using h
    have hle := Submodule.finrank_mono hle_ker
    change Module.finrank ℝ (diffSpan _) ≤ 2
    omega
  have hsum_a : ∑ u ∈ P, a u = X.card :=
    (card_eq_sum_card_fiberwise (s := X) (t := P) (f := π) fun x hx => mem_image_of_mem π hx).symm
  -- Popular difference lower-bounds `∑_{u ∈ P} (a u - 1)`
  have hpop_le : (X.filter fun x => x + v ∈ X).card ≤ ∑ u ∈ P, (a u - 1) := by
    let G := X.filter fun x => x + v ∈ X
    have hpart : G.card = ∑ u ∈ P, (G.filter fun x => π x = u).card :=
      card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem π (mem_filter.mp hx).1
    rw [hpart]
    apply sum_le_sum
    intro u hu
    rcases mem_image.mp hu with ⟨x₀, hx₀, rfl⟩
    have hfib_ne : (fib (π x₀)).Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
    obtain ⟨m, hm, hm_max⟩ := (fib (π x₀)).exists_max_image (fun x => dot v x) hfib_ne
    have hsub : G.filter (fun x => π x = π x₀) ⊆ (fib (π x₀)).erase m := by
      intro x hx
      have hxG := (mem_filter.mp hx).1
      have hxX := (mem_filter.mp hxG).1
      have hxvX := (mem_filter.mp hxG).2
      have hxπ := (mem_filter.mp hx).2
      have hxv_fib : x + v ∈ fib (π x₀) := by
        refine mem_filter.mpr ⟨hxvX, ?_⟩
        rw [map_add, projAlong_apply_self, add_zero, hxπ]
      have hne_m : x ≠ m := by
        intro rfl
        have hle := hm_max (x + v) hxv_fib
        rw [dot_add_right] at hle
        linarith [dot_self_pos hv_ne]
      exact mem_erase.mpr ⟨hne_m, mem_filter.mpr ⟨hxX, hxπ⟩⟩
    exact (card_le_card hsub).trans_eq (card_erase_of_mem hm)
  -- Layer-cake sets `P_t = {u ∈ P | t ≤ a u}` for `t ≥ 1`
  let T := X.card
  let Pl (t : ℕ) : Finset (Fin 2 → ℝ) := P.filter fun u => t ≤ a u
  have ha_le_T : ∀ u ∈ P, a u ≤ T := fun u _ => card_le_card (filter_subset _ X)
  have hlayer_sum : ∑ t ∈ Icc 1 T, (Pl t).card = X.card := by
    have hswap : ∑ t ∈ Icc 1 T, (Pl t).card = ∑ u ∈ P, ((Icc 1 T).filter fun t => t ≤ a u).card := by
      simp only [Pl, card_filter]
      exact sum_comm
    rw [hswap, ← hsum_a]
    apply sum_congr rfl
    intro u hu
    have hsub : (Icc 1 T).filter (fun t => t ≤ a u) = Icc 1 (a u) := by
      ext t; simp only [mem_filter, mem_Icc]
      have := ha_le_T u hu
      omega
    rw [hsub, Nat.card_Icc]
    omega
  have hPl1 : Pl 1 = P := by
    apply filter_true_of_mem
    intro u hu
    rcases mem_image.mp hu with ⟨x, hx, rfl⟩
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hlayer_tail2 : (X.filter fun x => x + v ∈ X).card ≤ ∑ t ∈ Icc 2 T, (Pl t).card := by
    have hsplit : ∑ t ∈ Icc 1 T, (Pl t).card = (Pl 1).card + ∑ t ∈ Icc 2 T, (Pl t).card := by
      have h1 : Icc 1 T = insert 1 (Icc 2 T) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp)]
    have hsub1 : ∑ u ∈ P, (a u - 1) = X.card - P.card := by
      have hpos : ∀ u ∈ P, 1 ≤ a u := fun u hu => by
        have := hPl1 ▸ hu
        exact (mem_filter.mp this).2
      have hadd : ∑ u ∈ P, (a u - 1) + P.card = ∑ u ∈ P, a u := by
        rw [Finset.card_eq_sum_ones, ← sum_add_distrib]
        apply sum_congr rfl; intro u hu; have := hpos u hu; omega
      omega
    rw [hlayer_sum, hPl1] at hsplit
    omega
  -- Layer-cake sumset bound: `|X + X| ≥ ∑_{t=1}^T |Pl t + Pl t| + ∑_{t=1}^{T-1} |Pl (t+1) + Pl t|`
  let M (w : Fin 2 → ℝ) : ℕ := ((X + X).filter fun z => π z = w).card
  have hM_ge : ∀ u ∈ P, ∀ u' ∈ P, a u + a u' - 1 ≤ M (u + u') := by
    intro u hu u' hu'
    have hsub : fib u + fib u' ⊆ (X + X).filter fun z => π z = u + u' := by
      intro z hz
      rcases mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact mem_filter.mpr ⟨mem_add.mpr ⟨x, (mem_filter.mp hx).1, y, (mem_filter.mp hy).1, rfl⟩,
        by rw [map_add, (mem_filter.mp hx).2, (mem_filter.mp hy).2]⟩
    have hinj_fib : ∀ w₀ : Fin 2 → ℝ, Set.InjOn (dotLin v) (fib w₀ : Set (Fin 3 → ℝ)) := by
      intro w₀ x hx y hy hxy
      have hπ : π (x - y) = 0 := by rw [map_sub, (mem_filter.mp hx).2, (mem_filter.mp hy).2, sub_self]
      obtain ⟨t, ht⟩ := projAlong_eq_zero_iff v hv_ne (x - y) hπ
      have h0 : dot v (x - y) = 0 := by rw [dot_sub_right]; exact sub_eq_zero.mpr hxy
      rw [ht, dot_smul_right] at h0
      rcases mul_eq_zero.mp h0 with rfl | hvv
      · rw [zero_smul] at ht; exact sub_eq_zero.mp ht
      · exact absurd hvv (ne_of_gt (dot_self_pos hv_ne))
    rcases mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases mem_image.mp hu' with ⟨y, hy, rfl⟩
    have hne1 : (fib (π x)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hne2 : (fib (π y)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
    exact (card_add_ge_add_sub_one_of_linear (dotLin v).toAddMonoidHom hne1 hne2
      (hinj_fib _) (hinj_fib _)).trans (card_le_card hsub)
  have hM_le_4T : ∀ w ∈ P + P, M w ≤ 4 * T := fun _ _ =>
    (card_le_card (filter_subset _ _)).trans hdoubl
  have hsum_M : ∑ w ∈ P + P, M w = (X + X).card := by
    refine (card_eq_sum_card_fiberwise (s := X + X) (t := P + P) (f := π) ?_).symm
    intro z hz
    rcases mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact mem_add.mpr ⟨π x, mem_image_of_mem π hx, π y, mem_image_of_mem π hy, rfl⟩
  let Q (m : ℕ) : Finset (Fin 2 → ℝ) := (P + P).filter fun w => m ≤ M w
  have hlayer_M : ∑ m ∈ Icc 1 (4 * T), (Q m).card = (X + X).card := by
    have hswap : ∑ m ∈ Icc 1 (4 * T), (Q m).card =
        ∑ w ∈ P + P, ((Icc 1 (4 * T)).filter fun m => m ≤ M w).card := by
      simp only [Q, card_filter]; exact sum_comm
    rw [hswap, ← hsum_M]
    apply sum_congr rfl
    intro w hw
    have hsub : (Icc 1 (4 * T)).filter (fun m => m ≤ M w) = Icc 1 (M w) := by
      ext m; simp only [mem_filter, mem_Icc]
      have := hM_le_4T w hw
      omega
    rw [hsub, Nat.card_Icc]; omega
  -- Even and odd levels: `Pl t + Pl t ⊆ Q (2*t - 1)` and `Pl (t+1) + Pl t ⊆ Q (2*t)`
  have hodd_sub : ∀ t ∈ Icc 1 T, Pl t + Pl t ⊆ Q (2 * t - 1) := by
    intro t ht w hw
    rcases mem_add.mp hw with ⟨u, hu, u', hu', rfl⟩
    have huP := (mem_filter.mp hu).1; have hua := (mem_filter.mp hu).2
    have hu'P := (mem_filter.mp hu').1; have hu'a := (mem_filter.mp hu').2
    refine mem_filter.mpr ⟨mem_add.mpr ⟨u, huP, u', hu'P, rfl⟩, ?_⟩
    have := hM_ge u huP u' hu'P
    have := (mem_Icc.mp ht).1
    omega
  have heven_sub : ∀ t ∈ Icc 1 T, Pl (t + 1) + Pl t ⊆ Q (2 * t) := by
    intro t ht w hw
    rcases mem_add.mp hw with ⟨u, hu, u', hu', rfl⟩
    have huP := (mem_filter.mp hu).1; have hua := (mem_filter.mp hu).2
    have hu'P := (mem_filter.mp hu').1; have hu'a := (mem_filter.mp hu').2
    refine mem_filter.mpr ⟨mem_add.mpr ⟨u, huP, u', hu'P, rfl⟩, ?_⟩
    have := hM_ge u huP u' hu'P
    have := (mem_Icc.mp ht).1
    omega
  have hlayer_bound :
      ∑ t ∈ Icc 1 T, ((Pl t + Pl t).card + (Pl (t + 1) + Pl t).card) ≤ (X + X).card := by
    rw [← hlayer_M]
    let Odds := (Icc 1 T).image fun t => 2 * t - 1
    let Evens := (Icc 1 T).image fun t => 2 * t
    have hdisjOE : Disjoint Odds Evens := by
      rw [disjoint_left]; intro m hm1 hm2
      rcases mem_image.mp hm1 with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp hm2 with ⟨t₂, _, heq⟩
      have := (mem_Icc.mp ht₁).1
      omega
    have hsubOE : Odds ∪ Evens ⊆ Icc 1 (4 * T) := by
      intro m hm
      rcases mem_union.mp hm with hm1 | hm2
      · rcases mem_image.mp hm1 with ⟨t, ht, rfl⟩
        have := mem_Icc.mp ht; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases mem_image.mp hm2 with ⟨t, ht, rfl⟩
        have := mem_Icc.mp ht; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinjO : Set.InjOn (fun t : ℕ => 2 * t - 1) (Icc 1 T : Set ℕ) := fun t₁ ht₁ t₂ ht₂ heq => by
      dsimp only at heq; have h1 := (mem_Icc.mp ht₁).1; have h2 := (mem_Icc.mp ht₂).1; omega
    have hinjE : Set.InjOn (fun t : ℕ => 2 * t) (Icc 1 T : Set ℕ) := fun _ _ _ _ heq => by dsimp only at heq; omega
    calc
      ∑ t ∈ Icc 1 T, ((Pl t + Pl t).card + (Pl (t + 1) + Pl t).card)
        = (∑ t ∈ Icc 1 T, (Pl t + Pl t).card) + (∑ t ∈ Icc 1 T, (Pl (t + 1) + Pl t).card) :=
          sum_add_distrib
      _ ≤ (∑ t ∈ Icc 1 T, (Q (2 * t - 1)).card) + (∑ t ∈ Icc 1 T, (Q (2 * t)).card) :=
          Nat.add_le_add (sum_le_sum fun t ht => card_le_card (hodd_sub t ht))
            (sum_le_sum fun t ht => card_le_card (heven_sub t ht))
      _ = (∑ m ∈ Odds, (Q m).card) + (∑ m ∈ Evens, (Q m).card) := by
          rw [sum_image hinjO, sum_image hinjE]
      _ = ∑ m ∈ Odds ∪ Evens, (Q m).card := (sum_union hdisjOE).symm
      _ ≤ ∑ m ∈ Icc 1 (4 * T), (Q m).card := sum_le_sum_of_subset hsubOE
  -- Find the largest `t₁ ∈ {0, ..., T}` such that `t₁ = 0 ∨ (4 ≤ (Pl t₁).card ∧ affDim (Pl t₁) = 2)`
  let good : Finset ℕ := (Icc 0 T).filter fun t => t = 0 ∨ (4 ≤ (Pl t).card ∧ affDim (Pl t) = 2)
  have h0good : 0 ∈ good := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩, Or.inl rfl⟩
  let t₁ : ℕ := good.max' ⟨0, h0good⟩
  have ht₁_mem : t₁ ∈ good := max'_mem good ⟨0, h0good⟩
  have ht₁_le_T : t₁ ≤ T := (mem_Icc.mp (mem_filter.mp ht₁_mem).1).2
  -- Monotonicity: for `1 ≤ t ≤ t₁`, `4 ≤ (Pl t).card ∧ affDim (Pl t) = 2`
  have ht_good : ∀ t, 1 ≤ t → t ≤ t₁ → 4 ≤ (Pl t).card ∧ affDim (Pl t) = 2 := by
    intro t ht1 htt1
    have ht1_pos : t₁ ≠ 0 := by omega
    have hg1 := (mem_filter.mp ht₁_mem).2.resolve_left ht1_pos
    have hsub : Pl t₁ ⊆ Pl t := fun u hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1, htt1.trans (mem_filter.mp hu).2⟩
    have hcard : 4 ≤ (Pl t).card := hg1.1.trans (card_le_card hsub)
    have hdim_ge : 2 ≤ affDim (Pl t) := by
      calc 2 = affDim (Pl t₁) := hg1.2.symm
        _ ≤ affDim (Pl t) := Submodule.finrank_mono (diffSpan_mono hsub)
    have hdim_le : affDim (Pl t) ≤ 2 := by simpa [affDim] using Submodule.finrank_le (diffSpan (Pl t))
    exact ⟨hcard, le_antisymm hdim_le hdim_ge⟩
  -- Helper: capturing `2/3` of tail `M_tail = ∑ t ∈ Icc (t₁ + 1) T, (Pl t).card` into a 2D plane
  let M_tail := ∑ t ∈ Icc (t₁ + 1) T, (Pl t).card
  have htail_plane : ∀ hpos : 0 < M_tail,
      ∃ Y ⊆ X, affDim Y ≤ 2 ∧ 2 * M_tail ≤ 3 * Y.card := by
    intro hpos
    have hnext_le_T : t₁ + 1 ≤ T := by
      by_contra hgt
      have hempty : Icc (t₁ + 1) T = ∅ := by ext t; simp; omega
      simp [M_tail, hempty] at hpos
    let Q₀ := Pl (t₁ + 1)
    have hQ₀_ne : Q₀.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have h0 : M_tail = 0 := by
        apply sum_eq_zero; intro t ht
        have hsub : Pl t ⊆ Q₀ := fun u hu =>
          mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_Icc.mp ht).1.trans (mem_filter.mp hu).2⟩
        rw [hempty] at hsub
        simp [subset_empty.mp hsub]
      omega
    have hnotgood : ¬ (4 ≤ Q₀.card ∧ affDim Q₀ = 2) := by
      intro hg
      have hmem : t₁ + 1 ∈ good := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnext_le_T⟩, Or.inr hg⟩
      have hle := le_max' good (t₁ + 1) hmem
      change t₁ + 1 ≤ t₁ at hle
      omega
    have hsmall : affDim Q₀ ≤ 1 ∨ Q₀.card ≤ 3 := by
      have hle2 : affDim Q₀ ≤ 2 := by simpa [affDim] using Submodule.finrank_le (diffSpan Q₀)
      by_cases h4 : 4 ≤ Q₀.card
      · left
        have hne2 : affDim Q₀ ≠ 2 := fun h2 => hnotgood ⟨h4, h2⟩
        omega
      · right; omega
    -- `M_tail = ∑ u ∈ Q₀, (a u - t₁)`
    have htail_eq : M_tail = ∑ u ∈ Q₀, (a u - t₁) := by
      have hswap : M_tail = ∑ u ∈ P, ((Icc (t₁ + 1) T).filter fun t => t ≤ a u).card := by
        dsimp [M_tail, Pl]
        simp only [card_filter]
        exact sum_comm
      rw [hswap]
      have hsub : Q₀ ⊆ P := filter_subset _ P
      rw [← sum_subset hsub]
      · apply sum_congr rfl; intro u hu
        have huP := (mem_filter.mp hu).1
        have hua := (mem_filter.mp hu).2
        have hT := ha_le_T u huP
        have heq : (Icc (t₁ + 1) T).filter (fun t => t ≤ a u) = Icc (t₁ + 1) (a u) := by
          ext t; simp only [mem_filter, mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      · intro u huP huQ
        have hlt : a u ≤ t₁ := by
          by_contra hgt; exact huQ (mem_filter.mpr ⟨huP, by omega⟩)
        have hempty : (Icc (t₁ + 1) T).filter (fun t => t ≤ a u) = ∅ := by
          ext t; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
        rw [hempty, card_empty]
    obtain ⟨w, hw_ne, c, hcap⟩ := line_captures_two_thirds hQ₀_ne hsmall (fun u => a u - t₁)
    rw [← htail_eq] at hcap
    let Y := X.filter fun x => dot w (π x) = c
    refine ⟨Y, filter_subset _ X, pullback_dim w hw_ne c, ?_⟩
    have hY_ge : ∑ u ∈ Q₀.filter (fun u => dot w u = c), (a u - t₁) ≤ Y.card := by
      calc
        ∑ u ∈ Q₀.filter (fun u => dot w u = c), (a u - t₁)
          ≤ ∑ u ∈ Q₀.filter (fun u => dot w u = c), a u := sum_le_sum fun u _ => Nat.sub_le _ _
        _ ≤ ∑ u ∈ P.filter (fun u => dot w u = c), a u :=
            sum_le_sum_of_subset (filter_subset_filter _ (filter_subset _ P))
        _ = Y.card := by
            have h1 := card_eq_sum_card_fiberwise (s := Y) (t := P.filter (fun u => dot w u = c))
              (f := π) (fun x hx => mem_filter.mpr ⟨mem_image_of_mem π (mem_filter.mp hx).1,
                (mem_filter.mp hx).2⟩)
            rw [h1]
            apply sum_congr rfl; intro u hu
            dsimp only [a]; congr 1; ext x
            simp only [Y, fib, mem_filter]
            have huc := (mem_filter.mp hu).2
            exact ⟨fun ⟨hx, hπ⟩ => ⟨⟨hx, hπ.symm ▸ huc⟩, hπ⟩, fun ⟨⟨hx, _⟩, hπ⟩ => ⟨hx, hπ⟩⟩
    omega
  -- Split on `t₁ = 0`, `t₁ = 1`, or `2 ≤ t₁`
  by_cases ht1_0 : t₁ = 0
  · have hM_eq : M_tail = X.card := by
      dsimp [M_tail]; rw [ht1_0, Nat.zero_add]; exact hlayer_sum
    obtain ⟨Y, hYX, hYdim, hYcard⟩ := htail_plane (by omega)
    exact ⟨Y, hYX, hYdim, by omega⟩
  by_cases ht1_1 : t₁ = 1
  · have hM_ge : (X.filter fun x => x + v ∈ X).card ≤ M_tail := by
      dsimp [M_tail]; rw [ht1_1]; exact hlayer_tail2
    obtain ⟨Y, hYX, hYdim, hYcard⟩ := htail_plane (by omega)
    exact ⟨Y, hYX, hYdim, by omega⟩
  -- Now `2 ≤ t₁`!
  have ht1_ge2 : 2 ≤ t₁ := by omega
  by_cases htail_big : X.card ≤ 50 * M_tail
  · obtain ⟨Y, hYX, hYdim, hYcard⟩ := htail_plane (by omega)
    exact ⟨Y, hYX, hYdim, by omega⟩
  · -- `50 * M_tail < X.card`: derive contradiction with `(X + X).card ≤ 4 * X.card`!
    exfalso
    let H₂ := ∑ t ∈ Icc 2 t₁, (Pl t).card
    have hsplit_all : (Pl 1).card + H₂ + M_tail = X.card := by
      rw [← hlayer_sum]
      have h1 : Icc 1 T = Icc 1 t₁ ∪ Icc (t₁ + 1) T := by
        ext t; simp only [mem_Icc, mem_union]; omega
      have hd1 : Disjoint (Icc 1 t₁) (Icc (t₁ + 1) T) := by
        rw [disjoint_left]; intro t ht1 ht2
        have := mem_Icc.mp ht1; have := mem_Icc.mp ht2; omega
      have h2 : Icc 1 t₁ = insert 1 (Icc 2 t₁) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_union hd1, h2, sum_insert (by simp)]
    have hsplit_tail2 : H₂ + M_tail = ∑ t ∈ Icc 2 T, (Pl t).card := by
      have h1 : Icc 2 T = Icc 2 t₁ ∪ Icc (t₁ + 1) T := by
        ext t; simp only [mem_Icc, mem_union]; omega
      have hd1 : Disjoint (Icc 2 t₁) (Icc (t₁ + 1) T) := by
        rw [disjoint_left]; intro t ht1 ht2
        have := mem_Icc.mp ht1; have := mem_Icc.mp ht2; omega
      rw [h1, sum_union hd1]
    have hsub_t1 : Icc 1 t₁ ⊆ Icc 1 T := fun t ht => mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans ht₁_le_T⟩
    have hsub_t1m : Icc 1 (t₁ - 1) ⊆ Icc 1 T := fun t ht => mem_Icc.mpr ⟨(mem_Icc.mp ht).1, by have := (mem_Icc.mp ht).2; omega⟩
    have hsum_low :
        (∑ t ∈ Icc 1 t₁, (Pl t + Pl t).card) + (∑ t ∈ Icc 1 (t₁ - 1), (Pl (t + 1) + Pl t).card) ≤ (X + X).card := by
      calc
        (∑ t ∈ Icc 1 t₁, (Pl t + Pl t).card) + (∑ t ∈ Icc 1 (t₁ - 1), (Pl (t + 1) + Pl t).card)
          ≤ (∑ t ∈ Icc 1 T, (Pl t + Pl t).card) + (∑ t ∈ Icc 1 T, (Pl (t + 1) + Pl t).card) :=
            Nat.add_le_add (sum_le_sum_of_subset hsub_t1) (sum_le_sum_of_subset hsub_t1m)
        _ = ∑ t ∈ Icc 1 T, ((Pl t + Pl t).card + (Pl (t + 1) + Pl t).card) := sum_add_distrib.symm
        _ ≤ (X + X).card := hlayer_bound
    -- Bound each term using 2D Freiman & Ruzsa 2D!
    have hfreiman_t : ∀ t ∈ Icc 1 t₁, 3 * (Pl t).card ≤ (Pl t + Pl t).card + 3 := by
      intro t ht
      have hg := ht_good t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
      have hf := freiman_lemma 2 (Pl t) hg.2
      omega
    have hruzsa_t : ∀ t ∈ Icc 1 (t₁ - 1), (Pl t).card + 2 * (Pl (t + 1)).card ≤ (Pl (t + 1) + Pl t).card + 3 := by
      intro t ht
      have ht1 := (mem_Icc.mp ht).1; have ht2 := (mem_Icc.mp ht).2
      have hg1 := ht_good t ht1 (by omega)
      have hg2 := ht_good (t + 1) (by omega) (by omega)
      have hsub : Pl (t + 1) ⊆ Pl t := fun u hu =>
        mem_filter.mpr ⟨(mem_filter.mp hu).1, by have := (mem_filter.mp hu).2; omega⟩
      exact ruzsa_2d (Pl t).card (Pl t) (Pl (t + 1)) rfl hsub (card_pos.mp (by omega)) hg1.2
    -- Combine into `8 * |Pl 1| + 9 * H₂ ≤ 2 * (X + X).card + 14`
    have hcomb : 8 * (Pl 1).card + 9 * H₂ ≤ 2 * (X + X).card + 14 := by
      have hS1 : ∑ t ∈ Icc 1 t₁, (3 * (Pl t).card) ≤ (∑ t ∈ Icc 1 t₁, (Pl t + Pl t).card) + 3 * t₁ := by
        have h := sum_le_sum hfreiman_t
        rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at h
        have hcard : t₁ + 1 - 1 = t₁ := by omega
        rw [hcard] at h; omega
      have hS2 : ∑ t ∈ Icc 1 (t₁ - 1), ((Pl t).card + 2 * (Pl (t + 1)).card) ≤
          (∑ t ∈ Icc 1 (t₁ - 1), (Pl (t + 1) + Pl t).card) + 3 * (t₁ - 1) := by
        have h := sum_le_sum hruzsa_t
        rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at h
        rw [sum_add_distrib]
        have hcard : t₁ - 1 + 1 - 1 = t₁ - 1 := by omega
        rw [hcard] at h; omega
      -- Rewrite LHS of `hS1` and `hS2` in terms of `|Pl 1|`, `H₂`, `|Pl t₁|`
      have hL1 : ∑ t ∈ Icc 1 t₁, (3 * (Pl t).card) = 3 * (Pl 1).card + 3 * H₂ := by
        have h2 : Icc 1 t₁ = insert 1 (Icc 2 t₁) := by ext t; simp only [mem_Icc, mem_insert]; omega
        rw [← mul_sum, h2, sum_insert (by simp), mul_add]
      have hL2a : ∑ t ∈ Icc 1 (t₁ - 1), (Pl t).card = (Pl 1).card + H₂ - (Pl t₁).card := by
        have hA : Icc 1 t₁ = insert t₁ (Icc 1 (t₁ - 1)) := by ext t; simp only [mem_Icc, mem_insert]; omega
        have hnot : t₁ ∉ Icc 1 (t₁ - 1) := by simp; omega
        have hB : Icc 1 t₁ = insert 1 (Icc 2 t₁) := by ext t; simp only [mem_Icc, mem_insert]; omega
        have h1 : ∑ t ∈ Icc 1 t₁, (Pl t).card = (Pl t₁).card + ∑ t ∈ Icc 1 (t₁ - 1), (Pl t).card := by
          rw [hA, sum_insert hnot]
        have h2 : ∑ t ∈ Icc 1 t₁, (Pl t).card = (Pl 1).card + H₂ := by rw [hB, sum_insert (by simp)]
        omega
      have hL2b : ∑ t ∈ Icc 1 (t₁ - 1), (Pl (t + 1)).card = H₂ := by
        have hbij : Icc 2 t₁ = (Icc 1 (t₁ - 1)).image (· + 1) := by
          ext t; simp only [mem_Icc, mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩,
            fun ⟨s, ⟨h1, h2⟩, hs⟩ => by omega⟩
        rw [show H₂ = ∑ t ∈ Icc 2 t₁, (Pl t).card from rfl, hbij,
          sum_image (fun _ _ _ _ h => by omega)]
      have hL2 : ∑ t ∈ Icc 1 (t₁ - 1), ((Pl t).card + 2 * (Pl (t + 1)).card) + (Pl t₁).card =
          (Pl 1).card + 3 * H₂ := by
        rw [sum_add_distrib, ← mul_sum, hL2b]
        have hle : (Pl t₁).card ≤ (Pl 1).card + H₂ := by
          have : (Pl t₁).card ≤ H₂ := single_le_sum (f := fun t => (Pl t).card) (fun _ _ => Nat.zero_le _)
            (mem_Icc.mpr ⟨ht1_ge2, le_rfl⟩)
          omega
        omega
      -- Lower bound `H₂ ≥ 4 * (t₁ - 1)` AND `4 ≤ (Pl t₁).card`!
      have hH2_ge : 4 * (t₁ - 1) ≤ H₂ := by
        calc
          4 * (t₁ - 1) = ∑ _t ∈ Icc 2 t₁, 4 := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]; omega
          _ ≤ ∑ t ∈ Icc 2 t₁, (Pl t).card := sum_le_sum fun t ht =>
            (ht_good t (by have := (mem_Icc.mp ht).1; omega) (mem_Icc.mp ht).2).1
      -- Better: `12 * (t₁ - 1) ≤ 3 * H₂` and `|Pl t₁| ≤ H₂`? Wait: we have `2 * (3|Pl 1| + 3 H₂ + |Pl 1| + 3 H₂ - |Pl t₁|) = 8 |Pl 1| + 12 H₂ - 2 |Pl t₁|`,
      -- and error `2 * (3 t₁ + 3(t₁ - 1)) = 12 t₁ - 6 = 12(t₁ - 1) + 6`!
      -- Wait: `12 H₂ - 2 |Pl t₁| - 12(t₁ - 1) - 6`:
      -- Write `H₂ = H₂_mid + |Pl t₁|` where `H₂_mid = ∑_{t=2}^{t₁-1} |Pl t| ≥ 4 * (t₁ - 2)`.
      -- Then `12 H₂ - 2 |Pl t₁| - 12(t₁ - 1) - 6 = 12 H₂_mid + 10 |Pl t₁| - 12(t₁ - 2) - 18`
      -- `= 9 H₂_mid + (3 H₂_mid - 12(t₁ - 2)) + 9 |Pl t₁| + (|Pl t₁| - 18)` — wait: `|Pl t₁| ≥ 4` gives `9 H₂ + 4 - 18 = 9 H₂ - 14`!!
      have hmid_ge : 4 * (t₁ - 2) ≤ H₂ - (Pl t₁).card := by
        have hsplit_t : Icc 2 t₁ = insert t₁ (Icc 2 (t₁ - 1)) := by
          ext t; simp only [mem_Icc, mem_insert]; omega
        have hnot_t : t₁ ∉ Icc 2 (t₁ - 1) := by simp; omega
        have hH_split : H₂ = (Pl t₁).card + ∑ t ∈ Icc 2 (t₁ - 1), (Pl t).card := by
          dsimp [H₂]; rw [hsplit_t, sum_insert hnot_t]
        have h4 : 4 * (t₁ - 2) ≤ ∑ t ∈ Icc 2 (t₁ - 1), (Pl t).card := by
          calc
            4 * (t₁ - 2) = ∑ _t ∈ Icc 2 (t₁ - 1), 4 := by
              rw [sum_const, Nat.card_Icc, smul_eq_mul]
              have : t₁ - 1 + 1 - 2 = t₁ - 2 := by omega
              rw [this, mul_comm]
            _ ≤ ∑ t ∈ Icc 2 (t₁ - 1), (Pl t).card := sum_le_sum fun t ht =>
              (ht_good t (by have := (mem_Icc.mp ht).1; omega) (by have := (mem_Icc.mp ht).2; omega)).1
        omega
      have ht1_4 : 4 ≤ (Pl t₁).card := (ht_good t₁ (by omega) le_rfl).1
      have hPlt1_le_H2 : (Pl t₁).card ≤ H₂ :=
        single_le_sum (f := fun t => (Pl t).card) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨ht1_ge2, le_rfl⟩)
      omega
    -- Final pure-Nat contradiction from `hcomb`, `hsplit_all`, `hsplit_tail2`, `hlayer_tail2`, `hv_pop`, `htail_big`, `hX_ge`, `hdoubl`!
    omega

/- ### Section 4: Prime-Valuation Embedding & Rank-≤2 Sumset Lower Bound -/

/-- Ultrametric property of `Nat.factorization`: if `v_p(a) < v_p(b)` then `v_p(a + b) = v_p(a)`. -/
private lemma factorization_add_eq_left {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hlt : a.factorization p < b.factorization p) :
    (a + b).factorization p = a.factorization p := by
  set k := a.factorization p
  have hka : p ^ k ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
  have hkb : p ^ (k + 1) ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').mpr hlt
  have hka_not : ¬ p ^ (k + 1) ∣ a := fun hd => by
    have := (hp.pow_dvd_iff_le_factorization ha.ne').mp hd
    omega
  have hd_sum : p ^ k ∣ a + b := dvd_add hka (dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hkb)
  have hnd_sum : ¬ p ^ (k + 1) ∣ a + b := fun hd =>
    hka_not ((Nat.dvd_add_left hkb).mp hd)
  have hge : k ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hd_sum
  have hlt' : ¬ k + 1 ≤ (a + b).factorization p := fun hle =>
    hnd_sum ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hle)
  omega

/-- If a prime valuation `v_p` is injective on `S ⊆ ℕ_{>0}`, then `2 * |S + S| ≥ |S| * (|S| - 1)`. -/
private lemma sumset_ge_of_injOn_val {S : Finset ℕ} (hpos : ∀ a ∈ S, 0 < a)
    {p : ℕ} (hp : p.Prime) (hinj : Set.InjOn (fun a => a.factorization p) (S : Set ℕ)) :
    S.card * (S.card - 1) ≤ 2 * (S + S).card := by
  let U := (S ×ˢ S).filter fun q => q.1.factorization p < q.2.factorization p
  have hU_inj : Set.InjOn (fun q : ℕ × ℕ => q.1 + q.2) (U : Set (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ hsum
    dsimp only at hsum
    have h1 := mem_filter.mp hq₁; have h2 := mem_filter.mp hq₂
    have h1M := mem_product.mp h1.1; have h2M := mem_product.mp h2.1
    have hv1 := factorization_add_eq_left hp (hpos _ h1M.1) (hpos _ h1M.2) h1.2
    have hv2 := factorization_add_eq_left hp (hpos _ h2M.1) (hpos _ h2M.2) h2.2
    have hveq : q₁.1.factorization p = q₂.1.factorization p := by rw [← hv1, hsum, hv2]
    have hfst : q₁.1 = q₂.1 := hinj h1M.1 h2M.1 hveq
    exact Prod.ext hfst (by omega)
  have hU_sub : U.image (fun q => q.1 + q.2) ⊆ S + S := fun z hz => by
    rcases mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have hM := mem_product.mp (mem_filter.mp hab).1
    exact mem_add.mpr ⟨a, hM.1, b, hM.2, rfl⟩
  have hU_le : U.card ≤ (S + S).card := by
    rw [← card_image_of_injOn hU_inj]
    exact card_le_card hU_sub
  -- `2 * U.card = S.card * (S.card - 1)` because every off-diagonal pair has `v_p(a) ≠ v_p(b)`
  let U' := (S ×ˢ S).filter fun q => q.2.factorization p < q.1.factorization p
  have hswap : U'.card = U.card := by
    apply Finset.card_bij (fun q _ => (q.2, q.1))
    · intro q hq
      have h := mem_filter.mp hq; have hM := mem_product.mp h.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h.2⟩
    · intro q₁ _ q₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
    · intro q hq
      have h := mem_filter.mp hq; have hM := mem_product.mp h.1
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint U U' := by
    rw [disjoint_left]; intro q h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion : U ∪ U' = S.offDiag := by
    ext ⟨a, b⟩
    simp only [U, U', mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · exact ⟨ha, hb, fun h => by subst h; omega⟩
      · exact ⟨ha, hb, fun h => by subst h; omega⟩
    · rintro ⟨ha, hb, hne⟩
      have hne_v : a.factorization p ≠ b.factorization p := fun h => hne (hinj ha hb h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
  have h2U : 2 * U.card = S.card * (S.card - 1) := by
    have h1 : (U ∪ U').card = U.card + U'.card := card_union_of_disjoint hdisj
    rw [hunion, offDiag_card, hswap] at h1
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  omega

/-- Sum of off-diagonal pairs sharing a valuation `v_p`, bounded by `|B| * max_fiber`. -/
private lemma same_val_pairs_le {B : Finset ℕ} {p M : ℕ}
    (hM : ∀ u : ℕ, (B.filter fun a => a.factorization p = u).card ≤ M) :
    ((B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p = q.2.factorization p).card ≤
      B.card * M := by
  let S := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p = q.2.factorization p
  calc
    S.card = ∑ a ∈ B, (S.filter fun q => q.1 = a).card :=
      card_eq_sum_card_fiberwise fun q hq => (mem_product.mp (mem_filter.mp hq).1).1
    _ ≤ ∑ _a ∈ B, M := by
      apply sum_le_sum; intro a _
      have hsub : (S.filter fun q => q.1 = a).image Prod.snd ⊆
          B.filter fun b => b.factorization p = a.factorization p := by
        intro b hb
        rcases mem_image.mp hb with ⟨⟨x, y⟩, hxy, rfl⟩
        have hS := (mem_filter.mp hxy).1
        have hx : x = a := (mem_filter.mp hxy).2
        have hM' := mem_product.mp (mem_filter.mp hS).1
        have hv := (mem_filter.mp hS).2.2
        exact mem_filter.mpr ⟨hM'.2, by rw [← hv, hx]⟩
      have hinj : Set.InjOn Prod.snd ((S.filter fun q => q.1 = a) : Set (ℕ × ℕ)) := by
        intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hy
        exact Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hy
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans (hM (a.factorization p))
    _ = B.card * M := by simp

/-- For any two primes `p₁, p₂` whose valuation pair `(v_{p₁}, v_{p₂})` is injective on `B ⊆ ℕ_{>0}`,
the set of pairs `(a, b) ∈ B × B` with `v_{p₁}(a) < v_{p₁}(b) ∧ v_{p₂}(a) < v_{p₂}(b)` maps
injectively under `(a, b) ↦ a + b` into `B + B`. -/
private lemma card_increasing_pairs_le_sumset {B : Finset ℕ} (hpos : ∀ a ∈ B, 0 < a)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hinj : Set.InjOn (fun a => (a.factorization p₁, a.factorization p₂)) (B : Set ℕ)) :
    ((B ×ˢ B).filter fun q => q.1.factorization p₁ < q.2.factorization p₁ ∧
      q.1.factorization p₂ < q.2.factorization p₂).card ≤ (B + B).card := by
  let U := (B ×ˢ B).filter fun q => q.1.factorization p₁ < q.2.factorization p₁ ∧
      q.1.factorization p₂ < q.2.factorization p₂
  have hU_inj : Set.InjOn (fun q : ℕ × ℕ => q.1 + q.2) (U : Set (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ hsum
    dsimp only at hsum
    have h1 := mem_filter.mp hq₁; have h2 := mem_filter.mp hq₂
    have h1M := mem_product.mp h1.1; have h2M := mem_product.mp h2.1
    have hv11 := factorization_add_eq_left hp₁ (hpos _ h1M.1) (hpos _ h1M.2) h1.2.1
    have hv21 := factorization_add_eq_left hp₁ (hpos _ h2M.1) (hpos _ h2M.2) h2.2.1
    have hv12 := factorization_add_eq_left hp₂ (hpos _ h1M.1) (hpos _ h1M.2) h1.2.2
    have hv22 := factorization_add_eq_left hp₂ (hpos _ h2M.1) (hpos _ h2M.2) h2.2.2
    have hfst : q₁.1 = q₂.1 := hinj h1M.1 h2M.1 (Prod.ext (by dsimp only; rw [← hv11, hsum, hv21]) (by dsimp only; rw [← hv12, hsum, hv22]))
    exact Prod.ext hfst (by omega)
  have hsub : U.image (fun q => q.1 + q.2) ⊆ B + B := fun z hz => by
    rcases mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have hM := mem_product.mp (mem_filter.mp hab).1
    exact mem_add.mpr ⟨a, hM.1, b, hM.2, rfl⟩
  rw [← card_image_of_injOn hU_inj]
  exact card_le_card hsub

/-- Rank-≤2 `p`-adic + `2`-lacunarity quadratic sumset bound:
if `B ⊆ ℕ_{>0}` and the prime-valuation image `B.image φ ⊆ (P → ℝ)` has `affDim ≤ 2`,
then `B.card ^ 2 ≤ 576 * (B + B).card`. -/
private lemma sumset_quadratic_of_dim_le_two {B : Finset ℕ} (hpos : ∀ a ∈ B, 0 < a)
    {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_supp : ∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P)
    (hdim : affDim (B.image (fun a : ℕ => (fun p : P => (a.factorization p.1 : ℝ)))) ≤ 2) :
    B.card ^ 2 ≤ 576 * (B + B).card := by
  by_cases hsmall : B.card < 24
  · by_cases hne : B.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      have hle : B.card ≤ (B + B).card := by
        have hsub : B.image (b₀ + ·) ⊆ B + B := fun z hz => by
          rcases mem_image.mp hz with ⟨b, hb, rfl⟩
          exact mem_add.mpr ⟨b₀, hb₀, b, hb, rfl⟩
        rw [← card_image_of_injective B (add_right_injective b₀)]
        exact card_le_card hsub
      nlinarith
    · rw [not_nonempty_iff_eq_empty] at hne; subst hne; simp
  have hB24 : 24 ≤ B.card := by omega
  let φ : ℕ → (P → ℝ) := fun a p => (a.factorization p.1 : ℝ)
  have hφ_inj : Set.InjOn φ (B : Set ℕ) := by
    intro a ha b hb hab
    apply Nat.eq_of_factorization_eq (hpos a ha).ne' (hpos b hb).ne'
    intro q
    by_cases hqP : q ∈ P
    · have := congrFun hab ⟨q, hqP⟩
      dsimp only [φ] at this
      exact_mod_cast this
    · have ha0 : a.factorization q = 0 := by
        by_contra hnz
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)
        have hqd : q ∣ a := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)
        exact hqP (hP_supp a ha q hqp hqd)
      have hb0 : b.factorization q = 0 := by
        by_contra hnz
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)
        have hqd : q ∣ b := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)
        exact hqP (hP_supp b hb q hqp hqd)
      rw [ha0, hb0]
  let W := diffSpan (B.image φ)
  have hdim_pos : 1 ≤ Module.finrank ℝ W := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < B.card)
    have hne : φ a - φ b ≠ 0 := sub_ne_zero.mpr fun h => hab (hφ_inj ha hb h)
    have hmem : φ a - φ b ∈ W := sub_mem_diffSpan (mem_image_of_mem φ ha) (mem_image_of_mem φ hb)
    have hbot : W ≠ ⊥ := fun hb0 => hne (by rw [hb0] at hmem; exact hmem)
    exact Nat.pos_of_ne_zero fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  have hdim_cases : Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2 := by
    change affDim (B.image φ) ≤ 2 at hdim
    change Module.finrank ℝ W ≤ 2 at hdim
    omega
  rcases hdim_cases with hdim1 | hdim2
  · -- Case `dim W = 1`: some single prime valuation `v_p` is injective on `B`!
    let e := Module.finBasisOfFinrankEq ℝ W hdim1
    have he0 : (e 0).1 ≠ 0 := fun h0 => (e.ne_zero 0) (Subtype.ext h0)
    have hex_p : ∃ p : P, (e 0).1 p ≠ 0 := by
      by_contra hall; push Not at hall; exact he0 (funext hall)
    obtain ⟨p, hp_ne⟩ := hex_p
    have hinj_p : Set.InjOn (fun a => a.factorization p.1) (B : Set ℕ) := by
      intro a ha b hb hab
      have hmem : φ a - φ b ∈ W := sub_mem_diffSpan (mem_image_of_mem φ ha) (mem_image_of_mem φ hb)
      have hrep := e.sum_repr ⟨φ a - φ b, hmem⟩
      rw [Fin.sum_univ_one] at hrep
      set c := e.repr ⟨φ a - φ b, hmem⟩ 0
      have hval : φ a - φ b = c • (e 0).1 := congrArg Subtype.val hrep.symm
      have hp0 : (φ a - φ b) p = 0 := by
        simp only [Pi.sub_apply, φ, hab, sub_self]
      rw [hval, Pi.smul_apply, smul_eq_mul] at hp0
      have hc0 : c = 0 := (mul_eq_zero.mp hp0).resolve_right hp_ne
      rw [hc0, zero_smul] at hval
      exact hφ_inj ha hb (sub_eq_zero.mp hval)
    have h := sumset_ge_of_injOn_val hpos (hP_prime p.1 p.2) hinj_p
    have h1 : B.card * B.card ≤ 2 * (B.card * (B.card - 1)) := by
      have hle : B.card ≤ 2 * (B.card - 1) := by omega
      calc B.card * B.card ≤ B.card * (2 * (B.card - 1)) := Nat.mul_le_mul_left _ hle
        _ = 2 * (B.card * (B.card - 1)) := by ring
    nlinarith
  · -- Case `dim W = 2`: pick basis `e 0, e 1` of `W` and 2×2 invertible prime pair `(p₁, p₂)`!
    let e := Module.finBasisOfFinrankEq ℝ W hdim2
    let u₁ : P → ℝ := (e 0).1
    let u₂ : P → ℝ := (e 1).1
    have hu₁_ne : u₁ ≠ 0 := fun h0 => (e.ne_zero 0) (Subtype.ext h0)
    obtain ⟨p₁, hp₁_ne⟩ : ∃ p₁ : P, u₁ p₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₁_ne (funext hall)
    have hv_ne : u₂ - (u₂ p₁ / u₁ p₁) • u₁ ≠ 0 := by
      intro h0
      have hW : (e 1 : W) - (u₂ p₁ / u₁ p₁) • (e 0 : W) = 0 := Subtype.ext h0
      have hrepr := congrArg (fun x => e.repr x 1) hW
      simp at hrepr
    obtain ⟨p₂, hp₂_ne⟩ : ∃ p₂ : P, (u₂ - (u₂ p₁ / u₁ p₁) • u₁) p₂ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    let Δ : ℝ := u₁ p₁ * u₂ p₂ - u₁ p₂ * u₂ p₁
    have hΔ : Δ ≠ 0 := by
      intro h0
      apply hp₂_ne
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have : u₁ p₁ * (u₂ p₂ - u₂ p₁ / u₁ p₁ * u₁ p₂) = Δ := by
        dsimp [Δ]; field_simp [hp₁_ne]
      have : u₁ p₁ * (u₂ p₂ - u₂ p₁ / u₁ p₁ * u₁ p₂) = 0 := by rw [this, h0]
      exact (mul_eq_zero.mp this).resolve_left hp₁_ne
    let α (r : P) : ℝ := (u₁ r * u₂ p₂ - u₂ r * u₁ p₂) / Δ
    let β (r : P) : ℝ := (u₁ p₁ * u₂ r - u₂ p₁ * u₁ r) / Δ
    have hlin : ∀ r : P, ∀ w ∈ W, w r = α r * w p₁ + β r * w p₂ := by
      intro r w hw
      have hrep := e.sum_repr ⟨w, hw⟩
      rw [Fin.sum_univ_two] at hrep
      set c₁ := e.repr ⟨w, hw⟩ 0
      set c₂ := e.repr ⟨w, hw⟩ 1
      have hw_eq : w = c₁ • u₁ + c₂ • u₂ := congrArg Subtype.val hrep.symm
      rw [hw_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, β]
      field_simp [hΔ]
      dsimp [Δ]; ring
    have hdiff_lin : ∀ r : P, ∀ a ∈ B, ∀ b ∈ B,
        (b.factorization r.1 : ℝ) - (a.factorization r.1 : ℝ) =
        α r * ((b.factorization p₁.1 : ℝ) - (a.factorization p₁.1 : ℝ)) +
        β r * ((b.factorization p₂.1 : ℝ) - (a.factorization p₂.1 : ℝ)) := by
      intro r a ha b hb
      exact hlin r (φ b - φ a) (sub_mem_diffSpan (mem_image_of_mem φ hb) (mem_image_of_mem φ ha))
    have hinj_12 : Set.InjOn (fun a => (a.factorization p₁.1, a.factorization p₂.1)) (B : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      apply hφ_inj ha hb
      ext r
      have hr := hdiff_lin r a ha b hb
      rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hr
      have : (b.factorization r.1 : ℝ) = (a.factorization r.1 : ℝ) := by linarith
      exact this.symm
    -- Helper: if any fiber of a prime `q` where another prime is injective has size `≥ B.card / 12`, done!
    have hfiber_win : ∀ (q₁ q₂ : P),
        Set.InjOn (fun a => (a.factorization q₁.1, a.factorization q₂.1)) (B : Set ℕ) →
        (∃ u : ℕ, B.card ≤ 12 * (B.filter fun a => a.factorization q₁.1 = u).card) →
        B.card ^ 2 ≤ 576 * (B + B).card := by
      intro q₁ q₂ hinjq ⟨u, hu⟩
      let F := B.filter fun a => a.factorization q₁.1 = u
      have hF_inj : Set.InjOn (fun a => a.factorization q₂.1) (F : Set ℕ) := fun a ha b hb hab =>
        hinjq (mem_filter.mp ha).1 (mem_filter.mp hb).1
          (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab)
      have hF_sum := sumset_ge_of_injOn_val (fun a ha => hpos a (mem_filter.mp ha).1)
        (hP_prime q₂.1 q₂.2) hF_inj
      have hF_le : (F + F).card ≤ (B + B).card :=
        card_le_card (add_subset_add (filter_subset _ B) (filter_subset _ B))
      change B.card ≤ 12 * F.card at hu
      have hF2 : 2 ≤ F.card := by omega
      have hsq : F.card * F.card ≤ 2 * (F.card * (F.card - 1)) := by
        have hle : F.card ≤ 2 * (F.card - 1) := by omega
        calc F.card * F.card ≤ F.card * (2 * (F.card - 1)) := Nat.mul_le_mul_left _ hle
          _ = 2 * (F.card * (F.card - 1)) := by ring
      have hBsq : B.card ^ 2 ≤ (12 * F.card) ^ 2 := Nat.pow_le_pow_left hu 2
      calc B.card ^ 2 ≤ (12 * F.card) ^ 2 := hBsq
        _ = 144 * (F.card * F.card) := by ring
        _ ≤ 144 * (2 * (F.card * (F.card - 1))) := Nat.mul_le_mul_left _ hsq
        _ ≤ 144 * (2 * (2 * (F + F).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF_sum)
        _ = 576 * (F + F).card := by ring
        _ ≤ 576 * (B + B).card := Nat.mul_le_mul_left _ hF_le
    by_cases hf1 : ∃ u : ℕ, B.card ≤ 12 * (B.filter fun a => a.factorization p₁.1 = u).card
    · exact hfiber_win p₁ p₂ hinj_12 hf1
    by_cases hf2 : ∃ u : ℕ, B.card ≤ 12 * (B.filter fun a => a.factorization p₂.1 = u).card
    · exact hfiber_win p₂ p₁ (fun a ha b hb h => hinj_12 ha hb (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)) hf2
    push Not at hf1 hf2
    -- Now every `p₁`-fiber and `p₂`-fiber has size `< B.card / 12`, so `12 * card < B.card`!
    -- Split on whether `∀ r : P, 0 ≤ α r ∧ 0 ≤ β r`!
    by_cases hall_nonneg : ∀ r : P, 0 ≤ α r ∧ 0 ≤ β r
    · -- Subcase 6B: every `p₁`-fiber and `p₂`-fiber is `2`-lacunary!
      have hlac1 : ∀ u : ℕ, ∀ a ∈ B.filter (fun x => x.factorization p₁.1 = u),
          ∀ b ∈ B.filter (fun x => x.factorization p₁.1 = u), a < b → 2 * a ≤ b := by
        intro u a ha b hb hab
        have haB := (mem_filter.mp ha).1; have ha1 := (mem_filter.mp ha).2
        have hbB := (mem_filter.mp hb).1; have hb1 := (mem_filter.mp hb).2
        have hne2 : a.factorization p₂.1 ≠ b.factorization p₂.1 := fun h =>
          (ne_of_lt hab) (hinj_12 haB hbB (Prod.ext (ha1.trans hb1.symm) h))
        -- Show `a.factorization p₂.1 < b.factorization p₂.1` (otherwise `b ∣ a`, contradicting `a < b`!)
        have hlt2 : a.factorization p₂.1 < b.factorization p₂.1 := by
          by_contra hge
          have hgt : b.factorization p₂.1 < a.factorization p₂.1 := by omega
          have hdvd_ba : b ∣ a := by
            rw [← Nat.factorization_le_iff_dvd (hpos b hbB).ne' (hpos a haB).ne']
            intro q
            by_cases hqP : q ∈ P
            · have hlinq := hdiff_lin ⟨q, hqP⟩ b hbB a haB
              rw [hb1, ha1, sub_self, mul_zero, zero_add] at hlinq
              have hβ := (hall_nonneg ⟨q, hqP⟩).2
              have hpos2 : (0 : ℝ) < (a.factorization p₂.1 : ℝ) - (b.factorization p₂.1 : ℝ) := by
                have : (b.factorization p₂.1 : ℝ) < (a.factorization p₂.1 : ℝ) := by exact_mod_cast hgt
                linarith
              have hnn : (0 : ℝ) ≤ (a.factorization q : ℝ) - (b.factorization q : ℝ) := by
                rw [hlinq]; exact mul_nonneg hβ hpos2.le
              have : (b.factorization q : ℝ) ≤ (a.factorization q : ℝ) := by linarith
              exact_mod_cast this
            · have hb0 : b.factorization q = 0 := by
                by_contra hnz
                exact hqP (hP_supp b hbB q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
                  (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
              rw [hb0]; exact Nat.zero_le _
          have hle_ba : b ≤ a := Nat.le_of_dvd (hpos a haB) hdvd_ba
          omega
        -- Now `p₂.1 * a ∣ b`!
        have hdvd_p2a : p₂.1 * a ∣ b := by
          have hp2_pos : 0 < p₂.1 := (hP_prime p₂.1 p₂.2).pos
          rw [← Nat.factorization_le_iff_dvd (mul_pos hp2_pos (hpos a haB)).ne' (hpos b hbB).ne']
          intro q
          rw [Nat.factorization_mul hp2_pos.ne' (hpos a haB).ne', Finsupp.add_apply,
            (hP_prime p₂.1 p₂.2).factorization, Finsupp.single_apply]
          by_cases hqp2 : p₂.1 = q
          · subst hqp2; simp; omega
          · simp only [hqp2, ↓reduceIte, zero_add]
            by_cases hqP : q ∈ P
            · have hlinq := hdiff_lin ⟨q, hqP⟩ a haB b hbB
              rw [ha1, hb1, sub_self, mul_zero, zero_add] at hlinq
              have hβ := (hall_nonneg ⟨q, hqP⟩).2
              have hpos2 : (0 : ℝ) < (b.factorization p₂.1 : ℝ) - (a.factorization p₂.1 : ℝ) := by
                have : (a.factorization p₂.1 : ℝ) < (b.factorization p₂.1 : ℝ) := by exact_mod_cast hlt2
                linarith
              have hnn : (0 : ℝ) ≤ (b.factorization q : ℝ) - (a.factorization q : ℝ) := by
                rw [hlinq]; exact mul_nonneg hβ hpos2.le
              have : (a.factorization q : ℝ) ≤ (b.factorization q : ℝ) := by linarith
              exact_mod_cast this
            · have ha0 : a.factorization q = 0 := by
                by_contra hnz
                exact hqP (hP_supp a haB q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
                  (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
              rw [ha0]; exact Nat.zero_le _
        have hle := Nat.le_of_dvd (hpos b hbB) hdvd_p2a
        have hp2_ge2 : 2 ≤ p₂.1 := (hP_prime p₂.1 p₂.2).two_le
        nlinarith
      have hlac2 : ∀ w : ℕ, ∀ a ∈ B.filter (fun x => x.factorization p₂.1 = w),
          ∀ b ∈ B.filter (fun x => x.factorization p₂.1 = w), a < b → 2 * a ≤ b := by
        intro w a ha b hb hab
        have haB := (mem_filter.mp ha).1; have ha2 := (mem_filter.mp ha).2
        have hbB := (mem_filter.mp hb).1; have hb2 := (mem_filter.mp hb).2
        have hne1 : a.factorization p₁.1 ≠ b.factorization p₁.1 := fun h =>
          (ne_of_lt hab) (hinj_12 haB hbB (Prod.ext h (ha2.trans hb2.symm)))
        have hlt1 : a.factorization p₁.1 < b.factorization p₁.1 := by
          by_contra hge
          have hgt : b.factorization p₁.1 < a.factorization p₁.1 := by omega
          have hdvd_ba : b ∣ a := by
            rw [← Nat.factorization_le_iff_dvd (hpos b hbB).ne' (hpos a haB).ne']
            intro q
            by_cases hqP : q ∈ P
            · have hlinq := hdiff_lin ⟨q, hqP⟩ b hbB a haB
              rw [hb2, ha2, sub_self, mul_zero, add_zero] at hlinq
              have hα := (hall_nonneg ⟨q, hqP⟩).1
              have hpos1 : (0 : ℝ) < (a.factorization p₁.1 : ℝ) - (b.factorization p₁.1 : ℝ) := by
                have : (b.factorization p₁.1 : ℝ) < (a.factorization p₁.1 : ℝ) := by exact_mod_cast hgt
                linarith
              have hnn : (0 : ℝ) ≤ (a.factorization q : ℝ) - (b.factorization q : ℝ) := by
                rw [hlinq]; exact mul_nonneg hα hpos1.le
              have : (b.factorization q : ℝ) ≤ (a.factorization q : ℝ) := by linarith
              exact_mod_cast this
            · have hb0 : b.factorization q = 0 := by
                by_contra hnz
                exact hqP (hP_supp b hbB q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
                  (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
              rw [hb0]; exact Nat.zero_le _
          have hle_ba : b ≤ a := Nat.le_of_dvd (hpos a haB) hdvd_ba
          omega
        have hdvd_p1a : p₁.1 * a ∣ b := by
          have hp1_pos : 0 < p₁.1 := (hP_prime p₁.1 p₁.2).pos
          rw [← Nat.factorization_le_iff_dvd (mul_pos hp1_pos (hpos a haB)).ne' (hpos b hbB).ne']
          intro q
          rw [Nat.factorization_mul hp1_pos.ne' (hpos a haB).ne', Finsupp.add_apply,
            (hP_prime p₁.1 p₁.2).factorization, Finsupp.single_apply]
          by_cases hqp1 : p₁.1 = q
          · subst hqp1; simp; omega
          · simp only [hqp1, ↓reduceIte, zero_add]
            by_cases hqP : q ∈ P
            · have hlinq := hdiff_lin ⟨q, hqP⟩ a haB b hbB
              rw [ha2, hb2, sub_self, mul_zero, add_zero] at hlinq
              have hα := (hall_nonneg ⟨q, hqP⟩).1
              have hpos1 : (0 : ℝ) < (b.factorization p₁.1 : ℝ) - (a.factorization p₁.1 : ℝ) := by
                have : (a.factorization p₁.1 : ℝ) < (b.factorization p₁.1 : ℝ) := by exact_mod_cast hlt1
                linarith
              have hnn : (0 : ℝ) ≤ (b.factorization q : ℝ) - (a.factorization q : ℝ) := by
                rw [hlinq]; exact mul_nonneg hα hpos1.le
              have : (a.factorization q : ℝ) ≤ (b.factorization q : ℝ) := by linarith
              exact_mod_cast this
            · have ha0 : a.factorization q = 0 := by
                by_contra hnz
                exact hqP (hP_supp a haB q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
                  (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
              rw [ha0]; exact Nat.zero_le _
        have hle := Nat.le_of_dvd (hpos b hbB) hdvd_p1a
        have hp1_ge2 : 2 ≤ p₁.1 := (hP_prime p₁.1 p₁.2).two_le
        nlinarith
      -- Bound Case 3 (`v_1(a)<v_1(b) ∧ v_2(a)<v_2(b)`) and Case 4 (`v_1(a)<v_1(b) ∧ v_2(b)<v_2(a)`)!
      let C3 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
          q.1.factorization p₂.1 < q.2.factorization p₂.1
      let C4 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
          q.2.factorization p₂.1 < q.1.factorization p₂.1
      have hC3_le : C3.card ≤ (B + B).card :=
        card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime p₂.1 p₂.2) hinj_12
      -- On `C4`, `(a, b) ↦ a + b` is at most `2`-to-`1` by `2`-lacunarity of fibers!
      have hC4_le : C4.card ≤ 2 * (B + B).card := by
        let C4a := C4.filter fun q => q.2 ≤ q.1
        let C4b := C4.filter fun q => q.1 < q.2
        have hsplit : C4.card = C4a.card + C4b.card := by
          rw [← card_union_of_disjoint (by rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
          congr 1; ext q; simp only [C4a, C4b, mem_union, mem_filter]
          exact ⟨fun h => by rcases le_or_gt q.2 q.1 with hle | hgt; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, hgt⟩,
            fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
        have hC4a_inj : Set.InjOn (fun q : ℕ × ℕ => q.1 + q.2) (C4a : Set (ℕ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ hsum
          dsimp only at hsum
          have h1 := mem_filter.mp hq₁; have h2 := mem_filter.mp hq₂
          have h1C := mem_filter.mp h1.1; have h2C := mem_filter.mp h2.1
          have h1M := mem_product.mp h1C.1; have h2M := mem_product.mp h2C.1
          have hv1 := factorization_add_eq_left (hP_prime p₁.1 p₁.2) (hpos _ h1M.1) (hpos _ h1M.2) h1C.2.1
          have hv2 := factorization_add_eq_left (hP_prime p₁.1 p₁.2) (hpos _ h2M.1) (hpos _ h2M.2) h2C.2.1
          have hsame : q₁.1.factorization p₁.1 = q₂.1.factorization p₁.1 := by rw [← hv1, hsum, hv2]
          have hfst : q₁.1 = q₂.1 := by
            rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
            · have h2le := hlac1 (q₁.1.factorization p₁.1) q₁.1 (mem_filter.mpr ⟨h1M.1, rfl⟩)
                q₂.1 (mem_filter.mpr ⟨h2M.1, hsame.symm⟩) hlt
              have hpos2 := hpos q₂.2 h2M.2
              omega
            · exact heq
            · have h2le := hlac1 (q₁.1.factorization p₁.1) q₂.1 (mem_filter.mpr ⟨h2M.1, hsame.symm⟩)
                q₁.1 (mem_filter.mpr ⟨h1M.1, rfl⟩) hgt
              have hpos1 := hpos q₁.2 h1M.2
              omega
          exact Prod.ext hfst (by omega)
        have hC4b_inj : Set.InjOn (fun q : ℕ × ℕ => q.1 + q.2) (C4b : Set (ℕ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ hsum
          dsimp only at hsum
          have h1 := mem_filter.mp hq₁; have h2 := mem_filter.mp hq₂
          have h1C := mem_filter.mp h1.1; have h2C := mem_filter.mp h2.1
          have h1M := mem_product.mp h1C.1; have h2M := mem_product.mp h2C.1
          have hv1 : (q₁.2 + q₁.1).factorization p₂.1 = q₁.2.factorization p₂.1 :=
            factorization_add_eq_left (hP_prime p₂.1 p₂.2) (hpos _ h1M.2) (hpos _ h1M.1) h1C.2.2
          have hv2 : (q₂.2 + q₂.1).factorization p₂.1 = q₂.2.factorization p₂.1 :=
            factorization_add_eq_left (hP_prime p₂.1 p₂.2) (hpos _ h2M.2) (hpos _ h2M.1) h2C.2.2
          have hsame : q₁.2.factorization p₂.1 = q₂.2.factorization p₂.1 := by
            rw [← hv1, add_comm q₁.2 q₁.1, hsum, add_comm q₂.1 q₂.2, hv2]
          have hsnd : q₁.2 = q₂.2 := by
            rcases lt_trichotomy q₁.2 q₂.2 with hlt | heq | hgt
            · have h2le := hlac2 (q₁.2.factorization p₂.1) q₁.2 (mem_filter.mpr ⟨h1M.2, rfl⟩)
                q₂.2 (mem_filter.mpr ⟨h2M.2, hsame.symm⟩) hlt
              have hpos2 := hpos q₂.1 h2M.1
              omega
            · exact heq
            · have h2le := hlac2 (q₁.2.factorization p₂.1) q₂.2 (mem_filter.mpr ⟨h2M.2, hsame.symm⟩)
                q₁.2 (mem_filter.mpr ⟨h1M.2, rfl⟩) hgt
              have hpos1 := hpos q₁.1 h1M.1
              omega
          exact Prod.ext (by omega) hsnd
        have ha_le : C4a.card ≤ (B + B).card := by
          rw [← card_image_of_injOn hC4a_inj]
          apply card_le_card; intro z hz
          rcases mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
          have hM := mem_product.mp (mem_filter.mp (mem_filter.mp hab).1).1
          exact mem_add.mpr ⟨a, hM.1, b, hM.2, rfl⟩
        have hb_le : C4b.card ≤ (B + B).card := by
          rw [← card_image_of_injOn hC4b_inj]
          apply card_le_card; intro z hz
          rcases mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
          have hM := mem_product.mp (mem_filter.mp (mem_filter.mp hab).1).1
          exact mem_add.mpr ⟨a, hM.1, b, hM.2, rfl⟩
        omega
      -- Every off-diagonal pair in `B × B` either collides on `p₁`, collides on `p₂`, or is in `C3 ∪ C4` (or swapped)!
      let E1 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₁.1 = q.2.factorization p₁.1
      let E2 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₂.1 = q.2.factorization p₂.1
      let Good := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 ≠ q.2.factorization p₁.1 ∧
          q.1.factorization p₂.1 ≠ q.2.factorization p₂.1
      have hcover : B.offDiag ⊆ E1 ∪ E2 ∪ Good := by
        intro ⟨a, b⟩ hab
        have h := mem_offDiag.mp hab
        by_cases h1 : a.factorization p₁.1 = b.factorization p₁.1
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h1⟩))
        · by_cases h2 : a.factorization p₂.1 = b.factorization p₂.1
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h2⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h1, h2⟩)
      have hGood_eq : Good.card = 2 * (C3.card + C4.card) := by
        let G_lt := Good.filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1
        let G_gt := Good.filter fun q => q.2.factorization p₁.1 < q.1.factorization p₁.1
        have hswap : G_gt.card = G_lt.card := by
          apply Finset.card_bij (fun q _ => (q.2, q.1))
          · intro q hq
            have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩
          · intro q₁ _ q₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
          · intro q hq
            have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
            exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩, rfl⟩
        have hGsplit : Good.card = G_lt.card + G_gt.card := by
          rw [← card_union_of_disjoint (by rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
          congr 1; ext q; simp only [G_lt, G_gt, Good, mem_union, mem_filter]
          constructor
          · intro h; rcases lt_or_gt_of_ne h.2.1 with hlt | hgt
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hgt⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hGlt_eq : G_lt = C3 ∪ C4 := by
          ext q; simp only [G_lt, Good, C3, C4, mem_union, mem_filter]
          constructor
          · rintro ⟨⟨hM, _, hne2⟩, hlt1⟩
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
            · exact Or.inl ⟨hM, hlt1, hlt2⟩
            · exact Or.inr ⟨hM, hlt1, hgt2⟩
          · rintro (⟨hM, hlt1, hlt2⟩ | ⟨hM, hlt1, hgt2⟩)
            · exact ⟨⟨hM, ne_of_lt hlt1, ne_of_lt hlt2⟩, hlt1⟩
            · exact ⟨⟨hM, ne_of_lt hlt1, ne_of_gt hgt2⟩, hlt1⟩
        have hdisj34 : Disjoint C3 C4 := by
          rw [disjoint_left]; intro q h1 h2
          have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
        rw [hGsplit, hswap, hGlt_eq, card_union_of_disjoint hdisj34]; omega
      have hE1_le : 12 * E1.card ≤ B.card * B.card := by
        have h := same_val_pairs_le (B := B) (p := p₁.1) (M := B.card / 12) (fun u => by have := hf1 u; omega)
        have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
        calc
          12 * E1.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
          _ = B.card * (12 * (B.card / 12)) := by ring
          _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
      have hE2_le : 12 * E2.card ≤ B.card * B.card := by
        have h := same_val_pairs_le (B := B) (p := p₂.1) (M := B.card / 12) (fun u => by have := hf2 u; omega)
        have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
        calc
          12 * E2.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
          _ = B.card * (12 * (B.card / 12)) := by ring
          _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
      have hoff : B.card * (B.card - 1) ≤ E1.card + E2.card + Good.card := by
        have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        rw [offDiag_card] at h1
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        exact h1
      have hBsub : B.card * B.card ≤ B.card * (B.card - 1) + B.card := by
        have h1 : B.card = (B.card - 1) + 1 := by omega
        exact ((congrArg (B.card * ·) h1).trans (by ring)).le
      nlinarith
    · -- Subcase 6A: `∃ r : P, α r < 0 ∨ β r < 0`!
      push Not at hall_nonneg
      obtain ⟨r, hr_neg⟩ := hall_nonneg
      have hr_lt : α r < 0 ∨ β r < 0 := by
        by_cases hα : 0 ≤ α r
        · exact Or.inr (hr_neg hα)
        · exact Or.inl (lt_of_not_ge hα)
      by_cases hα0 : α r = 0
      · -- `α r = 0, β r < 0`: `(v_{p₁}, v_r)` is injective and handles `C4` 1-to-1!
        have hβ_lt : β r < 0 := hr_lt.resolve_left (by linarith)
        have hinj_1r : Set.InjOn (fun a => (a.factorization p₁.1, a.factorization r.1)) (B : Set ℕ) := by
          intro a ha b hb hab
          obtain ⟨h1, hr⟩ := Prod.mk.inj hab
          have hlinr := hdiff_lin r a ha b hb
          rw [h1, hr, sub_self, sub_self, mul_zero, zero_add] at hlinr
          have h2R : (b.factorization p₂.1 : ℝ) - (a.factorization p₂.1 : ℝ) = 0 :=
            (mul_eq_zero.mp hlinr.symm).resolve_left (ne_of_lt hβ_lt)
          have h2 : a.factorization p₂.1 = b.factorization p₂.1 := by
            have : (a.factorization p₂.1 : ℝ) = (b.factorization p₂.1 : ℝ) := by linarith
            exact_mod_cast this
          exact hinj_12 ha hb (Prod.ext h1 h2)
        let C3 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 < q.2.factorization p₂.1
        let C4 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.2.factorization p₂.1 < q.1.factorization p₂.1
        have hC3_le : C3.card ≤ (B + B).card :=
          card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime p₂.1 p₂.2) hinj_12
        have hC4_sub : C4 ⊆ (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.1.factorization r.1 < q.2.factorization r.1 := by
          intro ⟨a, b⟩ hab
          have h := mem_filter.mp hab; have hM := mem_product.mp h.1
          have hlinr := hdiff_lin r a hM.1 b hM.2
          rw [hα0, zero_mul, zero_add] at hlinr
          have hneg2 : (b.factorization p₂.1 : ℝ) - (a.factorization p₂.1 : ℝ) < 0 := by
            have : (b.factorization p₂.1 : ℝ) < (a.factorization p₂.1 : ℝ) := by exact_mod_cast h.2.2
            linarith
          have hpos_r : (0 : ℝ) < (b.factorization r.1 : ℝ) - (a.factorization r.1 : ℝ) := by
            rw [hlinr]; exact mul_pos_of_neg_of_neg hβ_lt hneg2
          have hlt_r : a.factorization r.1 < b.factorization r.1 := by
            have : (a.factorization r.1 : ℝ) < (b.factorization r.1 : ℝ) := by linarith
            exact_mod_cast this
          exact mem_filter.mpr ⟨h.1, h.2.1, hlt_r⟩
        have hC4_le : C4.card ≤ (B + B).card :=
          (card_le_card hC4_sub).trans
            (card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime r.1 r.2) hinj_1r)
        let E1 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₁.1 = q.2.factorization p₁.1
        let E2 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₂.1 = q.2.factorization p₂.1
        let Good := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 ≠ q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 ≠ q.2.factorization p₂.1
        have hcover : B.offDiag ⊆ E1 ∪ E2 ∪ Good := by
          intro ⟨a, b⟩ hab; have h := mem_offDiag.mp hab
          by_cases h1 : a.factorization p₁.1 = b.factorization p₁.1
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h1⟩))
          · by_cases h2 : a.factorization p₂.1 = b.factorization p₂.1
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h2⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h1, h2⟩)
        have hGood_eq : Good.card = 2 * (C3.card + C4.card) := by
          let G_lt := Good.filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1
          let G_gt := Good.filter fun q => q.2.factorization p₁.1 < q.1.factorization p₁.1
          have hswap : G_gt.card = G_lt.card := by
            apply Finset.card_bij (fun q _ => (q.2, q.1))
            · intro q hq
              have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩
            · intro q₁ _ q₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
            · intro q hq
              have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
              exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩, rfl⟩
          have hGsplit : Good.card = G_lt.card + G_gt.card := by
            rw [← card_union_of_disjoint (by rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
            congr 1; ext q; simp only [G_lt, G_gt, Good, mem_union, mem_filter]
            exact ⟨fun h => by rcases lt_or_gt_of_ne h.2.1 with hlt | hgt; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩,
              fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
          have hGlt_eq : G_lt = C3 ∪ C4 := by
            ext q; simp only [G_lt, Good, C3, C4, mem_union, mem_filter]
            exact ⟨fun ⟨⟨hM, _, hne2⟩, hlt1⟩ => by
                rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
                · exact Or.inl ⟨hM, hlt1, hlt2⟩
                · exact Or.inr ⟨hM, hlt1, hgt2⟩,
              fun h => by rcases h with ⟨hM, h1, h2⟩ | ⟨hM, h1, h2⟩
                          · exact ⟨⟨hM, ne_of_lt h1, ne_of_lt h2⟩, h1⟩
                          · exact ⟨⟨hM, ne_of_lt h1, ne_of_gt h2⟩, h1⟩⟩
          have hdisj34 : Disjoint C3 C4 := by
            rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
          rw [hGsplit, hswap, hGlt_eq, card_union_of_disjoint hdisj34]; omega
        have hE1_le : 12 * E1.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₁.1) (M := B.card / 12) (fun u => by have := hf1 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E1.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hE2_le : 12 * E2.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₂.1) (M := B.card / 12) (fun u => by have := hf2 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E2.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hoff : B.card * (B.card - 1) ≤ E1.card + E2.card + Good.card := by
          have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          rw [offDiag_card] at h1
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          exact h1
        have hBsub : B.card * B.card ≤ B.card * (B.card - 1) + B.card := by
          have h1 : B.card = (B.card - 1) + 1 := by omega
          exact ((congrArg (B.card * ·) h1).trans (by ring)).le
        nlinarith
      by_cases hβ0 : β r = 0
      · -- `α r < 0, β r = 0`: `(v_r, v_{p₂})` is injective and handles `C4` (swapped!) 1-to-1!
        have hα_lt : α r < 0 := hr_lt.resolve_right (by linarith)
        have hinj_r2 : Set.InjOn (fun a => (a.factorization r.1, a.factorization p₂.1)) (B : Set ℕ) := by
          intro a ha b hb hab
          obtain ⟨hr, h2⟩ := Prod.mk.inj hab
          have hlinr := hdiff_lin r a ha b hb
          rw [hr, h2, sub_self, sub_self, mul_zero, add_zero] at hlinr
          have h1R : (b.factorization p₁.1 : ℝ) - (a.factorization p₁.1 : ℝ) = 0 :=
            (mul_eq_zero.mp hlinr.symm).resolve_left (ne_of_lt hα_lt)
          have h1 : a.factorization p₁.1 = b.factorization p₁.1 := by
            have : (a.factorization p₁.1 : ℝ) = (b.factorization p₁.1 : ℝ) := by linarith
            exact_mod_cast this
          exact hinj_12 ha hb (Prod.ext h1 h2)
        let C3 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 < q.2.factorization p₂.1
        let C4 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.2.factorization p₂.1 < q.1.factorization p₂.1
        have hC3_le : C3.card ≤ (B + B).card :=
          card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime p₂.1 p₂.2) hinj_12
        have hC4_le : C4.card ≤ (B + B).card := by
          let U := (B ×ˢ B).filter fun q => q.1.factorization r.1 < q.2.factorization r.1 ∧
              q.1.factorization p₂.1 < q.2.factorization p₂.1
          have hswap_le : C4.card ≤ U.card := by
            have hsub : C4.image Prod.swap ⊆ U := by
              intro ⟨b, a⟩ hba
              rcases mem_image.mp hba with ⟨⟨a', b'⟩, hab, heq⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have h := mem_filter.mp hab; have hM := mem_product.mp h.1
              have hlinr := hdiff_lin r a' hM.1 b' hM.2
              rw [hβ0, zero_mul, add_zero] at hlinr
              have hpos1 : (0 : ℝ) < (b'.factorization p₁.1 : ℝ) - (a'.factorization p₁.1 : ℝ) := by
                have : (a'.factorization p₁.1 : ℝ) < (b'.factorization p₁.1 : ℝ) := by exact_mod_cast h.2.1
                linarith
              have hneg_r : (b'.factorization r.1 : ℝ) - (a'.factorization r.1 : ℝ) < 0 := by
                rw [hlinr]; exact mul_neg_of_neg_of_pos hα_lt hpos1
              have hlt_r : b'.factorization r.1 < a'.factorization r.1 := by
                have : (b'.factorization r.1 : ℝ) < (a'.factorization r.1 : ℝ) := by linarith
                exact_mod_cast this
              exact mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hlt_r, h.2.2⟩
            rw [← card_image_of_injective C4 Prod.swap_injective]
            exact card_le_card hsub
          exact hswap_le.trans (card_increasing_pairs_le_sumset hpos (hP_prime r.1 r.2) (hP_prime p₂.1 p₂.2) hinj_r2)
        let E1 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₁.1 = q.2.factorization p₁.1
        let E2 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₂.1 = q.2.factorization p₂.1
        let Good := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 ≠ q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 ≠ q.2.factorization p₂.1
        have hcover : B.offDiag ⊆ E1 ∪ E2 ∪ Good := by
          intro ⟨a, b⟩ hab; have h := mem_offDiag.mp hab
          by_cases h1 : a.factorization p₁.1 = b.factorization p₁.1
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h1⟩))
          · by_cases h2 : a.factorization p₂.1 = b.factorization p₂.1
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h2⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h1, h2⟩)
        have hGood_eq : Good.card = 2 * (C3.card + C4.card) := by
          let G_lt := Good.filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1
          let G_gt := Good.filter fun q => q.2.factorization p₁.1 < q.1.factorization p₁.1
          have hswap : G_gt.card = G_lt.card := by
            apply Finset.card_bij (fun q _ => (q.2, q.1))
            · intro q hq
              have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩
            · intro q₁ _ q₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
            · intro q hq
              have h := mem_filter.mp hq; have hg := mem_filter.mp h.1; have hM := mem_product.mp hg.1
              exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, hg.2.1.symm, hg.2.2.symm⟩, h.2⟩, rfl⟩
          have hGsplit : Good.card = G_lt.card + G_gt.card := by
            rw [← card_union_of_disjoint (by rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
            congr 1; ext q; simp only [G_lt, G_gt, Good, mem_union, mem_filter]
            exact ⟨fun h => by rcases lt_or_gt_of_ne h.2.1 with hlt | hgt; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩,
              fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
          have hGlt_eq : G_lt = C3 ∪ C4 := by
            ext q; simp only [G_lt, Good, C3, C4, mem_union, mem_filter]
            exact ⟨fun ⟨⟨hM, _, hne2⟩, hlt1⟩ => by
                rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
                · exact Or.inl ⟨hM, hlt1, hlt2⟩
                · exact Or.inr ⟨hM, hlt1, hgt2⟩,
              fun h => by rcases h with ⟨hM, h1, h2⟩ | ⟨hM, h1, h2⟩
                          · exact ⟨⟨hM, ne_of_lt h1, ne_of_lt h2⟩, h1⟩
                          · exact ⟨⟨hM, ne_of_lt h1, ne_of_gt h2⟩, h1⟩⟩
          have hdisj34 : Disjoint C3 C4 := by
            rw [disjoint_left]; intro q h1 h2; have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
          rw [hGsplit, hswap, hGlt_eq, card_union_of_disjoint hdisj34]; omega
        have hE1_le : 12 * E1.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₁.1) (M := B.card / 12) (fun u => by have := hf1 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E1.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hE2_le : 12 * E2.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₂.1) (M := B.card / 12) (fun u => by have := hf2 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E2.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hoff : B.card * (B.card - 1) ≤ E1.card + E2.card + Good.card := by
          have h1 := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          rw [offDiag_card] at h1
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          exact h1
        have hBsub : B.card * B.card ≤ B.card * (B.card - 1) + B.card := by
          have h1 : B.card = (B.card - 1) + 1 := by omega
          exact ((congrArg (B.card * ·) h1).trans (by ring)).le
        nlinarith
      · -- Both `α r ≠ 0` and `β r ≠ 0`: all three pairs `(p₁, p₂)`, `(p₁, r)`, `(p₂, r)` are injective!
        have hinj_1r : Set.InjOn (fun a => (a.factorization p₁.1, a.factorization r.1)) (B : Set ℕ) := by
          intro a ha b hb hab
          obtain ⟨h1, hr⟩ := Prod.mk.inj hab
          have hlinr := hdiff_lin r a ha b hb
          rw [h1, hr, sub_self, sub_self, mul_zero, zero_add] at hlinr
          have h2R : (b.factorization p₂.1 : ℝ) - (a.factorization p₂.1 : ℝ) = 0 :=
            (mul_eq_zero.mp hlinr.symm).resolve_left hβ0
          have h2 : a.factorization p₂.1 = b.factorization p₂.1 := by
            have : (a.factorization p₂.1 : ℝ) = (b.factorization p₂.1 : ℝ) := by linarith
            exact_mod_cast this
          exact hinj_12 ha hb (Prod.ext h1 h2)
        have hinj_2r : Set.InjOn (fun a => (a.factorization p₂.1, a.factorization r.1)) (B : Set ℕ) := by
          intro a ha b hb hab
          obtain ⟨h2, hr⟩ := Prod.mk.inj hab
          have hlinr := hdiff_lin r a ha b hb
          rw [h2, hr, sub_self, sub_self, mul_zero, add_zero] at hlinr
          have h1R : (b.factorization p₁.1 : ℝ) - (a.factorization p₁.1 : ℝ) = 0 :=
            (mul_eq_zero.mp hlinr.symm).resolve_left hα0
          have h1 : a.factorization p₁.1 = b.factorization p₁.1 := by
            have : (a.factorization p₁.1 : ℝ) = (b.factorization p₁.1 : ℝ) := by linarith
            exact_mod_cast this
          exact hinj_12 ha hb (Prod.ext h1 h2)
        by_cases hfr : ∃ u : ℕ, B.card ≤ 12 * (B.filter fun a => a.factorization r.1 = u).card
        · exact hfiber_win r p₁ (fun a ha b hb h => hinj_1r ha hb (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)) hfr
        push Not at hfr
        let E1 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₁.1 = q.2.factorization p₁.1
        let E2 := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization p₂.1 = q.2.factorization p₂.1
        let Er := (B ×ˢ B).filter fun q => q.1 ≠ q.2 ∧ q.1.factorization r.1 = q.2.factorization r.1
        let U12 := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 < q.2.factorization p₂.1
        let U1r := (B ×ˢ B).filter fun q => q.1.factorization p₁.1 < q.2.factorization p₁.1 ∧
            q.1.factorization r.1 < q.2.factorization r.1
        let U2r := (B ×ˢ B).filter fun q => q.1.factorization p₂.1 < q.2.factorization p₂.1 ∧
            q.1.factorization r.1 < q.2.factorization r.1
        let Good := (B ×ˢ B).filter fun q =>
            q.1.factorization p₁.1 ≠ q.2.factorization p₁.1 ∧
            q.1.factorization p₂.1 ≠ q.2.factorization p₂.1 ∧
            q.1.factorization r.1 ≠ q.2.factorization r.1
        have hcover : B.offDiag ⊆ E1 ∪ E2 ∪ Er ∪ Good := by
          intro ⟨a, b⟩ hab; have h := mem_offDiag.mp hab
          by_cases h1 : a.factorization p₁.1 = b.factorization p₁.1
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h1⟩)))
          · by_cases h2 : a.factorization p₂.1 = b.factorization p₂.1
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, h2⟩)))
            · by_cases hr : a.factorization r.1 = b.factorization r.1
              · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2, hr⟩))
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h1, h2, hr⟩)
        -- Every `(a, b) ∈ Good` has at least two of `{p₁, p₂, r}` agreeing in direction (`<` or `>`)!
        have hGood_sub : Good ⊆ U12 ∪ U1r ∪ U2r ∪ (U12.image Prod.swap) ∪ (U1r.image Prod.swap) ∪ (U2r.image Prod.swap) := by
          intro ⟨a, b⟩ hab
          have h := mem_filter.mp hab; have hM := mem_product.mp h.1
          rcases lt_or_gt_of_ne h.2.1 with h1 | h1 <;>
            rcases lt_or_gt_of_ne h.2.2.1 with h2 | h2 <;>
            rcases lt_or_gt_of_ne h.2.2.2 with hr | hr
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h.1, h1, h2⟩)))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h.1, h1, h2⟩)))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h.1, h1, hr⟩)))))
          · exact mem_union_right _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h2, hr⟩, rfl⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h.1, h2, hr⟩))))
          · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h1, hr⟩, rfl⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h1, h2⟩, rfl⟩)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hM.2, hM.1⟩, h1, h2⟩, rfl⟩)))
        have hGood_le : Good.card ≤ 6 * (B + B).card := by
          have h12 : U12.card ≤ (B + B).card := card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime p₂.1 p₂.2) hinj_12
          have h1r : U1r.card ≤ (B + B).card := card_increasing_pairs_le_sumset hpos (hP_prime p₁.1 p₁.2) (hP_prime r.1 r.2) hinj_1r
          have h2r : U2r.card ≤ (B + B).card := card_increasing_pairs_le_sumset hpos (hP_prime p₂.1 p₂.2) (hP_prime r.1 r.2) hinj_2r
          have hs12 : (U12.image Prod.swap).card = U12.card := card_image_of_injective _ Prod.swap_injective
          have hs1r : (U1r.image Prod.swap).card = U1r.card := card_image_of_injective _ Prod.swap_injective
          have hs2r : (U2r.image Prod.swap).card = U2r.card := card_image_of_injective _ Prod.swap_injective
          have hu := (card_le_card hGood_sub).trans (card_union_le _ _)
          have hu2 := card_union_le (U12 ∪ U1r ∪ U2r ∪ U12.image Prod.swap) (U1r.image Prod.swap)
          have hu3 := card_union_le (U12 ∪ U1r ∪ U2r) (U12.image Prod.swap)
          have hu4 := card_union_le (U12 ∪ U1r) U2r
          have hu5 := card_union_le U12 U1r
          omega
        have hE1_le : 12 * E1.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₁.1) (M := B.card / 12) (fun u => by have := hf1 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E1.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hE2_le : 12 * E2.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := p₂.1) (M := B.card / 12) (fun u => by have := hf2 u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * E2.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hEr_le : 12 * Er.card ≤ B.card * B.card := by
          have h := same_val_pairs_le (B := B) (p := r.1) (M := B.card / 12) (fun u => by have := hfr u; omega)
          have hdiv : 12 * (B.card / 12) ≤ B.card := Nat.mul_div_le B.card 12
          calc 12 * Er.card ≤ 12 * (B.card * (B.card / 12)) := Nat.mul_le_mul_left 12 h
            _ = B.card * (12 * (B.card / 12)) := by ring
            _ ≤ B.card * B.card := Nat.mul_le_mul_left B.card hdiv
        have hoff : B.card * (B.card - 1) ≤ E1.card + E2.card + Er.card + Good.card := by
          have h1 := (card_le_card hcover).trans (card_union_le _ _)
          have h2 := card_union_le (E1 ∪ E2) Er
          have h3 := card_union_le E1 E2
          rw [offDiag_card] at h1
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          omega
        have hBsub : B.card * B.card ≤ B.card * (B.card - 1) + B.card := by
          have h1 : B.card = (B.card - 1) + 1 := by omega
          exact ((congrArg (B.card * ·) h1).trans (by ring)).le
        nlinarith

/- ### Section 5: Main Theorem (`Erdos52.erdos_52.R3.H1.R1.H1.R1.H1`) -/

/-- Uniform quadratic sumset bound for positive integer sets with `|A * A| ≤ 4 * |A|`. -/
lemma chang_doubling_four {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hcard65 : 65 ≤ A.card) (hdoubl : (A * A).card ≤ 4 * A.card) :
    A.card ^ 2 ≤ (576 * 75 ^ 2) * (A + A).card := by
  by_cases hsmall : A.card < 300
  · obtain ⟨a₀, ha₀⟩ : A.Nonempty := card_pos.mp (by omega)
    have hle : A.card ≤ (A + A).card := by
      have hsub : A.image (a₀ + ·) ⊆ A + A := fun z hz => by
        rcases mem_image.mp hz with ⟨a, ha, rfl⟩
        exact mem_add.mpr ⟨a₀, ha₀, a, ha, rfl⟩
      rw [← card_image_of_injective A (add_right_injective a₀)]
      exact card_le_card hsub
    nlinarith
  have hA300 : 300 ≤ A.card := by omega
  let P : Finset ℕ := A.biUnion Nat.primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => by
    rcases mem_biUnion.mp hp with ⟨a, _, hap⟩
    exact Nat.prime_of_mem_primeFactors hap
  have hP_supp : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P := fun a ha p hp hpa =>
    mem_biUnion.mpr ⟨a, ha, Nat.mem_primeFactors.mpr ⟨hp, hpa, (hpos a ha).ne'⟩⟩
  let φ : ℕ → (P → ℝ) := fun a p => (a.factorization p.1 : ℝ)
  have hφ_inj : Set.InjOn φ (A : Set ℕ) := by
    intro a ha b hb hab
    apply Nat.eq_of_factorization_eq (hpos a ha).ne' (hpos b hb).ne'
    intro q
    by_cases hqP : q ∈ P
    · have := congrFun hab ⟨q, hqP⟩
      dsimp only [φ] at this
      exact_mod_cast this
    · have ha0 : a.factorization q = 0 := by
        by_contra hnz
        exact hqP (hP_supp a ha q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
          (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
      have hb0 : b.factorization q = 0 := by
        by_contra hnz
        exact hqP (hP_supp b hb q (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz))
          (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz)))
      rw [ha0, hb0]
  let X : Finset (P → ℝ) := A.image φ
  have hX_card : X.card = A.card := card_image_of_injOn hφ_inj
  have hX_add : (X + X).card ≤ (A * A).card := by
    have hsub : X + X ⊆ (A * A).image φ := by
      intro z hz
      rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
      rcases mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases mem_image.mp hv with ⟨b, hb, rfl⟩
      refine mem_image.mpr ⟨a * b, mem_mul.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
      ext p
      simp only [φ, Pi.add_apply, Nat.factorization_mul (hpos a ha).ne' (hpos b hb).ne',
        Finsupp.add_apply, Nat.cast_add]
    exact (card_le_card hsub).trans card_image_le
  -- Embed `X` into `Fin D → ℝ` where `D = affDim X`
  let D : ℕ := affDim X
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.mp (by omega)
  let e : diffSpan X ≃ₗ[ℝ] (Fin D → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; rfl)
  let ψ : (P → ℝ) → (Fin D → ℝ) := fun x =>
    if hx : x - x₀ ∈ diffSpan X then e ⟨x - x₀, hx⟩ else 0
  let Z : Finset (Fin D → ℝ) := X.image ψ
  have hψ_inj : Set.InjOn ψ (X : Set (P → ℝ)) := by
    intro a ha b hb hab
    have ha' := sub_mem_diffSpan ha hx₀
    have hb' := sub_mem_diffSpan hb hx₀
    simp only [ψ, ha', hb', ↓reduceDIte] at hab
    exact sub_left_inj.mp (congrArg Subtype.val (e.injective hab))
  have hZ_card : Z.card = A.card := by rw [card_image_of_injOn hψ_inj, hX_card]
  have hZ_add : (Z + Z).card ≤ 4 * Z.card := by
    have hsub : Z + Z ⊆ (X + X).image (fun z =>
        if hz : z - (x₀ + x₀) ∈ diffSpan X then e ⟨z - (x₀ + x₀), hz⟩ else 0) := by
      intro w hw
      rcases mem_add.mp hw with ⟨u, hu, u', hu', rfl⟩
      rcases mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases mem_image.mp hu' with ⟨b, hb, rfl⟩
      have ha' := sub_mem_diffSpan ha hx₀
      have hb' := sub_mem_diffSpan hb hx₀
      have hab' : (a + b) - (x₀ + x₀) ∈ diffSpan X := by
        have : (a + b) - (x₀ + x₀) = (a - x₀) + (b - x₀) := by abel
        rw [this]; exact Submodule.add_mem _ ha' hb'
      refine mem_image.mpr ⟨a + b, mem_add.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
      simp only [ψ, ha', hb', hab', ↓reduceDIte]
      rw [← map_add]; congr 1; ext; dsimp; abel
    have h1 := (card_le_card hsub).trans card_image_le
    rw [hZ_card]
    exact (h1.trans hX_add).trans hdoubl
  have hZ_dim : affDim Z = D := by
    have htop : diffSpan Z = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨v', hv'⟩, rfl⟩ := e.surjective y
      rw [diffSpan_eq_span_sub hx₀] at hv'
      induction hv' using Submodule.span_induction with
      | mem u hu =>
        rw [mem_coe, mem_image] at hu; rcases hu with ⟨a, ha, rfl⟩
        have ha' := sub_mem_diffSpan ha hx₀
        have hx0' : x₀ - x₀ ∈ diffSpan X := by simp
        have hdiff : ψ a - ψ x₀ = e ⟨a - x₀, ha'⟩ := by
          simp only [ψ, ha', hx0', ↓reduceDIte]
          have : (⟨x₀ - x₀, hx0'⟩ : diffSpan X) = 0 := by ext; simp
          rw [this, map_zero, sub_zero]
        rw [← hdiff]
        exact sub_mem_diffSpan (mem_image_of_mem ψ ha) (mem_image_of_mem ψ hx₀)
      | zero =>
        have h0 : (⟨0, Submodule.zero_mem _⟩ : diffSpan X) = 0 := rfl
        rw [h0, map_zero]; exact Submodule.zero_mem _
      | add a b ha_m hb_m ha_ih hb_ih =>
        rw [← diffSpan_eq_span_sub hx₀] at ha_m hb_m
        have : (⟨a + b, Submodule.add_mem _ ha_m hb_m⟩ : diffSpan X) = ⟨a, ha_m⟩ + ⟨b, hb_m⟩ := rfl
        rw [this, map_add]; exact Submodule.add_mem _ (ha_ih ha_m trivial) (hb_ih hb_m trivial)
      | smul t a ha_m ha_ih =>
        rw [← diffSpan_eq_span_sub hx₀] at ha_m
        have : (⟨t • a, Submodule.smul_mem _ t ha_m⟩ : diffSpan X) = t • ⟨a, ha_m⟩ := rfl
        rw [this, map_smul]; exact Submodule.smul_mem _ t (ha_ih ha_m trivial)
    rw [affDim, htop, finrank_top, Module.finrank_fin_fun]
  -- By Freiman's Lemma, `D ≤ 3`!
  have hD_le3 : D ≤ 3 := by
    have hf := freiman_lemma D Z hZ_dim
    have hD_lt : D ≤ Z.card - 1 := by
      have := affDim_le_card_sub_one (card_pos.mp (by omega : 0 < Z.card))
      omega
    by_contra hgt
    have hD4 : 4 ≤ D := by omega
    have h1 : 2 * (D + 1) * Z.card ≤ 8 * Z.card + D * (D + 1) := by omega
    have h2 : 2 * (D - 3) * Z.card ≤ D * (D + 1) := by
      have : 2 * (D + 1) * Z.card = 8 * Z.card + 2 * (D - 3) * Z.card := by
        have : D + 1 = 4 + (D - 3) := by omega
        rw [this]; ring
      omega
    rw [hZ_card] at h2 hD_lt
    rcases (by omega : D = 4 ∨ D = 5 ∨ D = 6 ∨ 7 ≤ D) with hD4' | hD5' | hD6' | hD7
    · rw [hD4'] at h2; omega
    · rw [hD5'] at h2; omega
    · rw [hD6'] at h2; omega
    · have h3 : 2 * (D - 3) * (D + 1) ≤ 2 * (D - 3) * A.card := Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 * (D - 3) * (D + 1) ≤ D * (D + 1) := h3.trans h2
      have h5 : 2 * (D - 3) ≤ D := Nat.le_of_mul_le_mul_right h4 (by omega)
      omega
  by_cases hD2 : D ≤ 2
  · have hquad := sumset_quadratic_of_dim_le_two hpos hP_prime hP_supp hD2
    nlinarith
  · -- `D = 3`: apply `hyperplane_of_doubling_four` to get `B ⊆ A` with `75 * |B| ≥ |A|` and `affDim(B.image φ) ≤ 2`!
    have hD3 : D = 3 := by omega
    let e3 : (Fin D → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [hD3])
    let Z3 : Finset (Fin 3 → ℝ) := Z.image e3
    have hZ3_card : Z3.card = A.card := by rw [card_image_of_injective _ e3.injective, hZ_card]
    have hZ3_add : (Z3 + Z3).card ≤ 4 * Z3.card := by
      have hsub : Z3 + Z3 ⊆ (Z + Z).image e3 := fun z hz => by
        rcases mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases mem_image.mp hv with ⟨b, hb, rfl⟩
        exact mem_image.mpr ⟨a + b, mem_add.mpr ⟨a, ha, b, hb, rfl⟩, map_add e3 a b⟩
      rw [hZ3_card]
      exact ((card_le_card hsub).trans card_image_le).trans (by rw [← hZ_card]; exact hZ_add)
    obtain ⟨Y3, hY3Z3, hY3_dim, hY3_card⟩ := hyperplane_of_doubling_four (by omega) hZ3_add
    let B : Finset ℕ := A.filter fun a => e3 (ψ (φ a)) ∈ Y3
    have hB_sub : B ⊆ A := filter_subset _ A
    have hB_card : B.card = Y3.card := by
      apply Finset.card_bij (fun a _ => e3 (ψ (φ a)))
      · intro a ha; exact (mem_filter.mp ha).2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (mem_filter.mp ha₁).1; have h2 := (mem_filter.mp ha₂).1
        exact hφ_inj h1 h2 (hψ_inj (mem_image_of_mem φ h1) (mem_image_of_mem φ h2) (e3.injective heq))
      · intro y hy
        rcases mem_image.mp (hY3Z3 hy) with ⟨z, hzZ, rfl⟩
        rcases mem_image.mp hzZ with ⟨x, hxX, rfl⟩
        rcases mem_image.mp hxX with ⟨a, haA, rfl⟩
        exact ⟨a, mem_filter.mpr ⟨haA, hy⟩, rfl⟩
    have hB_dim : affDim (B.image φ) ≤ 2 := by
      -- Map `diffSpan (B.image φ)` injectively into `diffSpan Y3` via `e3 ∘ e`!
      have hmem_L : ∀ u (hu : u ∈ diffSpan (B.image φ)),
          e3 (e ⟨u, diffSpan_mono (image_subset_image hB_sub) hu⟩) ∈ diffSpan Y3 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem v hv =>
          rw [mem_coe, mem_image] at hv; rcases hv with ⟨⟨x, y⟩, hxy, rfl⟩
          rw [mem_product] at hxy
          rcases mem_image.mp hxy.1 with ⟨a, ha, rfl⟩
          rcases mem_image.mp hxy.2 with ⟨b, hb, rfl⟩
          have haA := (mem_filter.mp ha).1; have hbA := (mem_filter.mp hb).1
          have ha' : φ a - x₀ ∈ diffSpan X := sub_mem_diffSpan (mem_image_of_mem φ haA) hx₀
          have hb' : φ b - x₀ ∈ diffSpan X := sub_mem_diffSpan (mem_image_of_mem φ hbA) hx₀
          have hab_eq : (⟨φ a - φ b, diffSpan_mono (image_subset_image hB_sub)
              (sub_mem_diffSpan (mem_image_of_mem φ ha) (mem_image_of_mem φ hb))⟩ : diffSpan X) =
              ⟨φ a - x₀, ha'⟩ - ⟨φ b - x₀, hb'⟩ := by ext; dsimp; abel
          rw [hab_eq, map_sub, map_sub]
          have h1 : e3 (e ⟨φ a - x₀, ha'⟩) = e3 (ψ (φ a)) := by simp [ψ, ha']
          have h2 : e3 (e ⟨φ b - x₀, hb'⟩) = e3 (ψ (φ b)) := by simp [ψ, hb']
          rw [h1, h2]
          exact sub_mem_diffSpan (mem_filter.mp ha).2 (mem_filter.mp hb).2
        | zero =>
          have h0 : (⟨0, diffSpan_mono (image_subset_image hB_sub) (Submodule.zero_mem _)⟩ : diffSpan X) = 0 := rfl
          rw [h0, map_zero, map_zero]; exact Submodule.zero_mem _
        | add x y hx hy hx_ih hy_ih =>
          have : (⟨x + y, diffSpan_mono (image_subset_image hB_sub) (Submodule.add_mem _ hx hy)⟩ : diffSpan X) =
              ⟨x, diffSpan_mono (image_subset_image hB_sub) hx⟩ + ⟨y, diffSpan_mono (image_subset_image hB_sub) hy⟩ := rfl
          rw [this, map_add, map_add]; exact Submodule.add_mem _ hx_ih hy_ih
        | smul t x hx hx_ih =>
          have : (⟨t • x, diffSpan_mono (image_subset_image hB_sub) (Submodule.smul_mem _ t hx)⟩ : diffSpan X) =
              t • ⟨x, diffSpan_mono (image_subset_image hB_sub) hx⟩ := rfl
          rw [this, map_smul, map_smul]; exact Submodule.smul_mem _ t hx_ih
      let L : diffSpan (B.image φ) →ₗ[ℝ] diffSpan Y3 := {
        toFun := fun w => ⟨e3 (e ⟨w.1, diffSpan_mono (image_subset_image hB_sub) w.2⟩), hmem_L w.1 w.2⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change e3 (e (⟨x.1, diffSpan_mono (image_subset_image hB_sub) x.2⟩ +
            ⟨y.1, diffSpan_mono (image_subset_image hB_sub) y.2⟩)) = _
          rw [map_add, map_add]; rfl
        map_smul' := fun t x => by
          apply Subtype.ext
          change e3 (e (t • ⟨x.1, diffSpan_mono (image_subset_image hB_sub) x.2⟩)) = _
          rw [map_smul, map_smul]; rfl
      }
      have hL_inj : Function.Injective L := by
        intro x y hxy
        have h1 : e3 (e ⟨x.1, diffSpan_mono (image_subset_image hB_sub) x.2⟩) =
            e3 (e ⟨y.1, diffSpan_mono (image_subset_image hB_sub) y.2⟩) := congrArg Subtype.val hxy
        have h2 := e.injective (e3.injective h1)
        exact Subtype.ext (congrArg (Subtype.val : diffSpan X → P → ℝ) h2)
      exact (LinearMap.finrank_le_finrank_of_injective hL_inj).trans hY3_dim
    have hB_quad := sumset_quadratic_of_dim_le_two
      (fun a ha => hpos a (hB_sub ha)) hP_prime (fun a ha => hP_supp a (hB_sub ha)) hB_dim
    have hBB_le : (B + B).card ≤ (A + A).card := card_le_card (add_subset_add hB_sub hB_sub)
    rw [hZ3_card, ← hB_card] at hY3_card
    have hsq1 : A.card ^ 2 ≤ (75 * B.card) ^ 2 := Nat.pow_le_pow_left hY3_card 2
    nlinarith

end OMA.Proof_Erdos52_erdos_52_R3_H1_R1_H1_R1_H1

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R3_H1_R1_H1_R1.H1 := by
  intro ε hε0 hε1
  refine ⟨1 / (576 * 75 ^ 2 : ℝ), by positivity, ?_⟩
  intro A h65 _ hpos _ hdoubl _ _
  have hquad := OMA.Proof_Erdos52_erdos_52_R3_H1_R1_H1_R1_H1.chang_doubling_four hpos h65 hdoubl
  have hc1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
  have hrpow2 : (A.card : ℝ) ^ (2 : ℝ) = (A.card : ℝ) ^ (2 : ℕ) := by norm_cast
  rw [hrpow2] at hexp
  have hquadR : (A.card : ℝ) ^ (2 : ℕ) ≤ (576 * 75 ^ 2 : ℝ) * ((A + A).card : ℝ) := by
    exact_mod_cast hquad
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith
