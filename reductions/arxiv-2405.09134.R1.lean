import OMAStatements.S_arxiv_2405_09134
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-2405.09134`

We develop reusable weak-topology and simplicial-homotopy infrastructure for the closed
Vietoris-Rips realization `(Realization n r, weakTopology n r)` of the Manhattan integer
lattice `ℤⁿ`:
- a continuity criterion for homotopies `unitInterval × Realization n r → Y` via
  compact-open currying and local compactness of `unitInterval`;
- reverse-time telescoping simplicial contractions from contiguous exhaustions,
  single-vertex dismantling sequences, and block dismantling sequences;
- a complete proof of the one-dimensional case `n = 1` (`1 ≤ r`).

This reduces the theorem to two non-vacuous hypotheses:
- `H1`: the two-dimensional theorem (`n = 2`, `2 ≤ r`);
- `H2`: the higher-dimensional conjecture (`n ≥ 3`, `n ≤ r`).
-/

namespace OMA.R_arxiv_2405_09134_R1

open scoped BigOperators
open OMA.S_arxiv_2405_09134

/-- Two-dimensional case: the closed Rips complex of `ℤ²` is contractible at scale `r ≥ 2`. -/
def H1 : Prop :=
  ∀ r : ℝ, (2 : ℝ) ≤ r → @ContractibleSpace (Realization 2 r) (weakTopology 2 r)

/-- Higher-dimensional conjecture: for `n ≥ 3` and `r ≥ n`, the closed Rips complex of `ℤⁿ`
is contractible. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 3 ≤ n → (n : ℝ) ≤ r →
    @ContractibleSpace (Realization n r) (weakTopology n r)

lemma l1Distance_self {n : ℕ} (x : Lattice n) : l1Distance x x = 0 := by
  simp [l1Distance]

lemma l1Distance_comm {n : ℕ} (x y : Lattice n) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Int.natAbs_neg, neg_sub]

lemma small_singleton {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Lattice n) : Small r ({x} : Finset (Lattice n)) := by
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  subst ha
  subst hb
  simp [l1Distance_self, hr]

lemma small_mono {n : ℕ} {r : ℝ} {s t : Finset (Lattice n)} (hst : s ⊆ t) (ht : Small r t) :
    Small r s :=
  fun x hx y hy => ht x (hst hx) y (hst hy)

lemma continuous_faceRealization_val {n : ℕ} {r : ℝ} {s : Finset (Lattice n)} (hs : Small r s) :
    @Continuous (FaceRealization (r := r) s) (Realization n r)
      inferInstance (weakTopology n r) Subtype.val := by
  refine @continuous_iSup_rng (FaceRealization (r := r) s) (Realization n r) Subtype.val
    {t : Finset (Lattice n) // Small r t}
    inferInstance
    (fun t : {t : Finset (Lattice n) // Small r t} => TopologicalSpace.coinduced
      (Subtype.val : FaceRealization (r := r) t.val → Realization n r) inferInstance)
    ⟨s, hs⟩ ?_
  exact continuous_coinduced_rng

lemma continuous_prod_unitInterval_weakTopology {n : ℕ} {r : ℝ} {Y : Type*} [TopologicalSpace Y]
    {H : unitInterval × Realization n r → Y}
    (hH : ∀ s : {s : Finset (Lattice n) // Small r s},
      Continuous fun q : FaceRealization (r := r) s.val × unitInterval => H (q.2, q.1.val)) :
    @Continuous (unitInterval × Realization n r) Y
      (@instTopologicalSpaceProd unitInterval (Realization n r) inferInstance (weakTopology n r))
      inferInstance H := by
  have hslice : ∀ p : Realization n r, Continuous fun t : unitInterval => H (t, p) := by
    intro p
    rcases p.property with ⟨s, hs, hsupp, _, _⟩
    have hcomp := (hH ⟨s, hs⟩).comp
      (Continuous.prodMk (continuous_const (y := (⟨p, hsupp⟩ : FaceRealization (r := r) s)))
        continuous_id)
    exact hcomp
  let g : Realization n r → C(unitInterval, Y) := fun p => ⟨fun t => H (t, p), hslice p⟩
  have hg : @Continuous (Realization n r) C(unitInterval, Y)
      (weakTopology n r) inferInstance g := by
    rw [weakTopology, continuous_iSup_dom]
    intro s
    rw [continuous_coinduced_dom]
    exact ContinuousMap.continuous_of_continuous_uncurry (g ∘ Subtype.val) (hH s)
  have heval : @Continuous (unitInterval × Realization n r) (C(unitInterval, Y) × unitInterval)
      (@instTopologicalSpaceProd unitInterval (Realization n r) inferInstance (weakTopology n r))
      inferInstance (fun q => (g q.2, q.1)) := by
    let : TopologicalSpace (Realization n r) := weakTopology n r
    exact (hg.comp continuous_snd).prodMk continuous_fst
  have hcomp : @Continuous (unitInterval × Realization n r) Y
      (@instTopologicalSpaceProd unitInterval (Realization n r) inferInstance (weakTopology n r))
      inferInstance (fun q => (g q.2) q.1) := by
    let : TopologicalSpace (Realization n r) := weakTopology n r
    exact continuous_eval.comp heval
  exact hcomp

lemma finsum_push_eq_sum {n : ℕ} (φ : Lattice n → Lattice n) (p : Lattice n → ℝ)
    (s : Finset (Lattice n)) (hs : ∀ x ∉ s, p x = 0) (y : Lattice n) :
    (∑ᶠ x : Lattice n, if φ x = y then p x else 0) =
      ∑ x ∈ s, if φ x = y then p x else 0 := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hxs
  exact hx (by simp [hs x hxs])

lemma finsum_push_eq_zero_of_not_mem_image {n : ℕ}
    (φ : Lattice n → Lattice n) (p : Lattice n → ℝ) (s : Finset (Lattice n))
    (hs : ∀ x ∉ s, p x = 0) {y : Lattice n} (hy : y ∉ s.image φ) :
    (∑ᶠ x : Lattice n, if φ x = y then p x else 0) = 0 := by
  rw [finsum_push_eq_sum φ p s hs y]
  refine Finset.sum_eq_zero ?_
  intro x hx
  have hne : φ x ≠ y := fun h => hy (Finset.mem_image.mpr ⟨x, hx, h⟩)
  simp [hne]

lemma finsum_push_nonneg {n : ℕ} (φ : Lattice n → Lattice n) (p : Lattice n → ℝ)
    (s : Finset (Lattice n)) (hs : ∀ x ∉ s, p x = 0) (hnn : ∀ x ∈ s, 0 ≤ p x) (y : Lattice n) :
    0 ≤ ∑ᶠ x : Lattice n, if φ x = y then p x else 0 := by
  rw [finsum_push_eq_sum φ p s hs y]
  refine Finset.sum_nonneg ?_
  intro x hx
  split_ifs
  · exact hnn x hx
  · exact le_rfl

lemma sum_finsum_push {n : ℕ} (φ : Lattice n → Lattice n)
    (p : Lattice n → ℝ) (s : Finset (Lattice n)) (hs : ∀ x ∉ s, p x = 0) :
    (∑ y ∈ s.image φ, ∑ᶠ x : Lattice n, if φ x = y then p x else 0) = ∑ x ∈ s, p x := by
  calc
    (∑ y ∈ s.image φ, ∑ᶠ x : Lattice n, if φ x = y then p x else 0)
        = ∑ y ∈ s.image φ, ∑ x ∈ s, if φ x = y then p x else 0 := by
          refine Finset.sum_congr rfl ?_
          intro y _
          exact finsum_push_eq_sum φ p s hs y
    _ = ∑ x ∈ s, ∑ y ∈ s.image φ, if φ x = y then p x else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, p x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hmem : φ x ∈ s.image φ := Finset.mem_image_of_mem φ hx
          simp [hmem]

lemma finsum_push_id_of_eq {n : ℕ} (φ : Lattice n → Lattice n) (p : Lattice n → ℝ)
    (s : Finset (Lattice n)) (hs : ∀ x ∉ s, p x = 0) (hid : ∀ x ∈ s, φ x = x) (y : Lattice n) :
    (∑ᶠ x : Lattice n, if φ x = y then p x else 0) = p y := by
  rw [finsum_push_eq_sum φ p s hs y]
  have hcongr :
      (∑ x ∈ s, if φ x = y then p x else 0) = ∑ x ∈ s, if x = y then p x else 0 := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [hid x hx]
  rw [hcongr]
  by_cases hy : y ∈ s
  · simp [hy]
  · simp [hy, hs y hy]

lemma finsum_push_const {n : ℕ} (φ : Lattice n → Lattice n) (p : Lattice n → ℝ)
    (s : Finset (Lattice n)) (hs : ∀ x ∉ s, p x = 0) (hsum : ∑ x ∈ s, p x = 1)
    (v₀ : Lattice n) (hconst : ∀ x ∈ s, φ x = v₀) (y : Lattice n) :
    (∑ᶠ x : Lattice n, if φ x = y then p x else 0) = if y = v₀ then 1 else 0 := by
  rw [finsum_push_eq_sum φ p s hs y]
  have hcongr :
      (∑ x ∈ s, if φ x = y then p x else 0) = ∑ x ∈ s, if v₀ = y then p x else 0 := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [hconst x hx]
  rw [hcongr]
  by_cases hy : y = v₀
  · subst hy
    simp [hsum]
  · have hne : v₀ ≠ y := Ne.symm hy
    simp [hy, hne]

lemma convex_combo_valid {n : ℕ} (p q : Lattice n → ℝ)
    (t₁ t₂ : Finset (Lattice n))
    (hp0 : ∀ x ∉ t₁, p x = 0) (hpnn : ∀ x ∈ t₁, 0 ≤ p x) (hpsum : ∑ x ∈ t₁, p x = 1)
    (hq0 : ∀ x ∉ t₂, q x = 0) (hqnn : ∀ x ∈ t₂, 0 ≤ q x) (hqsum : ∑ x ∈ t₂, q x = 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ x ∉ t₁ ∪ t₂, (1 - u) * p x + u * q x = 0) ∧
    (∀ x ∈ t₁ ∪ t₂, 0 ≤ (1 - u) * p x + u * q x) ∧
    (∑ x ∈ t₁ ∪ t₂, ((1 - u) * p x + u * q x)) = 1 := by
  have hp_all : ∀ x, 0 ≤ p x := by
    intro x
    by_cases hx : x ∈ t₁
    · exact hpnn x hx
    · rw [hp0 x hx]
  have hq_all : ∀ x, 0 ≤ q x := by
    intro x
    by_cases hx : x ∈ t₂
    · exact hqnn x hx
    · rw [hq0 x hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_union, not_or] at hx
    rw [hp0 x hx.1, hq0 x hx.2]
    ring
  · intro x _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (hp_all x)) (mul_nonneg hu0 (hq_all x))
  · have hsum_p : ∑ x ∈ t₁ ∪ t₂, p x = 1 := by
      rw [← hpsum]
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro x _ hx
      exact hp0 x hx
    have hsum_q : ∑ x ∈ t₁ ∪ t₂, q x = 1 := by
      rw [← hqsum]
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro x _ hx
      exact hq0 x hx
    calc
      (∑ x ∈ t₁ ∪ t₂, ((1 - u) * p x + u * q x))
          = (∑ x ∈ t₁ ∪ t₂, (1 - u) * p x) + ∑ x ∈ t₁ ∪ t₂, u * q x := Finset.sum_add_distrib
      _ = (1 - u) * (∑ x ∈ t₁ ∪ t₂, p x) + u * (∑ x ∈ t₁ ∪ t₂, q x) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hsum_p, hsum_q]; ring

lemma continuous_convex_push_to_face {n : ℕ} {r : ℝ} (s : Finset (Lattice n))
    (φ₁ φ₂ : Lattice n → Lattice n) (hT : Small r (s.image φ₁ ∪ s.image φ₂))
    (u : unitInterval → ℝ) (hu_cont : Continuous u) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) :
    @Continuous (FaceRealization (r := r) s × unitInterval) (Realization n r)
      inferInstance (weakTopology n r)
      (fun q =>
        ⟨fun y =>
            (1 - u q.2) * (∑ᶠ x : Lattice n, if φ₁ x = y then q.1.val.val x else 0) +
            u q.2 * (∑ᶠ x : Lattice n, if φ₂ x = y then q.1.val.val x else 0), by
          rcases q.1.val.property with ⟨s₀, _, hs₀0, hs₀nn, hs₀sum⟩
          have hnn_s : ∀ x ∈ s, 0 ≤ q.1.val.val x := by
            intro x _
            by_cases hx : x ∈ s₀
            · exact hs₀nn x hx
            · rw [hs₀0 x hx]
          have hsum_s : ∑ x ∈ s, q.1.val.val x = 1 := by
            have h1 : ∑ x ∈ s, q.1.val.val x = ∑ x ∈ s ∩ s₀, q.1.val.val x := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left ?_
              intro x hx hx'
              have hnot : x ∉ s₀ := fun h => hx' (Finset.mem_inter.mpr ⟨hx, h⟩)
              exact hs₀0 x hnot
            have h2 : ∑ x ∈ s₀, q.1.val.val x = ∑ x ∈ s ∩ s₀, q.1.val.val x := by
              symm
              refine Finset.sum_subset Finset.inter_subset_right ?_
              intro x hx hx'
              have hnot : x ∉ s := fun h => hx' (Finset.mem_inter.mpr ⟨h, hx⟩)
              exact q.1.property x hnot
            rw [h1, ← h2, hs₀sum]
          refine ⟨s.image φ₁ ∪ s.image φ₂, hT, ?_⟩
          exact convex_combo_valid _ _ (s.image φ₁) (s.image φ₂)
            (fun y hy => finsum_push_eq_zero_of_not_mem_image φ₁ _ s q.1.property hy)
            (fun y _ => finsum_push_nonneg φ₁ _ s q.1.property hnn_s y)
            (by rw [sum_finsum_push φ₁ _ s q.1.property, hsum_s])
            (fun y hy => finsum_push_eq_zero_of_not_mem_image φ₂ _ s q.1.property hy)
            (fun y _ => finsum_push_nonneg φ₂ _ s q.1.property hnn_s y)
            (by rw [sum_finsum_push φ₂ _ s q.1.property, hsum_s])
            (hu0 q.2) (hu1 q.2)⟩) := by
  let T : Finset (Lattice n) := s.image φ₁ ∪ s.image φ₂
  let F : FaceRealization (r := r) s × unitInterval → FaceRealization (r := r) T := fun q =>
    ⟨⟨fun y =>
        (1 - u q.2) * (∑ᶠ x : Lattice n, if φ₁ x = y then q.1.val.val x else 0) +
        u q.2 * (∑ᶠ x : Lattice n, if φ₂ x = y then q.1.val.val x else 0), by
      rcases q.1.val.property with ⟨s₀, _, hs₀0, hs₀nn, hs₀sum⟩
      have hnn_s : ∀ x ∈ s, 0 ≤ q.1.val.val x := by
        intro x _
        by_cases hx : x ∈ s₀
        · exact hs₀nn x hx
        · rw [hs₀0 x hx]
      have hsum_s : ∑ x ∈ s, q.1.val.val x = 1 := by
        have h1 : ∑ x ∈ s, q.1.val.val x = ∑ x ∈ s ∩ s₀, q.1.val.val x := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left ?_
          intro x hx hx'
          exact hs₀0 x (fun h => hx' (Finset.mem_inter.mpr ⟨hx, h⟩))
        have h2 : ∑ x ∈ s₀, q.1.val.val x = ∑ x ∈ s ∩ s₀, q.1.val.val x := by
          symm
          refine Finset.sum_subset Finset.inter_subset_right ?_
          intro x hx hx'
          exact q.1.property x (fun h => hx' (Finset.mem_inter.mpr ⟨h, hx⟩))
        rw [h1, ← h2, hs₀sum]
      refine ⟨T, hT, ?_⟩
      exact convex_combo_valid _ _ (s.image φ₁) (s.image φ₂)
        (fun y hy => finsum_push_eq_zero_of_not_mem_image φ₁ _ s q.1.property hy)
        (fun y _ => finsum_push_nonneg φ₁ _ s q.1.property hnn_s y)
        (by rw [sum_finsum_push φ₁ _ s q.1.property, hsum_s])
        (fun y hy => finsum_push_eq_zero_of_not_mem_image φ₂ _ s q.1.property hy)
        (fun y _ => finsum_push_nonneg φ₂ _ s q.1.property hnn_s y)
        (by rw [sum_finsum_push φ₂ _ s q.1.property, hsum_s])
        (hu0 q.2) (hu1 q.2)⟩, by
      intro y hy
      rw [Finset.mem_union, not_or] at hy
      dsimp only
      rw [finsum_push_eq_zero_of_not_mem_image φ₁ _ s q.1.property hy.1,
          finsum_push_eq_zero_of_not_mem_image φ₂ _ s q.1.property hy.2]
      ring⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    rw [continuous_pi_iff]
    intro y
    have hcoord : ∀ x : Lattice n,
        Continuous fun q : FaceRealization (r := r) s × unitInterval => q.1.val.val x := fun x =>
      (continuous_apply x).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
    have hpush : ∀ φ : Lattice n → Lattice n,
        Continuous fun q : FaceRealization (r := r) s × unitInterval =>
          ∑ᶠ x : Lattice n, if φ x = y then q.1.val.val x else 0 := by
      intro φ
      have heq :
          (fun q : FaceRealization (r := r) s × unitInterval =>
            ∑ᶠ x : Lattice n, if φ x = y then q.1.val.val x else 0) =
          (fun q : FaceRealization (r := r) s × unitInterval =>
            ∑ x ∈ s, if φ x = y then q.1.val.val x else 0) := by
        funext q
        exact finsum_push_eq_sum φ q.1.val.val s q.1.property y
      rw [heq]
      refine continuous_finsetSum s ?_
      intro x _
      by_cases hxy : φ x = y
      · simp only [hxy, ↓reduceIte]
        exact hcoord x
      · simp only [hxy, ↓reduceIte]
        exact continuous_const
    exact ((continuous_const.sub (hu_cont.comp continuous_snd)).mul (hpush φ₁)).add
      ((hu_cont.comp continuous_snd).mul (hpush φ₂))
  exact @Continuous.comp _ _ _ inferInstance inferInstance (weakTopology n r) _ _
    (continuous_faceRealization_val hT) hF

lemma nat_floor_inv_sub_one_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 / (((⌊1 / t⌋₊ - 1 : ℕ) : ℝ) + 2) < t ∧
    t ≤ 1 / (((⌊1 / t⌋₊ - 1 : ℕ) : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ 1 / t := (one_le_div ht0).mpr ht1
  have hfl : 1 ≤ ⌊1 / t⌋₊ := (Nat.one_le_floor_iff (1 / t)).mpr h1
  have hcast1 : (((⌊1 / t⌋₊ - 1 : ℕ) : ℝ) + 1) = (⌊1 / t⌋₊ : ℝ) := by
    have : (⌊1 / t⌋₊ - 1) + 1 = ⌊1 / t⌋₊ := Nat.sub_add_cancel hfl
    exact_mod_cast this
  have hcast2 : (((⌊1 / t⌋₊ - 1 : ℕ) : ℝ) + 2) = (⌊1 / t⌋₊ : ℝ) + 1 := by
    linarith
  rw [hcast1, hcast2]
  have hpos1 : (0 : ℝ) < (⌊1 / t⌋₊ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfl)
  have hpos2 : (0 : ℝ) < (⌊1 / t⌋₊ : ℝ) + 1 := by linarith
  have hle : (⌊1 / t⌋₊ : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hlt : 1 / t < (⌊1 / t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
  constructor
  · rw [div_lt_iff₀ hpos2]
    have hmul : 1 < ((⌊1 / t⌋₊ : ℝ) + 1) * t := (div_lt_iff₀ ht0).mp hlt
    linarith
  · rw [le_div_iff₀ hpos1]
    have hmul : (⌊1 / t⌋₊ : ℝ) * t ≤ 1 := (le_div_iff₀ ht0).mp hle
    linarith

lemma nat_floor_inv_sub_one_eq {k : ℕ} {t : ℝ}
    (hlt : 1 / ((k : ℝ) + 2) < t) (hle : t ≤ 1 / ((k : ℝ) + 1)) :
    ⌊1 / t⌋₊ - 1 = k := by
  have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (div_pos one_pos hpos2) hlt
  have hge : ((k + 1 : ℕ) : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    have : t * ((k : ℝ) + 1) ≤ 1 := (le_div_iff₀ hpos1).mp hle
    push_cast
    linarith
  have hlt' : 1 / t < ((k + 1 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ ht0]
    have : 1 < t * ((k : ℝ) + 2) := (div_lt_iff₀ hpos2).mp hlt
    push_cast
    linarith
  have hfloor : ⌊1 / t⌋₊ = k + 1 := (Nat.floor_eq_iff (by positivity)).mpr ⟨hge, hlt'⟩
  omega

/-- Reverse-time telescoping simplicial contraction: if `Lattice n` admits an increasing
exhaustion `A 0 ⊆ A 1 ⊆ ...` starting at `{v₀}` with simplicial retractions `f k` fixing
`A k`, mapping `A (k + 1)` into `A k`, and contiguous to the identity on every small simplex
contained in `A (k + 1)`, then `(Realization n r, weakTopology n r)` is contractible. -/
theorem contractibleSpace_of_contiguous_exhaustion {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (v₀ : Lattice n) (A : ℕ → Set (Lattice n)) (f : ℕ → Lattice n → Lattice n)
    (hA0 : A 0 = {v₀})
    (hMono : ∀ k, A k ⊆ A (k + 1))
    (hExhaust : ∀ x, ∃ k, x ∈ A k)
    (hFix : ∀ k, ∀ x ∈ A k, f k x = x)
    (hInto : ∀ k, ∀ x ∈ A (k + 1), f k x ∈ A k)
    (hContig : ∀ k (s : Finset (Lattice n)), Small r s →
      (↑s : Set (Lattice n)) ⊆ A (k + 1) → Small r (s ∪ s.image (f k))) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  have hMono_le : ∀ {a b}, a ≤ b → A a ⊆ A b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hMono _)
  let comp : ℕ → ℕ → Lattice n → Lattice n := fun k M =>
    Nat.rec (motive := fun _ => Lattice n → Lattice n)
      id
      (fun m ih x => if k ≤ m then ih (f m x) else x)
      M
  have hcomp_le : ∀ k M x, M ≤ k → comp k M x = x := by
    intro k M x hMk
    cases M with
    | zero => rfl
    | succ m =>
      have hnot : ¬ k ≤ m := by omega
      change (if k ≤ m then comp k m (f m x) else x) = x
      rw [if_neg hnot]
  have hcomp_step_mem : ∀ k M x, x ∈ A M → comp k (M + 1) x = comp k M x := by
    intro k M x hx
    change (if k ≤ M then comp k M (f M x) else x) = comp k M x
    by_cases h : k ≤ M
    · rw [if_pos h, hFix M x hx]
    · rw [if_neg h, hcomp_le k M x (by omega)]
  have hcomp_eq_of_le : ∀ k M M' x, x ∈ A M → M ≤ M' → comp k M' x = comp k M x := by
    intro k M M' x hx hMM'
    induction hMM' with
    | refl => rfl
    | @step m hMm ih =>
      rw [hcomp_step_mem k m x (hMono_le hMm hx), ih]
  have hcomp_succ : ∀ k M x, x ∈ A M → comp k M x = f k (comp (k + 1) M x) := by
    intro k M
    induction M with
    | zero =>
      intro x hx
      have hxk : x ∈ A k := hMono_le (Nat.zero_le k) hx
      change x = f k x
      exact (hFix k x hxk).symm
    | succ m ih =>
      intro x hx
      change (if k ≤ m then comp k m (f m x) else x) =
        f k (if k + 1 ≤ m then comp (k + 1) m (f m x) else x)
      by_cases h1 : k + 1 ≤ m
      · have h0 : k ≤ m := by omega
        rw [if_pos h0, if_pos h1]
        exact ih (f m x) (hInto m x hx)
      · by_cases h0 : k ≤ m
        · have hkm : m = k := by omega
          subst hkm
          rw [if_pos le_rfl, if_neg h1, hcomp_le m m (f m x) le_rfl]
        · rw [if_neg h0, if_neg h1]
          have hxk : x ∈ A k := hMono_le (by omega) hx
          exact (hFix k x hxk).symm
  have hcomp_mem : ∀ k M x, x ∈ A M → comp k M x ∈ A k := by
    intro k M
    induction M with
    | zero =>
      intro x hx
      exact hMono_le (Nat.zero_le k) hx
    | succ m ih =>
      intro x hx
      change (if k ≤ m then comp k m (f m x) else x) ∈ A k
      by_cases h : k ≤ m
      · rw [if_pos h]
        exact ih (f m x) (hInto m x hx)
      · rw [if_neg h]
        exact hMono_le (by omega) hx
  let Φ : ℕ → Lattice n → Lattice n := fun k x => comp k (Classical.choose (hExhaust x)) x
  have hΦ_eq : ∀ k M x, x ∈ A M → Φ k x = comp k M x := by
    intro k M x hx
    let M₀ := Classical.choose (hExhaust x)
    have hM₀ : x ∈ A M₀ := Classical.choose_spec (hExhaust x)
    have h1 := hcomp_eq_of_le k M₀ (max M₀ M) x hM₀ (le_max_left M₀ M)
    have h2 := hcomp_eq_of_le k M (max M₀ M) x hx (le_max_right M₀ M)
    exact h1.symm.trans h2
  have hΦ_id : ∀ k M x, x ∈ A M → M ≤ k → Φ k x = x := by
    intro k M x hx hMk
    rw [hΦ_eq k M x hx, hcomp_le k M x hMk]
  have hΦ_mem : ∀ k x, Φ k x ∈ A k := by
    intro k x
    exact hcomp_mem k (Classical.choose (hExhaust x)) x (Classical.choose_spec (hExhaust x))
  have hΦ_zero : ∀ x, Φ 0 x = v₀ := by
    intro x
    have hx := hΦ_mem 0 x
    rw [hA0, Set.mem_singleton_iff] at hx
    exact hx
  have hΦ_succ : ∀ k x, Φ k x = f k (Φ (k + 1) x) := by
    intro k x
    exact hcomp_succ k (Classical.choose (hExhaust x)) x (Classical.choose_spec (hExhaust x))
  have hfin_level : ∀ s : Finset (Lattice n), ∃ M : ℕ, (↑s : Set (Lattice n)) ⊆ A M := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      rcases ih with ⟨M₁, hM₁⟩
      rcases hExhaust a with ⟨M₂, hM₂⟩
      refine ⟨max M₁ M₂, ?_⟩
      intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxs
      · exact hMono_le (le_max_right M₁ M₂) hM₂
      · exact hMono_le (le_max_left M₁ M₂) (hM₁ hxs)
  have hΦ_small_pair : ∀ (s : Finset (Lattice n)), Small r s →
      ∀ k : ℕ, Small r (s.image (Φ (k + 1)) ∪ s.image (Φ k)) := by
    intro s hs
    rcases hfin_level s with ⟨M, hM⟩
    have hΦ_small : ∀ d k, M ≤ k + d → Small r (s.image (Φ k)) := by
      intro d
      induction d with
      | zero =>
        intro k hMk
        have heq : s.image (Φ k) = s := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [hΦ_id k M x (hM hx) (by omega)]
          · intro hy
            exact ⟨y, hy, hΦ_id k M y (hM hy) (by omega)⟩
        rwa [heq]
      | succ d ih =>
        intro k hMk
        by_cases hle : M ≤ k
        · have heq : s.image (Φ k) = s := by
            ext y
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rwa [hΦ_id k M x (hM hx) hle]
            · intro hy
              exact ⟨y, hy, hΦ_id k M y (hM hy) hle⟩
          rwa [heq]
        · have hprev : Small r (s.image (Φ (k + 1))) := ih (k + 1) (by omega)
          have hsub : (↑(s.image (Φ (k + 1))) : Set (Lattice n)) ⊆ A (k + 1) := by
            intro y hy
            simp only [Finset.coe_image, Set.mem_image] at hy
            rcases hy with ⟨x, _, rfl⟩
            exact hΦ_mem (k + 1) x
          have hpair := hContig k (s.image (Φ (k + 1))) hprev hsub
          have himg : (s.image (Φ (k + 1))).image (f k) = s.image (Φ k) := by
            rw [Finset.image_image]
            refine Finset.image_congr ?_
            intro x _
            exact (hΦ_succ k x).symm
          rw [himg] at hpair
          exact small_mono Finset.subset_union_right hpair
    intro k
    have hprev : Small r (s.image (Φ (k + 1))) := hΦ_small M (k + 1) (by omega)
    have hsub : (↑(s.image (Φ (k + 1))) : Set (Lattice n)) ⊆ A (k + 1) := by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      rcases hy with ⟨x, _, rfl⟩
      exact hΦ_mem (k + 1) x
    have hpair := hContig k (s.image (Φ (k + 1))) hprev hsub
    have himg : (s.image (Φ (k + 1))).image (f k) = s.image (Φ k) := by
      rw [Finset.image_image]
      refine Finset.image_congr ?_
      intro x _
      exact (hΦ_succ k x).symm
    rwa [himg] at hpair
  let lam : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 (((k : ℝ) + 1) * (((k : ℝ) + 2) * t - 1)))
  have hlam0 : ∀ k t, 0 ≤ lam k t := fun k t => le_max_left _ _
  have hlam1 : ∀ k t, lam k t ≤ 1 := fun k t => max_le (by norm_num) (min_le_left _ _)
  have hlam_left : ∀ k, lam k (1 / ((k : ℝ) + 2)) = 0 := by
    intro k
    have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
    dsimp [lam]
    have hval : ((k : ℝ) + 1) * (((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) - 1) = 0 := by
      field_simp [hpos]
      ring
    rw [hval]
    norm_num
  have hlam_right : ∀ k, lam k (1 / ((k : ℝ) + 1)) = 1 := by
    intro k
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    dsimp [lam]
    have hval : ((k : ℝ) + 1) * (((k : ℝ) + 2) * (1 / ((k : ℝ) + 1)) - 1) = 1 := by
      field_simp [hpos]
      ring
    rw [hval]
    norm_num
  let H : unitInterval × Realization n r → Realization n r := fun q =>
    if (q.1 : ℝ) = 0 then
      q.2
    else
      let k := ⌊1 / (q.1 : ℝ)⌋₊ - 1
      let u := lam k (q.1 : ℝ)
      ⟨fun y =>
          (1 - u) * (∑ᶠ x : Lattice n, if Φ (k + 1) x = y then q.2.val x else 0) +
          u * (∑ᶠ x : Lattice n, if Φ k x = y then q.2.val x else 0), by
        rcases q.2.property with ⟨s, hs, hs0, hsnn, hssum⟩
        have hT := hΦ_small_pair s hs k
        refine ⟨s.image (Φ (k + 1)) ∪ s.image (Φ k), hT, ?_⟩
        exact convex_combo_valid _ _ (s.image (Φ (k + 1))) (s.image (Φ k))
          (fun y hy => finsum_push_eq_zero_of_not_mem_image (Φ (k + 1)) _ s hs0 hy)
          (fun y _ => finsum_push_nonneg (Φ (k + 1)) _ s hs0 hsnn y)
          (by rw [sum_finsum_push (Φ (k + 1)) _ s hs0, hssum])
          (fun y hy => finsum_push_eq_zero_of_not_mem_image (Φ k) _ s hs0 hy)
          (fun y _ => finsum_push_nonneg (Φ k) _ s hs0 hsnn y)
          (by rw [sum_finsum_push (Φ k) _ s hs0, hssum])
          (hlam0 k (q.1 : ℝ)) (hlam1 k (q.1 : ℝ))⟩
  have hH_cont : @Continuous (unitInterval × Realization n r) (Realization n r)
      (@instTopologicalSpaceProd unitInterval (Realization n r) inferInstance (weakTopology n r))
      (weakTopology n r) H := by
    refine @continuous_prod_unitInterval_weakTopology n r (Realization n r) (weakTopology n r) H ?_
    intro ⟨s, hs⟩
    rcases hfin_level s with ⟨M, hM⟩
    have htail : @ContinuousOn (FaceRealization (r := r) s × unitInterval) (Realization n r)
        inferInstance (weakTopology n r)
        (fun q : FaceRealization (r := r) s × unitInterval => H (q.2, q.1.val))
        {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / ((M : ℝ) + 1)} := by
      have hbase : @Continuous (FaceRealization (r := r) s × unitInterval) (Realization n r)
          inferInstance (weakTopology n r)
          (fun q : FaceRealization (r := r) s × unitInterval => q.1.val) :=
        @Continuous.comp _ _ _ inferInstance inferInstance (weakTopology n r) _ _
          (continuous_faceRealization_val hs) continuous_fst
      refine @ContinuousOn.congr _ _ inferInstance (weakTopology n r) _ _ _
        (@Continuous.continuousOn _ _ inferInstance (weakTopology n r) _ _ hbase) ?_
      intro q hq
      change H (q.2, q.1.val) = q.1.val
      dsimp only [H]
      by_cases ht0 : (q.2 : ℝ) = 0
      · rw [if_pos ht0]
      · rw [if_neg ht0]
        apply Subtype.ext
        funext y
        have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 (Ne.symm ht0)
        have hbounds := nat_floor_inv_sub_one_bounds hpos q.2.property.2
        have hlt : 1 / (((⌊1 / (q.2 : ℝ)⌋₊ - 1 : ℕ) : ℝ) + 2) < 1 / ((M : ℝ) + 1) :=
          lt_of_lt_of_le hbounds.1 hq
        have hM_lt : ((M : ℝ) + 1) < ((⌊1 / (q.2 : ℝ)⌋₊ - 1 : ℕ) : ℝ) + 2 := by
          have hpos1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < ((⌊1 / (q.2 : ℝ)⌋₊ - 1 : ℕ) : ℝ) + 2 := by positivity
          exact (one_div_lt_one_div hpos2 hpos1).mp hlt
        have hMk : M ≤ ⌊1 / (q.2 : ℝ)⌋₊ - 1 := by
          have : (M : ℝ) < ((⌊1 / (q.2 : ℝ)⌋₊ - 1 : ℕ) : ℝ) + 1 := by linarith
          have hnat : M < (⌊1 / (q.2 : ℝ)⌋₊ - 1) + 1 := by exact_mod_cast this
          omega
        have hid1 : ∀ x ∈ s, Φ ((⌊1 / (q.2 : ℝ)⌋₊ - 1) + 1) x = x := fun x hx =>
          hΦ_id _ M x (hM hx) (by omega)
        have hid0 : ∀ x ∈ s, Φ (⌊1 / (q.2 : ℝ)⌋₊ - 1) x = x := fun x hx =>
          hΦ_id _ M x (hM hx) hMk
        dsimp only
        rw [finsum_push_id_of_eq _ _ s q.1.property hid1 y,
            finsum_push_id_of_eq _ _ s q.1.property hid0 y]
        ring
    have hseg : ∀ k : ℕ, @ContinuousOn (FaceRealization (r := r) s × unitInterval) (Realization n r)
        inferInstance (weakTopology n r)
        (fun q : FaceRealization (r := r) s × unitInterval => H (q.2, q.1.val))
        {q : FaceRealization (r := r) s × unitInterval |
          1 / ((k : ℝ) + 2) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)} := by
      intro k
      have hlam_cont : Continuous fun t : unitInterval => lam k (t : ℝ) := by
        dsimp [lam]
        fun_prop
      have hbase := continuous_convex_push_to_face (r := r) s (Φ (k + 1)) (Φ k)
        (hΦ_small_pair s hs k) (fun t => lam k (t : ℝ)) hlam_cont
        (fun t => hlam0 k (t : ℝ)) (fun t => hlam1 k (t : ℝ))
      refine @ContinuousOn.congr _ _ inferInstance (weakTopology n r) _ _ _
        (@Continuous.continuousOn _ _ inferInstance (weakTopology n r) _ _ hbase) ?_
      intro q hq
      rcases hq with ⟨hq1, hq2⟩
      have ht_pos : 0 < (q.2 : ℝ) := lt_of_lt_of_le (by positivity) hq1
      have ht0 : (q.2 : ℝ) ≠ 0 := ne_of_gt ht_pos
      dsimp only [H]
      rw [if_neg ht0]
      apply Subtype.ext
      funext y
      dsimp only
      rcases lt_or_eq_of_le hq1 with hlt | heq
      · have hk : ⌊1 / (q.2 : ℝ)⌋₊ - 1 = k := nat_floor_inv_sub_one_eq hlt hq2
        rw [hk]
      · have hk1 : ⌊1 / (q.2 : ℝ)⌋₊ - 1 = k + 1 := by
          apply nat_floor_inv_sub_one_eq
          · rw [← heq]
            have hpos1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
            rw [one_div_lt_one_div hpos2 hpos1]
            push_cast
            linarith
          · rw [← heq]
            push_cast
            have : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
            rw [this]
        rw [hk1, ← heq]
        have hr1 : lam (k + 1) (1 / ((k : ℝ) + 2)) = 1 := by
          have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [← hcast]
          exact hlam_right (k + 1)
        rw [hr1, hlam_left k]
        ring
    have hprefix : ∀ m : ℕ, m ≤ M →
        @ContinuousOn (FaceRealization (r := r) s × unitInterval) (Realization n r)
          inferInstance (weakTopology n r)
          (fun q : FaceRealization (r := r) s × unitInterval => H (q.2, q.1.val))
          {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / (((M - m : ℕ) : ℝ) + 1)} := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using htail
      | succ m ih =>
        intro hm
        let k := M - (m + 1)
        have hkm : M - m = k + 1 := by omega
        have hIH : @ContinuousOn (FaceRealization (r := r) s × unitInterval) (Realization n r)
            inferInstance (weakTopology n r)
            (fun q : FaceRealization (r := r) s × unitInterval => H (q.2, q.1.val))
            {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 2)} := by
          have h := ih (by omega)
          have hcast : (((M - m : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
            rw [hkm]; push_cast; ring
          rwa [hcast] at h
        have hcl1 : IsClosed
            {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 2)} :=
          isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
        have hcl2 : IsClosed
            {q : FaceRealization (r := r) s × unitInterval |
              1 / ((k : ℝ) + 2) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)} :=
          (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
            (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
        have hunion := @ContinuousOn.union_of_isClosed _ _ inferInstance (weakTopology n r)
          _ _ _ hIH (hseg k) hcl1 hcl2
        have hset :
            {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 2)} ∪
            {q : FaceRealization (r := r) s × unitInterval |
              1 / ((k : ℝ) + 2) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)} =
            {q : FaceRealization (r := r) s × unitInterval | (q.2 : ℝ) ≤ 1 / ((k : ℝ) + 1)} := by
          ext q
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro (h1 | ⟨_, h2⟩)
            · have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
              have hlt : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
                (one_div_le_one_div hpos2 hpos1).mpr (by linarith)
              exact le_trans h1 hlt
            · exact h2
          · intro hle
            rcases le_total (q.2 : ℝ) (1 / ((k : ℝ) + 2)) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨h2, hle⟩
        rwa [hset] at hunion
    have huniv :
        {q : FaceRealization (r := r) s × unitInterval |
          (q.2 : ℝ) ≤ 1 / (((M - M : ℕ) : ℝ) + 1)} = Set.univ := by
      ext q
      simp only [Nat.sub_self, Nat.cast_zero, zero_add, div_one, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      exact q.2.property.2
    have hcontOn := hprefix M le_rfl
    rw [huniv] at hcontOn
    exact (@continuousOn_univ _ _ inferInstance (weakTopology n r) _).mp hcontOn
  let v₀_pt : Realization n r :=
    ⟨fun y => if y = v₀ then 1 else 0, by
      refine ⟨{v₀}, small_singleton hr v₀, ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        simp [hx]
      · intro x hx
        rw [Finset.mem_singleton] at hx
        simp [hx]
      · simp⟩
  let : TopologicalSpace (Realization n r) := weakTopology n r
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨v₀_pt, ⟨⟨⟨H, hH_cont⟩, ?_, ?_⟩⟩⟩
  · intro p
    change H (0, p) = p
    simp [H]
  · intro p
    change H (1, p) = v₀_pt
    dsimp only [H]
    have h10 : ((1 : unitInterval) : ℝ) ≠ 0 := by norm_num
    rw [if_neg h10]
    apply Subtype.ext
    funext y
    have hk0 : ⌊1 / ((1 : unitInterval) : ℝ)⌋₊ - 1 = 0 := by
      apply nat_floor_inv_sub_one_eq <;> norm_num
    have hlam01 : lam 0 ((1 : unitInterval) : ℝ) = 1 := by
      have h := hlam_right 0
      simpa using h
    dsimp only
    rw [hk0, hlam01]
    rcases p.property with ⟨s, _, hs0, _, hssum⟩
    rw [finsum_push_const (Φ 0) p.val s hs0 hssum v₀ (fun x _ => hΦ_zero x) y]
    dsimp [v₀_pt]
    ring

/-- Single-vertex dismantling criterion: if `Lattice n` is exhausted by `A 0 ⊆ A 1 ⊆ ...`
starting at `{v₀}` such that `A (k + 1) ⊆ A k ∪ {v k}` and `v k` is dominated by some
`w k ∈ A k` within `A (k + 1)` at scale `r`, then `(Realization n r, weakTopology n r)`
is contractible. -/
theorem contractibleSpace_of_vertex_dismantling {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (v₀ : Lattice n) (A : ℕ → Set (Lattice n)) (v w : ℕ → Lattice n)
    (hA0 : A 0 = {v₀})
    (hMono : ∀ k, A k ⊆ A (k + 1))
    (hStep : ∀ k, ∀ x ∈ A (k + 1), x ∈ A k ∨ x = v k)
    (hExhaust : ∀ x, ∃ k, x ∈ A k)
    (hTarget : ∀ k, w k ∈ A k)
    (hDom : ∀ k, ∀ y ∈ A (k + 1),
      (l1Distance (v k) y : ℝ) ≤ r → (l1Distance (w k) y : ℝ) ≤ r) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  classical
  let f : ℕ → Lattice n → Lattice n := fun k x => if x ∈ A k then x else w k
  refine contractibleSpace_of_contiguous_exhaustion hr v₀ A f hA0 hMono hExhaust ?_ ?_ ?_
  · intro k x hx
    exact if_pos hx
  · intro k x _
    dsimp [f]
    split_ifs with hx
    · exact hx
    · exact hTarget k
  · intro k s hs hsA a ha b hb
    have hmem : ∀ z ∈ s ∪ s.image (f k), z ∈ s ∨ (v k ∈ s ∧ z = w k) := by
      intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with hzs | hzimg
      · exact Or.inl hzs
      · rw [Finset.mem_image] at hzimg
        rcases hzimg with ⟨u, hus, rfl⟩
        dsimp [f]
        by_cases hu : u ∈ A k
        · rw [if_pos hu]
          exact Or.inl hus
        · rw [if_neg hu]
          rcases hStep k u (hsA hus) with hu' | rfl
          · exact False.elim (hu hu')
          · exact Or.inr ⟨hus, rfl⟩
    rcases hmem a ha with has | ⟨hvs, rfl⟩
    · rcases hmem b hb with hbs | ⟨hvs, rfl⟩
      · exact hs a has b hbs
      · rw [l1Distance_comm]
        exact hDom k a (hsA has) (hs (v k) hvs a has)
    · rcases hmem b hb with hbs | ⟨_, rfl⟩
      · exact hDom k b (hsA hbs) (hs (v k) hvs b hbs)
      · rw [l1Distance_self]
        simpa using hr

/-- Block dismantling criterion: if `Lattice n` is exhausted by `B 0 ⊆ B 1 ⊆ ...` starting
at `{v₀}` such that each step `B m → B (m + 1)` decomposes into finitely many single-vertex
domination steps, then `(Realization n r, weakTopology n r)` is contractible. -/
theorem contractibleSpace_of_block_dismantling {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (v₀ : Lattice n) (B : ℕ → Set (Lattice n))
    (hB0 : B 0 = {v₀})
    (hExhaust : ∀ x, ∃ m, x ∈ B m)
    (hBlock : ∀ m, ∃ (L : ℕ) (C : Fin (L + 1) → Set (Lattice n)) (v w : Fin L → Lattice n),
      C 0 = B m ∧
      C (Fin.last L) = B (m + 1) ∧
      (∀ j : Fin L, C j.castSucc ⊆ C j.succ) ∧
      (∀ j : Fin L, ∀ x ∈ C j.succ, x ∈ C j.castSucc ∨ x = v j) ∧
      (∀ j : Fin L, w j ∈ C j.castSucc) ∧
      (∀ j : Fin L, ∀ y ∈ C j.succ,
        (l1Distance (v j) y : ℝ) ≤ r → (l1Distance (w j) y : ℝ) ≤ r)) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  classical
  let L : ℕ → ℕ := fun m => Classical.choose (hBlock m)
  let C : (m : ℕ) → Fin (L m + 1) → Set (Lattice n) :=
    fun m => Classical.choose (Classical.choose_spec (hBlock m))
  let v : (m : ℕ) → Fin (L m) → Lattice n :=
    fun m => Classical.choose (Classical.choose_spec (Classical.choose_spec (hBlock m)))
  let w : (m : ℕ) → Fin (L m) → Lattice n :=
    fun m => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hBlock m))))
  have hspec : ∀ m,
      C m 0 = B m ∧
      C m (Fin.last (L m)) = B (m + 1) ∧
      (∀ j : Fin (L m), C m j.castSucc ⊆ C m j.succ) ∧
      (∀ j : Fin (L m), ∀ x ∈ C m j.succ, x ∈ C m j.castSucc ∨ x = v m j) ∧
      (∀ j : Fin (L m), w m j ∈ C m j.castSucc) ∧
      (∀ j : Fin (L m), ∀ y ∈ C m j.succ,
        (l1Distance (v m j) y : ℝ) ≤ r → (l1Distance (w m j) y : ℝ) ≤ r) :=
    fun m => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hBlock m))))
  have hB_mono : ∀ m, B m ⊆ B (m + 1) := by
    intro m
    have hchain : ∀ (i : ℕ) (hi : i ≤ L m), C m 0 ⊆ C m ⟨i, Nat.lt_succ_of_le hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact Set.Subset.rfl
      | succ i ih =>
        intro hi
        exact (ih (Nat.le_of_succ_le hi)).trans ((hspec m).2.2.1 ⟨i, hi⟩)
    rw [← (hspec m).1, ← (hspec m).2.1]
    exact hchain (L m) le_rfl
  have hv0_B : ∀ m, v₀ ∈ B m := by
    intro m
    induction m with
    | zero => rw [hB0]; exact Set.mem_singleton v₀
    | succ m ih => exact hB_mono m ih
  let off : ℕ → ℕ := Nat.rec 0 (fun m acc => acc + L m + 1)
  have hoff_step : ∀ m, off (m + 1) = off m + L m + 1 := fun _ => rfl
  have hoff_lt : ∀ m, off m < off (m + 1) := fun m => by rw [hoff_step]; omega
  have hoff_mono : StrictMono off := strictMono_nat_of_lt_succ hoff_lt
  have hoff_ge : ∀ m, m ≤ off m := hoff_mono.id_le
  have hex_blk : ∀ k, ∃ m, k < off (m + 1) := by
    intro k
    refine ⟨k, lt_of_le_of_lt (hoff_ge k) (hoff_lt k)⟩
  let blk : ℕ → ℕ := fun k => Nat.find (hex_blk k)
  have hblk_lt : ∀ k, k < off (blk k + 1) := fun k => Nat.find_spec (hex_blk k)
  have hblk_le : ∀ k, off (blk k) ≤ k := by
    intro k
    cases h : blk k with
    | zero => exact Nat.zero_le k
    | succ m =>
      have hlt_m : m < Nat.find (hex_blk k) := by
        change m < blk k
        omega
      have hnot : ¬ k < off (m + 1) := Nat.find_min (hex_blk k) hlt_m
      omega
  have hblk_unique : ∀ k m, off m ≤ k → k < off (m + 1) → blk k = m := by
    intro k m h1 h2
    have hle : blk k ≤ m := Nat.find_min' (hex_blk k) h2
    by_contra hne
    have hlt : blk k < m := lt_of_le_of_ne hle hne
    have hle' : blk k + 1 ≤ m := hlt
    have hlt2 : off (blk k + 1) ≤ off m := hoff_mono.monotone hle'
    have hlt3 := hblk_lt k
    omega
  have hidx_lt : ∀ k, k - off (blk k) < L (blk k) + 1 := by
    intro k
    have h1 := hblk_le k
    have h2 := hblk_lt k
    rw [hoff_step] at h2
    omega
  let A : ℕ → Set (Lattice n) := fun k => C (blk k) ⟨k - off (blk k), hidx_lt k⟩
  let v' : ℕ → Lattice n := fun k =>
    if h : k - off (blk k) < L (blk k) then v (blk k) ⟨k - off (blk k), h⟩ else v₀
  let w' : ℕ → Lattice n := fun k =>
    if h : k - off (blk k) < L (blk k) then w (blk k) ⟨k - off (blk k), h⟩ else v₀
  have hA_eq : ∀ (k m i : ℕ) (hi : i < L m + 1),
      blk k = m → k - off m = i → A k = C m ⟨i, hi⟩ := by
    intro k m i hi hbm hki
    dsimp only [A]
    have haux : ∀ (m' : ℕ) (hm' : m' = m) (hi' : k - off m' < L m' + 1),
        C m' ⟨k - off m', hi'⟩ = C m ⟨i, hi⟩ := by
      rintro _ rfl hi'
      congr 1
      exact Fin.ext hki
    exact haux (blk k) hbm (hidx_lt k)
  refine contractibleSpace_of_vertex_dismantling hr v₀ A v' w' ?_ ?_ ?_ ?_ ?_ ?_
  · have hb0 : blk 0 = 0 := hblk_unique 0 0 le_rfl (lt_of_le_of_lt (Nat.zero_le _) (hoff_lt 0))
    rw [hA_eq 0 0 0 (Nat.zero_lt_succ _) hb0 (by simp [off])]
    exact (hspec 0).1.trans hB0
  · intro k
    by_cases h : k - off (blk k) < L (blk k)
    · have hb1 : blk (k + 1) = blk k := by
        apply hblk_unique (k + 1) (blk k)
        · have := hblk_le k; omega
        · have := hblk_le k; rw [hoff_step]; omega
      have heq : k + 1 - off (blk k) = (k - off (blk k)) + 1 := by
        have := hblk_le k; omega
      rw [hA_eq k (blk k) (k - off (blk k)) (Nat.lt_succ_of_lt h) rfl rfl,
          hA_eq (k + 1) (blk k) ((k - off (blk k)) + 1) (Nat.succ_lt_succ h) hb1 heq]
      exact (hspec (blk k)).2.2.1 ⟨k - off (blk k), h⟩
    · have heqL : k - off (blk k) = L (blk k) := by
        have := hidx_lt k; omega
      have hk1 : k + 1 = off (blk k + 1) := by
        have := hblk_le k; rw [hoff_step]; omega
      have hb1 : blk (k + 1) = blk k + 1 := by
        rw [hk1]
        exact hblk_unique (off (blk k + 1)) (blk k + 1) le_rfl (hoff_lt (blk k + 1))
      rw [hA_eq k (blk k) (L (blk k)) (Nat.lt_succ_self _) rfl heqL,
          hA_eq (k + 1) (blk k + 1) 0 (Nat.zero_lt_succ _) hb1 (by omega)]
      have hlast : (⟨L (blk k), Nat.lt_succ_self _⟩ : Fin (L (blk k) + 1)) = Fin.last (L (blk k)) := rfl
      have hzero : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L (blk k + 1) + 1)) = 0 := rfl
      rw [hlast, hzero, (hspec (blk k)).2.1, (hspec (blk k + 1)).1]
  · intro k x hx
    dsimp only [v']
    by_cases h : k - off (blk k) < L (blk k)
    · rw [dif_pos h]
      have hb1 : blk (k + 1) = blk k := by
        apply hblk_unique (k + 1) (blk k)
        · have := hblk_le k; omega
        · have := hblk_le k; rw [hoff_step]; omega
      have heq : k + 1 - off (blk k) = (k - off (blk k)) + 1 := by
        have := hblk_le k; omega
      rw [hA_eq k (blk k) (k - off (blk k)) (Nat.lt_succ_of_lt h) rfl rfl]
      rw [hA_eq (k + 1) (blk k) ((k - off (blk k)) + 1) (Nat.succ_lt_succ h) hb1 heq] at hx
      exact (hspec (blk k)).2.2.2.1 ⟨k - off (blk k), h⟩ x hx
    · rw [dif_neg h]
      left
      have heqL : k - off (blk k) = L (blk k) := by
        have := hidx_lt k; omega
      have hk1 : k + 1 = off (blk k + 1) := by
        have := hblk_le k; rw [hoff_step]; omega
      have hb1 : blk (k + 1) = blk k + 1 := by
        rw [hk1]
        exact hblk_unique (off (blk k + 1)) (blk k + 1) le_rfl (hoff_lt (blk k + 1))
      rw [hA_eq k (blk k) (L (blk k)) (Nat.lt_succ_self _) rfl heqL]
      rw [hA_eq (k + 1) (blk k + 1) 0 (Nat.zero_lt_succ _) hb1 (by omega)] at hx
      have hlast : (⟨L (blk k), Nat.lt_succ_self _⟩ : Fin (L (blk k) + 1)) = Fin.last (L (blk k)) := rfl
      have hzero : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L (blk k + 1) + 1)) = 0 := rfl
      rw [hlast, (hspec (blk k)).2.1]
      rw [hzero, (hspec (blk k + 1)).1] at hx
      exact hx
  · intro x
    rcases hExhaust x with ⟨m, hm⟩
    refine ⟨off m, ?_⟩
    have hbm : blk (off m) = m := hblk_unique (off m) m le_rfl (hoff_lt m)
    rw [hA_eq (off m) m 0 (Nat.zero_lt_succ _) hbm (by simp)]
    have hzero : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L m + 1)) = 0 := rfl
    rw [hzero, (hspec m).1]
    exact hm
  · intro k
    dsimp only [w']
    by_cases h : k - off (blk k) < L (blk k)
    · rw [dif_pos h, hA_eq k (blk k) (k - off (blk k)) (Nat.lt_succ_of_lt h) rfl rfl]
      exact (hspec (blk k)).2.2.2.2.1 ⟨k - off (blk k), h⟩
    · rw [dif_neg h]
      have heqL : k - off (blk k) = L (blk k) := by
        have := hidx_lt k; omega
      rw [hA_eq k (blk k) (L (blk k)) (Nat.lt_succ_self _) rfl heqL]
      have hlast : (⟨L (blk k), Nat.lt_succ_self _⟩ : Fin (L (blk k) + 1)) = Fin.last (L (blk k)) := rfl
      rw [hlast, (hspec (blk k)).2.1]
      exact hv0_B (blk k + 1)
  · intro k y hy hdist
    dsimp only [v', w'] at hdist ⊢
    by_cases h : k - off (blk k) < L (blk k)
    · rw [dif_pos h] at hdist ⊢
      have hb1 : blk (k + 1) = blk k := by
        apply hblk_unique (k + 1) (blk k)
        · have := hblk_le k; omega
        · have := hblk_le k; rw [hoff_step]; omega
      have heq : k + 1 - off (blk k) = (k - off (blk k)) + 1 := by
        have := hblk_le k; omega
      rw [hA_eq (k + 1) (blk k) ((k - off (blk k)) + 1) (Nat.succ_lt_succ h) hb1 heq] at hy
      exact (hspec (blk k)).2.2.2.2.2 ⟨k - off (blk k), h⟩ y hy hdist
    · rw [dif_neg h] at hdist ⊢
      exact hdist

/-- One-dimensional case: the closed Rips complex of `ℤ` is contractible at every scale `r ≥ 1`. -/
theorem contractibleSpace_one (r : ℝ) (hr : (1 : ℝ) ≤ r) :
    @ContractibleSpace (Realization 1 r) (weakTopology 1 r) := by
  let A : ℕ → Set (Lattice 1) := fun k =>
    {x : Lattice 1 | -((k / 2 : ℕ) : ℤ) ≤ x 0 ∧ x 0 ≤ (((k + 1) / 2 : ℕ) : ℤ)}
  let v : ℕ → Lattice 1 := fun k _ =>
    if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) + 1 else -(((k / 2 : ℕ) : ℤ) + 1)
  let w : ℕ → Lattice 1 := fun k _ =>
    if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -((k / 2 : ℕ) : ℤ)
  have hl1 : ∀ x y : Lattice 1, l1Distance x y = (x 0 - y 0).natAbs := by
    intro x y
    simp [l1Distance]
  refine contractibleSpace_of_vertex_dismantling (by linarith) (0 : Lattice 1) A v w ?_ ?_ ?_ ?_ ?_ ?_
  · ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext i
      fin_cases i
      change x 0 = 0
      omega
    · intro hx
      subst hx
      simp
  · intro k x hx
    simp only [A, Set.mem_ofPred_eq] at hx ⊢
    omega
  · intro k x hx
    simp only [A, Set.mem_ofPred_eq] at hx ⊢
    by_cases he : k % 2 = 0
    · by_cases hle : x 0 ≤ (((k + 1) / 2 : ℕ) : ℤ)
      · exact Or.inl ⟨by omega, hle⟩
      · right
        funext i
        fin_cases i
        change x 0 = v k 0
        dsimp only [v]
        rw [if_pos he]
        omega
    · by_cases hge : -((k / 2 : ℕ) : ℤ) ≤ x 0
      · exact Or.inl ⟨hge, by omega⟩
      · right
        funext i
        fin_cases i
        change x 0 = v k 0
        dsimp only [v]
        rw [if_neg he]
        omega
  · intro x
    refine ⟨2 * (x 0).natAbs, ?_⟩
    simp only [A, Set.mem_ofPred_eq]
    omega
  · intro k
    simp only [A, Set.mem_ofPred_eq]
    dsimp only [w]
    split_ifs <;> omega
  · intro k y hy hdist
    simp only [A, Set.mem_ofPred_eq] at hy
    rw [hl1] at hdist ⊢
    dsimp only [v, w] at hdist ⊢
    by_cases he : k % 2 = 0
    · rw [if_pos he] at hdist ⊢
      by_cases hytop : y 0 = ((k / 2 : ℕ) : ℤ) + 1
      · rw [hytop]
        have h1 : (((k / 2 : ℕ) : ℤ) - (((k / 2 : ℕ) : ℤ) + 1)).natAbs = 1 := by omega
        rw [h1]
        simpa using hr
      · have hle : (((k / 2 : ℕ) : ℤ) - y 0).natAbs ≤
            ((((k / 2 : ℕ) : ℤ) + 1) - y 0).natAbs := by omega
        exact le_trans (by exact_mod_cast hle) hdist
    · rw [if_neg he] at hdist ⊢
      by_cases hybot : y 0 = -(((k / 2 : ℕ) : ℤ) + 1)
      · rw [hybot]
        have h1 : (-((k / 2 : ℕ) : ℤ) - -(((k / 2 : ℕ) : ℤ) + 1)).natAbs = 1 := by omega
        rw [h1]
        simpa using hr
      · have hle : (-((k / 2 : ℕ) : ℤ) - y 0).natAbs ≤
            (-(((k / 2 : ℕ) : ℤ) + 1) - y 0).natAbs := by omega
        exact le_trans (by exact_mod_cast hle) hdist

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_09134.main := by
  intro h1 h2 n r hn hr
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact contractibleSpace_one r (by simpa using hr)
  | 2 => exact h1 r (by simpa using hr)
  | n + 3 => exact h2 (n + 3) r (by omega) hr

end OMA.R_arxiv_2405_09134_R1
