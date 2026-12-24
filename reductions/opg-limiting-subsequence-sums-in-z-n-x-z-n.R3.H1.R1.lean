import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3

/-!
# Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R3.H1.R1

Step `R3.H1` is the Bollobás–Leader bound `n (t + 1) ≤ |Σ₀|` for a zero-free sequence `a` of
length `n - 1 + t` in `ℤ_n²` whose set `Σ₀ = {0} ∪ Σ(a)` of subsequence sums has a proper
nontrivial stabilizer `K`. Write `m = |K|`.

Proved here (no hypothesis): the case `t + 1 ≤ m ≤ n`. This is the range of the extremal
sequence itself (`n - 1` copies of `(1, 0)` and `t` of `(0, 1)`, stabilizer `ℤ_n × {0}`).
* The terms lying in `K` form a zero-free sequence in `K`, whose sums with `0` are at least
  one more than its length; so at most `m - 1` terms lie in `K`.
* `Σ₀` is `K`-periodic, so `Σ₀ = Σ₀(U) + K`, `U` the terms outside `K`. Adding a term of `U`
  to a `K`-periodic partial sum set either adds a whole new coset of `K`, or fixes it; in the
  second case that term would stabilize `Σ₀`, hence lie in `K`. So `m (|U| + 1) ≤ |Σ₀|`.
* With `|U| ≥ n + t - m` this gives `m (n + t - m + 1) ≤ |Σ₀|`, and
  `m (n + t - m + 1) - n (t + 1) = (n - m) (m - t - 1) ≥ 0`.

Left open:
* `H1`: stabilizer larger than `n` (then `K` is not cyclic);
* `H2`: stabilizer of order at most `t` and at least `2 (t + 1) / 3`;
* `H3`: stabilizer of order below `2 (t + 1) / 3`.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)

section Growth

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*} [DecidableEq ι]

-- `Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)`: sums over all subsets of `s`,
-- the empty one included.

lemma mem_allSums (a : ι → G) (s : Finset ι) (x : G) :
    x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) ↔ ∃ J ⊆ s, ∑ i ∈ J, a i = x := by
  simp

lemma zero_mem_allSums (a : ι → G) (s : Finset ι) : (0 : G) ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) :=
  (mem_allSums a s 0).mpr ⟨∅, empty_subset _, sum_empty⟩

lemma allSums_insert (a : ι → G) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (insert i s))) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) ∪ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))).image (· + a i) := by
  ext x
  simp only [mem_union, mem_image, mem_powerset]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    by_cases hiJ : i ∈ J
    · right
      refine ⟨∑ j ∈ J.erase i, a j, ⟨J.erase i, ?_, rfl⟩, ?_⟩
      · intro j hj
        have hj' := mem_erase.mp hj
        rcases mem_insert.mp (hJ hj'.2) with h | h
        · exact absurd h hj'.1
        · exact h
      · rw [add_comm, add_sum_erase _ _ hiJ]
    · left
      refine ⟨J, ?_, rfl⟩
      intro j hj
      rcases mem_insert.mp (hJ hj) with h | h
      · exact absurd (h ▸ hj) hiJ
      · exact h
  · rintro (⟨J, hJ, rfl⟩ | ⟨y, ⟨J, hJ, rfl⟩, rfl⟩)
    · exact ⟨J, hJ.trans (subset_insert _ _), rfl⟩
    · have hiJ : i ∉ J := fun h => hi (hJ h)
      refine ⟨insert i J, insert_subset_insert _ hJ, ?_⟩
      rw [sum_insert hiJ, add_comm]

/-- A zero-free family has at least `|s| + 1` sums over subsets of `s`. -/
lemma card_allSums_ge (a : ι → G) (hf : ∀ J : Finset ι, J.Nonempty → ∑ i ∈ J, a i ≠ 0)
    (s : Finset ι) : s.card + 1 ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [allSums_insert a s i hi, card_insert_of_notMem hi]
    have hnew : (∑ j ∈ insert i s, a j) ∉ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) := by
      intro h
      obtain ⟨J, hJ, he⟩ := (mem_allSums a s _).mp h
      have hsub : J ⊆ insert i s := hJ.trans (subset_insert _ _)
      have hd := sum_sdiff (f := a) hsub
      rw [he] at hd
      have hz : ∑ j ∈ insert i s \ J, a j = 0 := by
        have := congrArg (· - ∑ j ∈ insert i s, a j) hd
        simpa using this
      have hiJ : i ∉ J := fun h => hi (hJ h)
      exact hf _ ⟨i, mem_sdiff.mpr ⟨mem_insert_self _ _, hiJ⟩⟩ hz
    have hmem : (∑ j ∈ insert i s, a j) ∈ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))).image (· + a i) := by
      refine mem_image.mpr ⟨∑ j ∈ s, a j, (mem_allSums a s _).mpr ⟨s, Subset.rfl, rfl⟩, ?_⟩
      rw [sum_insert hi, add_comm]
    calc s.card + 1 + 1 ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))).card + 1 := by omega
      _ = (insert (∑ j ∈ insert i s, a j) ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)))).card := (card_insert_of_notMem hnew).symm
      _ ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) ∪ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))).image (· + a i)).card := by
          apply card_le_card
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_union_right _ hmem
          · exact mem_union_left _ hx

variable [Fintype G]

/-- The periodic hull `X + K` of a finset, `K` given as a finset of a subgroup. -/
lemma add_periodic (K : AddSubgroup G) [DecidablePred (· ∈ K)] (X : Finset G) {x k : G}
    (hx : x ∈ X + univ.filter (· ∈ K)) (hk : k ∈ K) : x + k ∈ X + univ.filter (· ∈ K) := by
  obtain ⟨y, hy, k₀, hk₀, rfl⟩ := mem_add.mp hx
  refine mem_add.mpr ⟨y, hy, k₀ + k, ?_, by abel⟩
  exact mem_filter.mpr ⟨mem_univ _, K.add_mem (mem_filter.mp hk₀).2 hk⟩

lemma card_filter_mem (K : AddSubgroup G) [DecidablePred (· ∈ K)] :
    (univ.filter (· ∈ K) : Finset G).card = Nat.card K := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]

/-- The growth lemma: when `K` is exactly the stabilizer of `Σ₀ = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ`)) (all of `K` are
periods, and every period lies in `K`), the terms outside `K` give `|K| (|s| + 1)` sums. -/
lemma card_mul_le [Fintype ι] (a : ι → G) (K : AddSubgroup G) [DecidablePred (· ∈ K)]
    (hper : ∀ k ∈ K, ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔ x + k ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)))
    (hstab : ∀ g, (∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔ x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ))) → g ∈ K)
    (s : Finset ι) (hs : ∀ i ∈ s, a i ∉ K) :
    Nat.card K * (s.card + 1) ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) + univ.filter (· ∈ K)).card := by
  set Kf : Finset G := univ.filter (· ∈ K) with hKf
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (∅ : Finset ι))) = {0} := by simp
    rw [h0, singleton_add, zero_vadd, card_filter_mem]
    simp
  | @insert i s hi ih =>
    have ih := ih (fun j hj => hs j (mem_insert_of_mem hj))
    have hai : a i ∉ K := hs i (mem_insert_self _ _)
    set X := (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s)) + Kf with hX
    -- the full sum set is `X + (sums of the rest)`
    have hfull : ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔ ∃ y ∈ X, ∃ z ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ \ s))), y + z = x := by
      intro x
      constructor
      · intro hx
        obtain ⟨J, -, rfl⟩ := (mem_allSums a _ _).mp hx
        refine ⟨∑ j ∈ J ∩ s, a j, ?_, ∑ j ∈ J \ s, a j, ?_, ?_⟩
        · refine mem_add.mpr ⟨_, (mem_allSums a s _).mpr ⟨J ∩ s, inter_subset_right, rfl⟩, 0,
            mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩, add_zero _⟩
        · exact (mem_allSums a _ _).mpr ⟨J \ s, fun j hj => mem_sdiff.mpr
            ⟨mem_univ _, (mem_sdiff.mp hj).2⟩, rfl⟩
        · rw [add_comm, ← sum_union (disjoint_sdiff_inter J s), sdiff_union_inter]
      · rintro ⟨y, hy, z, hz, rfl⟩
        obtain ⟨w, hw, k, hk, rfl⟩ := mem_add.mp hy
        obtain ⟨J, hJ, rfl⟩ := (mem_allSums a s _).mp hw
        obtain ⟨J', hJ', rfl⟩ := (mem_allSums a _ _).mp hz
        have hdis : Disjoint J J' := by
          rw [disjoint_left]
          intro j hj hj'
          exact (mem_sdiff.mp (hJ' hj')).2 (hJ hj)
        have hmem : ∑ j ∈ J ∪ J', a j ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) :=
          (mem_allSums a _ _).mpr ⟨J ∪ J', subset_univ _, rfl⟩
        have h2 := (hper k (mem_filter.mp hk).2 _).mp hmem
        rw [sum_union hdis] at h2
        convert h2 using 1
        abel
    -- the image `X + a i` is not contained in `X`
    have hnot : ¬ (X.image (· + a i) ⊆ X) := by
      intro hsub
      have heq : X.image (· + a i) = X :=
        eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (add_left_injective _)])
      apply hai
      apply hstab
      intro x
      rw [hfull, hfull]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        refine ⟨y + a i, ?_, z, hz, by abel⟩
        rw [← heq]
        exact mem_image_of_mem _ hy
      · rintro ⟨y, hy, z, hz, he⟩
        rw [← heq] at hy
        obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
        refine ⟨y', hy', z, hz, ?_⟩
        rw [show y' + z = y' + a i + z - a i by abel, he]
        abel
    obtain ⟨y, hy, hyX⟩ := not_subset.mp hnot
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hy
    -- the new set
    have hnewset : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (insert i s))) + Kf = X ∪ X.image (· + a i) := by
      rw [allSums_insert a s i hi, union_add]
      congr 1
      ext w
      simp only [hX, mem_add, mem_image]
      constructor
      · rintro ⟨u, ⟨v, hv, rfl⟩, k, hk, rfl⟩
        exact ⟨v + k, ⟨v, hv, k, hk, rfl⟩, by abel⟩
      · rintro ⟨u, ⟨v, hv, k, hk, rfl⟩, rfl⟩
        exact ⟨v + a i, ⟨v, hv, rfl⟩, k, hk, by abel⟩
    have hcoset : Disjoint X (Kf.image (fun k => x₀ + a i + k)) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hw'
      apply hyX
      have := add_periodic K ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))) hw (K.neg_mem (mem_filter.mp hk).2)
      simpa using this
    have hsub : X ∪ Kf.image (fun k => x₀ + a i + k) ⊆ X ∪ X.image (· + a i) := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact mem_union_left _ hw
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
        refine mem_union_right _ (mem_image.mpr ⟨x₀ + k, ?_, by abel⟩)
        exact add_periodic K ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset s))) hx₀ (mem_filter.mp hk).2
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hcoset, card_image_of_injective _ (add_right_injective _),
      card_filter_mem] at hcard
    rw [hnewset, card_insert_of_notMem hi]
    calc Nat.card K * (s.card + 1 + 1) = Nat.card K * (s.card + 1) + Nat.card K := by ring
      _ ≤ X.card + Nat.card K := by omega
      _ ≤ _ := hcard

end Growth

/-- Stabilizer larger than `n`. -/
def H1 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → n < Nat.card K →
        ∀ q : ℕ, (insert 0 (subseqSums a)).card = Nat.card K * q →
          n * (t + 1) ≤ Nat.card K * q

/-- Stabilizer of order at most `t` but at least `2 (t + 1) / 3`. -/
def H2 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → Nat.card K ≤ t → 2 * (t + 1) ≤ 3 * Nat.card K →
        ∀ q : ℕ, (insert 0 (subseqSums a)).card = Nat.card K * q →
          n * (t + 1) ≤ Nat.card K * q

/-- Stabilizer of order below `2 (t + 1) / 3`. -/
def H3 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → 3 * Nat.card K < 2 * (t + 1) →
        ∀ q : ℕ, (insert 0 (subseqSums a)).card = Nat.card K * q →
          n * (t + 1) ≤ Nat.card K * q

theorem main : H1 → H2 → H3 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3.H1 := by
  intro h1 h2 h3 n t hn ht a h0 K hK hbot htop q hq
  by_cases hbig : n < Nat.card K
  · exact h1 n t hn ht a h0 K hK hbot htop hbig q hq
  by_cases hlow : 3 * Nat.card K < 2 * (t + 1)
  · exact h3 n t hn ht a h0 K hK hbot htop hlow q hq
  by_cases hsmall : Nat.card K ≤ t
  · exact h2 n t hn ht a h0 K hK hbot htop hsmall (by omega) q hq
  classical
  have : NeZero n := ⟨by omega⟩
  -- the sum set with zero is `(Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ`))
  have hS0 : insert 0 (subseqSums a) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
    ext x
    unfold subseqSums
    rw [mem_allSums, mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ⟨∅, empty_subset _, sum_empty⟩
      · obtain ⟨J, -, rfl⟩ := mem_image.mp hx
        exact ⟨J, subset_univ _, rfl⟩
    · rintro ⟨J, -, rfl⟩
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · left; simp
      · right
        exact mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩, rfl⟩
  have hf : ∀ J : Finset (Fin (n - 1 + t)), J.Nonempty → ∑ i ∈ J, a i ≠ 0 := by
    intro J hJ he
    apply h0
    simp only [subseqSums, mem_image, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨J, hJ, he⟩
  rw [hS0] at hK hq
  have hper : ∀ k ∈ K, ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔ x + k ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) :=
    fun k hk => (hK k).mp hk
  have hstab : ∀ g, (∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔ x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ))) → g ∈ K :=
    fun g hg => (hK g).mpr hg
  set U : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∉ K with hU
  set T : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∈ K with hT
  -- terms in `K`: at most `|K| - 1`
  have hTK : T.card + 1 ≤ Nat.card K := by
    have h1 := card_allSums_ge a hf T
    have hsub : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset T)) ⊆ univ.filter (· ∈ K) := by
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := (mem_allSums a T _).mp hx
      exact mem_filter.mpr ⟨mem_univ _, K.sum_mem fun j hj => (mem_filter.mp (hJ hj)).2⟩
    have h2 := card_le_card hsub
    rw [card_filter_mem] at h2
    omega
  -- terms outside `K`: each adds a coset
  have hUK : Nat.card K * (U.card + 1) ≤ Nat.card K * q := by
    have h1 := card_mul_le a K hper hstab U (fun i hi => (mem_filter.mp hi).2)
    have hsub : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset U)) + univ.filter (· ∈ K) ⊆ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
      intro x hx
      obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.mp hx
      obtain ⟨J, -, rfl⟩ := (mem_allSums a U _).mp hy
      exact (hper k (mem_filter.mp hk).2 _).mp ((mem_allSums a _ _).mpr ⟨J, subset_univ _, rfl⟩)
    have h2 := card_le_card hsub
    omega
  have hTU : T.card + U.card = n - 1 + t := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - 1 + t))))
      (fun i => a i ∈ K)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hq' : U.card + 1 ≤ q := Nat.le_of_mul_le_mul_left hUK hpos
  -- arithmetic: `m (n + t - m + 1) ≥ n (t + 1)` when `t + 1 ≤ m ≤ n`
  set m := Nat.card K with hm
  have hmn : m ≤ n := by omega
  have htm : t + 1 ≤ m := by omega
  have hU' : n + t + 1 ≤ U.card + m + 1 := by omega
  have key : n * (t + 1) ≤ m * (U.card + 1) := by
    have h3 : (n : ℤ) * (t + 1) ≤ (m : ℤ) * ((n : ℤ) + t - m + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (m : ℤ) ≤ n by exact_mod_cast hmn))
        (sub_nonneg.mpr (show ((t : ℤ) + 1) ≤ m by exact_mod_cast htm))]
    have h4 : (m : ℤ) * ((n : ℤ) + t - m + 1) ≤ (m : ℤ) * ((U.card : ℤ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ((n : ℤ) + t + 1) ≤ U.card + m + 1 := by exact_mod_cast hU'
      linarith
    exact_mod_cast h3.trans h4
  calc n * (t + 1) ≤ m * (U.card + 1) := key
    _ ≤ m * q := Nat.mul_le_mul_left m hq'

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
