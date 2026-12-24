import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1

/-!
# Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R3.H1.R1.H3.R1

Step `H3` is the bound `n (t + 1) ≤ |Σ₀|` for a zero-free sequence `a` of length `n - 1 + t` in
`ℤ_n²` whose set `Σ₀ = {0} ∪ Σ(a)` has a nontrivial proper stabilizer `K` with
`3 |K| < 2 (t + 1)`. For a subgroup `P ≥ K` let `c(P)` be the number of terms in `P` outside `K`
and `S(P)` the sums of those terms, thickened by `K`; write `c(P) = n - 1 + s`.

Proved here: `H3` follows from `n |K| (s + 2) ≤ 2 |S(P)|` for `s ≥ 2` (used at `P = ℤ_n²`, where
`s ≥ t - |K| + 1`), and this bound follows, by induction on `|P|`, from its spread cases.
Take `K ≤ H < P` and let `R` be the stabilizer of (sums of the terms of `P` outside `H`) `+ H`.
* If `R = P`, those sums reach every coset of `H` in `P`, so `|P| |S(H)| ≤ |S(P)| |H|`, with
  `|S(H)| ≥ |K| (c(H) + 1)`.
* If `R < P`, the `p` terms outside `R` reach at least `p + 1` cosets of `R`, so
  `(p + 1) |S(R)| ≤ |S(P)|`, and `R` is treated by induction or by `|S(R)| ≥ |K| (c(R) + 1)`.

Left open, both only for spread sequences: every `H` with `K ≤ H < P` and `s ≤ 2 c(H)` or
`|P| ≤ n |H|` satisfies `2 |P| (c(H) + 1) < n |H| (s + 2)`.
* `H1`: some proper `H` has `s ≤ 2 c(H)`;
* `H2`: every proper `H` has `2 c(H) < s`.

Computed, not proved: an exhaustive search over the quotients `P / K = ℤ_n × ℤ_b` with
`(n, b)` = (4,4), (5,5), (6,3), (6,6), (7,7), (8,4), (9,3), (10,5), (12,3), (12,4), (15,3) found no
sequence as in `H2`, and few as in `H1`, all of them well above the bound.
-/


namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
  (mem_allSums zero_mem_allSums allSums_insert card_filter_mem add_periodic card_allSums_ge)

section Growth

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {ι : Type*} [DecidableEq ι]

lemma sums_union (a : ι → G) (V W : Finset ι) (h : Disjoint V W) : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V ∪ W))) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (W))) := by
  ext x
  rw [mem_allSums, mem_add]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨∑ i ∈ J ∩ V, a i, (mem_allSums a V _).mpr ⟨_, inter_subset_right, rfl⟩,
      ∑ i ∈ J \ V, a i, (mem_allSums a W _).mpr ⟨_, ?_, rfl⟩, ?_⟩
    · intro i hi
      have h1 := mem_sdiff.mp hi
      exact (mem_union.mp (hJ h1.1)).resolve_left h1.2
    · rw [add_comm, ← sum_union (disjoint_sdiff_inter J V), sdiff_union_inter]
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨J, hJ, rfl⟩ := (mem_allSums a V _).mp hy
    obtain ⟨J', hJ', rfl⟩ := (mem_allSums a W _).mp hz
    exact ⟨J ∪ J', union_subset_union hJ hJ',
      sum_union (disjoint_of_subset_left hJ (disjoint_of_subset_right hJ' h))⟩

lemma mem_hull (X : Finset G) (K : AddSubgroup G) [DecidablePred (· ∈ K)] (x : G) :
    x ∈ X + (Finset.univ.filter (· ∈ K)) ↔ ∃ y ∈ X, x - y ∈ K := by
  rw [mem_add]
  constructor
  · rintro ⟨y, hy, k, hk, rfl⟩
    exact ⟨y, hy, by simpa using hk⟩
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, hy, x - y, by simpa using hk, by abel⟩

lemma ap_mono (a : ι → G) (K : AddSubgroup G) [DecidablePred (· ∈ K)] (V W : Finset ι)
    (hVW : V ⊆ W) (hW : ∀ g, (∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (W))) + (Finset.univ.filter (· ∈ K)), x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (W))) + (Finset.univ.filter (· ∈ K))) → g ∈ K) :
    ∀ g, (∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K)), x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))) → g ∈ K := by
  intro g hg
  apply hW
  have he : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (W))) + (Finset.univ.filter (· ∈ K)) = ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))) + (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (W \ V))) := by
    have h1 := sums_union a V (W \ V) disjoint_sdiff
    rw [union_sdiff_of_subset hVW] at h1
    rw [h1, add_right_comm]
  rw [he]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨y + g, hg y hy, z, hz, by abel⟩

lemma grow (a : ι → G) (K : AddSubgroup G) [DecidablePred (· ∈ K)] (V : Finset ι)
    (hV : ∀ i ∈ V, a i ∉ K)
    (hap : ∀ g, (∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K)), x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))) → g ∈ K) :
    Nat.card K * (V.card + 1) ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))).card := by
  induction V using Finset.induction_on with
  | empty =>
    have h0 : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset ((∅ : Finset ι)))) = {0} := by simp
    rw [h0, singleton_add, zero_vadd, card_filter_mem]
    simp
  | @insert i V hi ih =>
    have hap' := ap_mono a K V (insert i V) (subset_insert _ _) hap
    have ih := ih (fun j hj => hV j (mem_insert_of_mem hj)) hap'
    have hai := hV i (mem_insert_self _ _)
    have hex : ∃ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K)), x + a i ∉ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K)) := by
      by_contra hcon
      push_neg at hcon
      exact hai (hap' _ hcon)
    obtain ⟨x, hx, hxn⟩ := hex
    have hsub : ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))) ∪ (Finset.univ.filter (· ∈ K)).image (fun k => x + a i + k) ⊆ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (insert i V))) + (Finset.univ.filter (· ∈ K)) := by
      rw [allSums_insert a V i hi, union_add]
      apply union_subset_union Subset.rfl
      intro w hw
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
      obtain ⟨y, hy, hyk⟩ := (mem_hull _ K x).mp hx
      refine (mem_hull _ K _).mpr ⟨y + a i, mem_image_of_mem _ hy, ?_⟩
      rw [show x + a i + k - (y + a i) = (x - y) + k by abel]
      exact K.add_mem hyk (mem_filter.mp hk).2
    have hdis : Disjoint ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))) ((Finset.univ.filter (· ∈ K)).image (fun k => x + a i + k)) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hw'
      apply hxn
      have := add_periodic K (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) hw (K.neg_mem (mem_filter.mp hk).2)
      simpa using this
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injective _ (add_right_injective _),
      card_filter_mem] at hc
    rw [card_insert_of_notMem hi]
    calc Nat.card K * (V.card + 1 + 1) = Nat.card K * (V.card + 1) + Nat.card K := by ring
      _ ≤ _ := by omega

lemma coset_count (H : AddSubgroup G) [DecidablePred (· ∈ H)] (X Y : Finset G)
    (hY : ∀ y ∈ Y, y ∈ H) :
    (X + (Finset.univ.filter (· ∈ H))).card * Y.card ≤ (X + Y).card * Nat.card H := by
  have hrep : ∀ c : G ⧸ H, ∃ x : G, (∃ y ∈ X, (y : G ⧸ H) = c) → x ∈ X ∧ (x : G ⧸ H) = c := by
    intro c
    by_cases h : ∃ y ∈ X, (y : G ⧸ H) = c
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hrep
  have hfz : ∀ z ∈ X + (Finset.univ.filter (· ∈ H)), f (z : G ⧸ H) ∈ X ∧ z - f (z : G ⧸ H) ∈ H := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := (mem_hull X H z).mp hz
    have hq : (y : G ⧸ H) = z := by
      rw [QuotientAddGroup.eq]
      rwa [neg_add_eq_sub]
    have h1 := hf (z : G ⧸ H) ⟨y, hy, hq⟩
    refine ⟨h1.1, ?_⟩
    have h2 := QuotientAddGroup.eq.mp h1.2
    rwa [neg_add_eq_sub] at h2
  rw [← card_filter_mem H, ← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun p : G × G => (f (p.1 : G ⧸ H) + p.2, p.1 - f (p.1 : G ⧸ H))) ?_ ?_
  · rintro ⟨z, y⟩ hp
    have hp' := mem_product.mp (mem_coe.mp hp)
    have h1 := hfz z hp'.1
    exact mem_coe.mpr (mem_product.mpr ⟨add_mem_add h1.1 hp'.2,
      mem_filter.mpr ⟨mem_univ _, h1.2⟩⟩)
  · rintro ⟨z, y⟩ hp ⟨z', y'⟩ hp' he
    have hp := mem_product.mp (mem_coe.mp hp)
    have hp' := mem_product.mp (mem_coe.mp hp')
    have h1 := hfz z hp.1
    have h2 := hfz z' hp'.1
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have hzz : (z : G ⧸ H) = z' := by
      rw [QuotientAddGroup.eq, neg_add_eq_sub]
      have e3 : z' - z = (z' - f (z' : G ⧸ H)) - (z - f (z : G ⧸ H)) + (y - y')
          + ((f (z' : G ⧸ H) + y') - (f (z : G ⧸ H) + y)) := by abel
      rw [e3, e1, sub_self, add_zero]
      exact H.add_mem (H.sub_mem h2.2 h1.2) (H.sub_mem (hY _ hp.2) (hY _ hp'.2))
    rw [hzz] at e1 e2
    have e4 := sub_left_injective e2
    have e5 := add_left_cancel e1
    exact Prod.ext e4 e5

lemma exists_periods (T : Finset G) :
    ∃ R : AddSubgroup G, ∀ g, g ∈ R ↔ ∀ x ∈ T, x + g ∈ T := by
  refine ⟨{ carrier := {g | ∀ x ∈ T, x + g ∈ T}, zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ },
    fun g => Iff.rfl⟩
  · intro g h hg hh x hx
    rw [← add_assoc]
    exact hh _ (hg x hx)
  · intro x hx
    rwa [add_zero]
  · intro g hg x hx
    have hsub : T.image (· + g) ⊆ T := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
      exact hg y hy
    have heq : T.image (· + g) = T :=
      eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ (add_left_injective g)])
    rw [← heq] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using hy

lemma sums_mem (a : ι → G) (H : AddSubgroup G) (V : Finset ι) (hV : ∀ i ∈ V, a i ∈ H) :
    ∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))), x ∈ H := by
  intro x hx
  obtain ⟨J, hJ, rfl⟩ := (mem_allSums a V _).mp hx
  exact H.sum_mem fun j hj => hV j (hJ hj)

/-- Terms of `V` in `H` against terms outside: either the outside terms reach every coset of `H`
in `P`, or a subgroup `R` between `H` and `P` splits the sum set as a product. -/
lemma dichotomy (a : ι → G) (K H P : AddSubgroup G) [DecidablePred (· ∈ K)]
    [∀ R : AddSubgroup G, DecidablePred (· ∈ R)] (hKH : K ≤ H) (hHP : H ≤ P) (V : Finset ι)
    (hV : ∀ i ∈ V, a i ∈ P) :
    Nat.card P * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ H)))) + (Finset.univ.filter (· ∈ K))).card
        ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))).card * Nat.card H ∨
    ∃ R : AddSubgroup G, H ≤ R ∧ R < P ∧
      ((V.filter (fun i => a i ∉ R)).card + 1) * Nat.card R ≤ Nat.card P ∧
      ((V.filter (fun i => a i ∉ R)).card + 1) * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K))).card
        ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))).card := by
  -- cosets of a subgroup `R ≥ K`
  have hprod : ∀ R : AddSubgroup G, K ≤ R →
      ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R)))) + (Finset.univ.filter (· ∈ R))).card * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K))).card
        ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K))).card * Nat.card R := by
    intro R hKR
    have h1 := coset_count R (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R))))
      ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K))) (by
        intro y hy
        obtain ⟨z, hz, k, hk, rfl⟩ := mem_add.mp hy
        exact R.add_mem (sums_mem a R _ (fun i hi => (mem_filter.mp hi).2) z hz)
          (hKR (mem_filter.mp hk).2))
    have h2 := sums_union a (V.filter (fun i => a i ∈ R)) (V.filter (fun i => a i ∉ R))
      (disjoint_filter_filter_not _ _ _)
    rw [filter_union_filter_not_eq] at h2
    have h3 : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R)))) + ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K)))
        = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V))) + (Finset.univ.filter (· ∈ K)) := by
      rw [h2, ← add_assoc, add_comm (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R))))]
    rwa [h3] at h1
  obtain ⟨R, hR⟩ := exists_periods ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)))
  have hHR : H ≤ R := by
    intro h hh
    rw [hR]
    intro x hx
    exact add_periodic H _ hx hh
  have hTP : ∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)), x ∈ P := by
    intro x hx
    obtain ⟨z, hz, k, hk, rfl⟩ := mem_add.mp hx
    exact P.add_mem (sums_mem a P _ (fun i hi => hV i (mem_filter.mp hi).1) z hz)
      (hHP (mem_filter.mp hk).2)
  have h0T : (0 : G) ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)) :=
    (mem_hull _ H 0).mpr ⟨0, zero_mem_allSums a _, by simpa using H.zero_mem⟩
  have hRT : ∀ g ∈ R, g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)) := by
    intro g hg
    have := (hR g).mp hg 0 h0T
    rwa [zero_add] at this
  have hRP : R ≤ P := fun g hg => hTP g (hRT g hg)
  rcases eq_or_lt_of_le hRP with heq | hlt
  · left
    have hc : Nat.card P ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H))).card := by
      rw [← card_filter_mem P]
      apply card_le_card
      intro x hx
      exact hRT x (heq ▸ (mem_filter.mp hx).2)
    exact (Nat.mul_le_mul_right _ hc).trans (hprod H hKH)
  · right
    refine ⟨R, hHR, hlt, ?_⟩
    -- the outside sums modulo `H` are the sums of the terms outside `R`, modulo `R`
    have hT : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R)))) + (Finset.univ.filter (· ∈ R)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (mem_hull _ H x).mp hx
        obtain ⟨J, hJ, rfl⟩ := (mem_allSums a _ _).mp hy
        refine (mem_hull _ R x).mpr ⟨∑ i ∈ J.filter (fun i => a i ∉ R), a i,
          (mem_allSums a _ _).mpr ⟨_, ?_, rfl⟩, ?_⟩
        · intro i hi
          have h1 := mem_filter.mp hi
          exact mem_filter.mpr ⟨(mem_filter.mp (hJ h1.1)).1, h1.2⟩
        · have h2 := sum_filter_add_sum_filter_not J (fun i => a i ∈ R) a
          have h3 : x - ∑ i ∈ J.filter (fun i => a i ∉ R), a i
              = (x - ∑ i ∈ J, a i) + ∑ i ∈ J.filter (fun i => a i ∈ R), a i := by
            rw [← h2]; abel
          rw [h3]
          exact R.add_mem (hHR hyx) (R.sum_mem fun i hi => (mem_filter.mp hi).2)
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (mem_hull _ R x).mp hx
        obtain ⟨J, hJ, rfl⟩ := (mem_allSums a _ _).mp hy
        have h1 : ∑ i ∈ J, a i ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ H)))) + (Finset.univ.filter (· ∈ H)) := by
          refine (mem_hull _ H _).mpr ⟨∑ i ∈ J, a i, (mem_allSums a _ _).mpr ⟨J, ?_, rfl⟩, ?_⟩
          · intro i hi
            have h2 := mem_filter.mp (hJ hi)
            exact mem_filter.mpr ⟨h2.1, fun h => h2.2 (hHR h)⟩
          · rw [sub_self]; exact H.zero_mem
        have h2 := (hR _).mp hyx _ h1
        rwa [add_sub_cancel] at h2
    rw [hT] at hR hTP
    have hg := grow a R (V.filter (fun i => a i ∉ R)) (fun i hi => (mem_filter.mp hi).2)
      (fun g hg => (hR g).mpr hg)
    have hle : ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∉ R)))) + (Finset.univ.filter (· ∈ R))).card ≤ Nat.card P := by
      rw [← card_filter_mem P]
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, hTP x hx⟩
    have hpos : 0 < Nat.card R := Nat.card_pos
    refine ⟨by rw [mul_comm]; exact hg.trans hle, ?_⟩
    have h4 := (Nat.mul_le_mul_right (((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K))).card) hg).trans
      (hprod R (hKH.trans hHR))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc _ = Nat.card R * ((V.filter (fun i => a i ∉ R)).card + 1)
          * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (V.filter (fun i => a i ∈ R)))) + (Finset.univ.filter (· ∈ K))).card := by ring
      _ ≤ _ := h4

lemma arith_mid (n s c p : ℕ) (hs : 2 ≤ s) (h : c + p + 1 = n + s) (hc : c ≤ n)
    (h2 : s ≤ 2 * c) : n * (s + 2) ≤ 2 * ((p + 1) * (c + 1)) := by
  by_cases hcs : c ≤ s
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcs
    have hp : p + 1 = n + d := by omega
    rw [hp]
    have h3 : c + d + 2 ≤ 2 * (c + 1) := by omega
    calc n * (c + d + 2) ≤ n * (2 * (c + 1)) := Nat.mul_le_mul_left n h3
      _ ≤ 2 * ((n + d) * (c + 1)) := by nlinarith [Nat.zero_le (d * (c + 1))]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hcs)
    have hp : n = p + d + 2 := by omega
    subst hp
    have h4 : s ≤ p + 1 := by omega
    nlinarith [Nat.zero_le (p * d), Nat.zero_le (p * s), Nat.zero_le (d * s),
      Nat.mul_le_mul_left d h4, Nat.mul_le_mul_left p hs]

/-- Induction on `P`: the bound for all subgroups follows from the bound for spread ones. -/
lemma claim (a : ι → G) (K : AddSubgroup G) [Fintype ι] [DecidablePred (· ∈ K)]
    [∀ R : AddSubgroup G, DecidablePred (· ∈ R)] (n : ℕ)
    (hap : ∀ g, (∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) + (Finset.univ.filter (· ∈ K)), x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) + (Finset.univ.filter (· ∈ K))) → g ∈ K)
    (leaf : ∀ P : AddSubgroup G, K < P → ∀ s : ℕ, 2 ≤ s →
      (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)).card + 1 = n + s →
      (∀ H : AddSubgroup G, K ≤ H → H < P →
        (s ≤ 2 * (univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card ∨
          Nat.card P ≤ n * Nat.card H) →
        2 * Nat.card P * ((univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card + 1)
          < n * Nat.card H * (s + 2)) →
      n * Nat.card K * (s + 2)
        ≤ 2 * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card) :
    ∀ N : ℕ, ∀ P : AddSubgroup G, Nat.card P = N → K ≤ P → ∀ s : ℕ, 2 ≤ s →
      (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)).card + 1 = n + s →
      n * Nat.card K * (s + 2)
        ≤ 2 * ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P hPN hKP s hs hcP
  have hmin : ∀ R : AddSubgroup G,
      Nat.card K * ((univ.filter (fun i => a i ∈ R ∧ a i ∉ K)).card + 1)
        ≤ ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ R ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card := fun R =>
    grow a K _ (fun i hi => (mem_filter.mp hi).2.2) (ap_mono a K _ univ (subset_univ _) hap)
  have hfil : ∀ R : AddSubgroup G, R ≤ P →
      (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)).filter (fun i => a i ∈ R)
        = univ.filter (fun i => a i ∈ R ∧ a i ∉ K) := by
    intro R hR
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hR h.1, h.2⟩, h.1⟩⟩
  rcases eq_or_lt_of_le hKP with heq | hKP'
  · exfalso
    have : univ.filter (fun i => a i ∈ P ∧ a i ∉ K) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i _ h
      exact h.2 (heq ▸ h.1)
    rw [this, card_empty] at hcP
    omega
  by_cases hC : ∀ H : AddSubgroup G, K ≤ H → H < P →
        (s ≤ 2 * (univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card ∨
          Nat.card P ≤ n * Nat.card H) →
        2 * Nat.card P * ((univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card + 1)
          < n * Nat.card H * (s + 2)
  · exact leaf P hKP' s hs hcP hC
  push_neg at hC
  obtain ⟨H, hKH, hHP, hor, hbig⟩ := hC
  have hHpos : 0 < Nat.card H := Nat.card_pos
  rcases dichotomy a K H P hKH hHP.le (univ.filter (fun i => a i ∈ P ∧ a i ∉ K))
    (fun i hi => (mem_filter.mp hi).2.1) with h | ⟨R, hHR, hRP, hidx, h⟩
  · rw [hfil H hHP.le] at h
    refine Nat.le_of_mul_le_mul_right ?_ hHpos
    have h1 := Nat.mul_le_mul_left (Nat.card P) (hmin H)
    calc n * Nat.card K * (s + 2) * Nat.card H
        = Nat.card K * (n * Nat.card H * (s + 2)) := by ring
      _ ≤ Nat.card K * (2 * Nat.card P *
          ((univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card + 1)) := Nat.mul_le_mul_left _ hbig
      _ = 2 * (Nat.card P * (Nat.card K *
          ((univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card + 1))) := by ring
      _ ≤ 2 * (((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card * Nat.card H) :=
          Nat.mul_le_mul_left 2 (h1.trans h)
      _ = _ := by ring
  · have hsum := card_filter_add_card_filter_not (s := univ.filter (fun i => a i ∈ P ∧ a i ∉ K))
      (fun i => a i ∈ R)
    rw [hfil R hRP.le] at h hsum
    have hcHR : (univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card
        ≤ (univ.filter (fun i => a i ∈ R ∧ a i ∉ K)).card := by
      apply card_le_card
      intro i hi
      have h1 := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, hHR h1.1, h1.2⟩
    have hRcard : Nat.card R < N := by
      rw [← hPN, ← card_filter_mem R, ← card_filter_mem P]
      apply card_lt_card
      rw [ssubset_iff_of_subset (fun x hx => mem_filter.mpr
        ⟨mem_univ _, hRP.le (mem_filter.mp hx).2⟩)]
      obtain ⟨x, hxP, hxR⟩ := SetLike.exists_of_lt hRP
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxP⟩, fun hx => hxR (mem_filter.mp hx).2⟩
    have hHRc : Nat.card H ≤ Nat.card R := by
      rw [← card_filter_mem R, ← card_filter_mem H]
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, hHR (mem_filter.mp hx).2⟩
    have hminR := hmin R
    have ihR := ih (Nat.card R) hRcard R rfl (hKH.trans hHR)
    have hRpos : 0 < Nat.card R := Nat.card_pos
    generalize (univ.filter (fun i => a i ∈ H ∧ a i ∉ K)).card = cH at *
    generalize (univ.filter (fun i => a i ∈ R ∧ a i ∉ K)).card = cR at *
    generalize ((univ.filter (fun i => a i ∈ P ∧ a i ∉ K)).filter (fun i => a i ∉ R)).card = p at *
    generalize ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ R ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card = SR at *
    generalize ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card = SP at *
    generalize Nat.card K = m at *
    by_cases hR1 : n + 1 ≤ cR
    · obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le (show n ≤ cR + 1 by omega)
      have h1 := ihR s' (by omega) hs'
      have h2 : s = s' + p := by omega
      have h3 : s + 2 ≤ (p + 1) * (s' + 2) := by rw [h2]; nlinarith [Nat.zero_le (p * s')]
      calc n * m * (s + 2) ≤ n * m * ((p + 1) * (s' + 2)) := Nat.mul_le_mul_left _ h3
        _ = (p + 1) * (n * m * (s' + 2)) := by ring
        _ ≤ (p + 1) * (2 * SR) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((p + 1) * SR) := by ring
        _ ≤ 2 * SP := Nat.mul_le_mul_left 2 h
    · by_cases hR2 : s ≤ 2 * cR
      · have h1 := arith_mid n s cR p hs (by omega) (by omega) hR2
        calc n * m * (s + 2) = m * (n * (s + 2)) := by ring
          _ ≤ m * (2 * ((p + 1) * (cR + 1))) := Nat.mul_le_mul_left _ h1
          _ = 2 * ((p + 1) * (m * (cR + 1))) := by ring
          _ ≤ 2 * ((p + 1) * SR) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hminR)
          _ ≤ 2 * SP := Nat.mul_le_mul_left 2 h
      · exfalso
        have h1 : Nat.card P ≤ n * Nat.card H := by
          rcases hor with h1 | h1
          · omega
          · exact h1
        have h2 : (p + 1) * Nat.card R ≤ n * Nat.card R :=
          hidx.trans (h1.trans (Nat.mul_le_mul_left n hHRc))
        have h3 := Nat.le_of_mul_le_mul_right h2 hRpos
        omega

end Growth

/-- Spread sequences with a heavy subgroup: some proper subgroup of `P` holds at least `s / 2` of
the terms, but every such subgroup is too small for the coset count to give the bound. -/
def H1 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → 3 * Nat.card K < 2 * (t + 1) →
        ∀ P : AddSubgroup (ZMod n × ZMod n), K < P →
        ∀ s : ℕ, 2 ≤ s → Nat.card {i // a i ∈ P ∧ a i ∉ K} + 1 = n + s →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            (s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} ∨ Nat.card P ≤ n * Nat.card H) →
            2 * Nat.card P * (Nat.card {i // a i ∈ H ∧ a i ∉ K} + 1)
              < n * Nat.card H * (s + 2)) →
          (∃ H : AddSubgroup (ZMod n × ZMod n), K ≤ H ∧ H < P ∧
            s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K}) →
          n * Nat.card K * (s + 2) ≤ 2 * Nat.card {x // ∃ J : Finset (Fin (n - 1 + t)),
            (∀ i ∈ J, a i ∈ P ∧ a i ∉ K) ∧ x - ∑ i ∈ J, a i ∈ K}

/-- Light sequences: every proper subgroup of `P` holds fewer than `s / 2` of the terms. -/
def H2 : Prop :=
  ∀ n t : ℕ, 1 ≤ n → t ≤ n - 1 →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
      0 ∉ subseqSums a →
      ∀ K : AddSubgroup (ZMod n × ZMod n),
        (∀ g, g ∈ K ↔ ∀ x, x ∈ insert 0 (subseqSums a) ↔ x + g ∈ insert 0 (subseqSums a)) →
        K ≠ ⊥ → K ≠ ⊤ → 3 * Nat.card K < 2 * (t + 1) →
        ∀ P : AddSubgroup (ZMod n × ZMod n), K < P →
        ∀ s : ℕ, 2 ≤ s → Nat.card {i // a i ∈ P ∧ a i ∉ K} + 1 = n + s →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            (s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} ∨ Nat.card P ≤ n * Nat.card H) →
            2 * Nat.card P * (Nat.card {i // a i ∈ H ∧ a i ∉ K} + 1)
              < n * Nat.card H * (s + 2)) →
          (∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
            2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} < s) →
          n * Nat.card K * (s + 2) ≤ 2 * Nat.card {x // ∃ J : Finset (Fin (n - 1 + t)),
            (∀ i ∈ J, a i ∈ P ∧ a i ∉ K) ∧ x - ∑ i ∈ J, a i ∈ K}

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H3 := by
  intro h1 h2 n t hn ht a h0 K hK hbot htop hsmall q hq
  classical
  have : NeZero n := ⟨by omega⟩
  have hS0 : insert 0 (subseqSums a) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) := by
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
  have hK' := hK
  rw [hS0] at hK' hq
  -- `Σ₀` is its own periodic hull
  have hfull : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) + (Finset.univ.filter (· ∈ K)) = (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.mp hx
      exact ((hK' k).mp (mem_filter.mp hk).2 y).mp hy
    · intro hx
      exact (mem_hull _ K x).mpr ⟨x, hx, by rw [sub_self]; exact K.zero_mem⟩
  have hap : ∀ g, (∀ x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) + (Finset.univ.filter (· ∈ K)), x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ))) + (Finset.univ.filter (· ∈ K))) → g ∈ K := by
    rw [hfull]
    intro g hg
    obtain ⟨R, hR⟩ := exists_periods (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ)))
    have hgR : g ∈ R := (hR g).mpr hg
    refine (hK' g).mpr fun x => ⟨hg x, fun hx => ?_⟩
    have := (hR _).mp (R.neg_mem hgR) _ hx
    rwa [add_neg_cancel_right] at this
  have hcnt : ∀ P : AddSubgroup (ZMod n × ZMod n), Nat.card {i // a i ∈ P ∧ a i ∉ K}
      = (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)).card := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : ∀ P : AddSubgroup (ZMod n × ZMod n),
      Nat.card {x // ∃ J : Finset (Fin (n - 1 + t)),
        (∀ i ∈ J, a i ∈ P ∧ a i ∉ K) ∧ x - ∑ i ∈ J, a i ∈ K}
      = ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ P ∧ a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    rw [mem_hull]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨J, hJ, hx⟩
      exact ⟨_, (mem_allSums a _ _).mpr
        ⟨J, fun i hi => mem_filter.mpr ⟨mem_univ _, hJ i hi⟩, rfl⟩, hx⟩
    · rintro ⟨y, hy, hx⟩
      obtain ⟨J, hJ, rfl⟩ := (mem_allSums a _ _).mp hy
      exact ⟨J, fun i hi => (mem_filter.mp (hJ hi)).2, hx⟩
  have hclaim := claim a K n hap (by
    intro P hKP s hs hcP hC
    have hC' : ∀ H : AddSubgroup (ZMod n × ZMod n), K ≤ H → H < P →
        (s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K} ∨ Nat.card P ≤ n * Nat.card H) →
        2 * Nat.card P * (Nat.card {i // a i ∈ H ∧ a i ∉ K} + 1) < n * Nat.card H * (s + 2) := by
      intro H hKH hHP hor
      rw [hcnt] at hor ⊢
      exact hC H hKH hHP hor
    have hcP' : Nat.card {i // a i ∈ P ∧ a i ∉ K} + 1 = n + s := by rw [hcnt]; exact hcP
    rw [← hset P]
    by_cases hh : ∃ H : AddSubgroup (ZMod n × ZMod n), K ≤ H ∧ H < P ∧
        s ≤ 2 * Nat.card {i // a i ∈ H ∧ a i ∉ K}
    · exact h1 n t hn ht a h0 K hK hbot htop hsmall P hKP s hs hcP' hC' hh
    · push_neg at hh
      exact h2 n t hn ht a h0 K hK hbot htop hsmall P hKP s hs hcP' hC' hh)
    _ ⊤ rfl le_top
  -- at most `|K| - 1` terms lie in `K`
  have hTK : (univ.filter (fun i => a i ∈ K)).card + 1 ≤ Nat.card K := by
    have e1 := card_allSums_ge a hf (univ.filter (fun i => a i ∈ K))
    have e2 : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∈ K)))) ⊆ (Finset.univ.filter (· ∈ K)) := fun x hx => mem_filter.mpr
      ⟨mem_univ _, sums_mem a K _ (fun i hi => (mem_filter.mp hi).2) x hx⟩
    have e3 := card_le_card e2
    rw [card_filter_mem] at e3
    omega
  have hTU := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - 1 + t))))
    (fun i => a i ∈ K)
  rw [card_univ, Fintype.card_fin] at hTU
  have hU : univ.filter (fun i => a i ∈ (⊤ : AddSubgroup (ZMod n × ZMod n)) ∧ a i ∉ K)
      = univ.filter (fun i => a i ∉ K) := by
    ext i
    simp
  rw [hU] at hclaim
  have hm2 : 2 ≤ Nat.card K := by
    have h3 : Nat.card K ≠ 1 := fun h => hbot (AddSubgroup.card_eq_one.mp h)
    have h4 : 0 < Nat.card K := Nat.card_pos
    omega
  have hsub : ((Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ.filter (fun i => a i ∉ K)))) + (Finset.univ.filter (· ∈ K))).card ≤ Nat.card K * q := by
    rw [← hq, ← hfull]
    apply card_le_card
    apply add_subset_add_right
    exact image_subset_image (powerset_mono.mpr (subset_univ _))
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le
    (show n ≤ (univ.filter (fun i => a i ∉ K)).card + 1 by omega)
  have h5 := (hclaim s (by omega) hs).trans (Nat.mul_le_mul_left 2 hsub)
  have h6 : t + 1 ≤ Nat.card K + s := by omega
  generalize Nat.card K = m at *
  generalize m * q = Q at *
  -- `2 (t + 1) ≤ m (s + 2)`
  have h7 : 2 * (t + 1) ≤ m * (s + 2) := by
    have h8 : m * s + 2 * m ≥ 2 * (m + s) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm2
      nlinarith [Nat.zero_le (m' * s)]
    nlinarith
  have h9 : 2 * (n * (t + 1)) ≤ 2 * Q := by
    calc 2 * (n * (t + 1)) = n * (2 * (t + 1)) := by ring
      _ ≤ n * (m * (s + 2)) := Nat.mul_le_mul_left n h7
      _ = n * m * (s + 2) := by ring
      _ ≤ 2 * Q := h5
  omega

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1_H3_R1
