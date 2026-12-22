import OMAReductions.R_mo_491212_R1
import Mathlib

/-!
# Proof of mo-491212.R1.H1: Asymptotic 3-layer rigidity

We prove that almost all pairs `(L, S)` with `L : Fin n → Fin 3` and `S ⊆ optionalPairs L`
produce distinct relations under `relationFromLayers L S`, so the image cardinality divided
by `normalizer n` tends to `1`.

A pair `(L, S)` is called rigid if every vertex in layer 0 has an edge in `S` to layer 1,
every vertex in layer 2 has an edge in `S` from layer 1, and every vertex in layer 1 has
both an incoming edge from layer 0 and an outgoing edge to layer 2. On rigid pairs, each
vertex's layer is uniquely determined by whether it is minimal or maximal in
`relationFromLayers L S`, and `S` is uniquely recovered from `relationFromLayers L S` on
`optionalPairs L`. Thus `relationFromLayers` is injective on rigid pairs.

We bound the fraction of non-rigid pairs by splitting into three regimes:
1. Imbalanced middle layer (`b < n / 4` or `n - b < n / 4`): bounded by `(1 / 2) ^ n`.
2. Imbalanced outer layers (`a ≤ (n - b) / 4` or `c ≤ (n - b) / 4`): bounded by
   `2 * (8 / 9) ^ (n / 4)` via a fourth-power binomial tail estimate.
3. Balanced layers with a non-rigid vertex: bounded by `2 * n * (1 / 2) ^ (n / 16)`
   by a union bound over the `n` vertices.
-/

namespace OMA.Proof_mo_491212_R1_H1

open Filter OMA.S_mo_491212 OMA.R_mo_491212_R1
open scoped BigOperators

private def layerA {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 0

private def layerB {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 1

private def layerC {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 2

private lemma layer_card_sum {n : ℕ} (L : Layering n) :
    (layerA L).card + (layerB L).card + (layerC L).card = n := by
  have hu : layerA L ∪ layerB L ∪ layerC L = Finset.univ := by
    ext x
    simp only [layerA, layerB, layerC, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hx := (L x).isLt
    have h012 : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · left; left; exact Fin.ext h0
    · left; right; exact Fin.ext h1
    · right; exact Fin.ext h2
  have hAB : Disjoint (layerA L) (layerB L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layerA, layerB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  have hABC : Disjoint (layerA L ∪ layerB L) (layerC L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layerA, layerB, layerC, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h0 | h1
    · exact absurd (h0.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma optionalPairs_card_eq {n : ℕ} (L : Layering n) :
    (optionalPairs L).card = (layerB L).card * (n - (layerB L).card) := by
  have hopt : optionalPairs L = layerA L ×ˢ layerB L ∪ layerB L ×ˢ layerC L := by
    ext ⟨x, y⟩
    simp only [optionalPairs, layerA, layerB, layerC, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_product]
    constructor
    · intro h
      have hx := (L x).isLt
      have hy := (L y).isLt
      have h01 : (L x).val = 0 ∨ (L x).val = 1 := by omega
      rcases h01 with hx0 | hx1
      · left; exact ⟨Fin.ext hx0, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext hx1, Fin.ext (by omega)⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy]
  have hdisj : Disjoint (layerA L ×ˢ layerB L) (layerB L ×ˢ layerC L) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [layerA, layerB, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  have hsum := layer_card_sum L
  have hAC : (layerA L).card + (layerC L).card = n - (layerB L).card := by omega
  rw [hopt, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  calc
    (layerA L).card * (layerB L).card + (layerB L).card * (layerC L).card
        = (layerB L).card * ((layerA L).card + (layerC L).card) := by ring
    _ = (layerB L).card * (n - (layerB L).card) := by rw [hAC]

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card h
  omega

private lemma layering_eq_of_layerA_layerB {n : ℕ} {L1 L2 : Layering n}
    (hA : layerA L1 = layerA L2) (hB : layerB L1 = layerB L2) : L1 = L2 := by
  funext x
  have hxA : L1 x = 0 ↔ L2 x = 0 := by
    have h := Finset.ext_iff.mp hA x
    simpa [layerA] using h
  have hxB : L1 x = 1 ↔ L2 x = 1 := by
    have h := Finset.ext_iff.mp hB x
    simpa [layerB] using h
  by_cases h0 : L1 x = 0
  · rw [h0, hxA.mp h0]
  · by_cases h1 : L1 x = 1
    · rw [h1, hxB.mp h1]
    · have h0' : L2 x ≠ 0 := fun h => h0 (hxA.mpr h)
      have h1' : L2 x ≠ 1 := fun h => h1 (hxB.mpr h)
      have hlt1 := (L1 x).isLt
      have hlt2 := (L2 x).isLt
      have hv10 : (L1 x).val ≠ 0 := fun hv => h0 (Fin.ext hv)
      have hv11 : (L1 x).val ≠ 1 := fun hv => h1 (Fin.ext hv)
      have hv20 : (L2 x).val ≠ 0 := fun hv => h0' (Fin.ext hv)
      have hv21 : (L2 x).val ≠ 1 := fun hv => h1' (Fin.ext hv)
      exact Fin.ext (by omega)

private lemma card_fiber_layerB {n : ℕ} (M : Finset (Fin n)) :
    (Finset.univ.filter fun L : Layering n => layerB L = M).card = 2 ^ (n - M.card) := by
  classical
  have hbij : (Finset.univ.filter fun L : Layering n => layerB L = M).card =
      (Finset.univ \ M).powerset.card := by
    refine Finset.card_bij (fun L _ => layerA L) ?_ ?_ ?_
    · intro L hL
      have hLM : layerB L = M := (Finset.mem_filter.mp hL).2
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, ?_⟩
      intro hxM
      rw [← hLM] at hxM
      simp only [layerA, layerB, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxM
      exact absurd (hx.symm.trans hxM) (by decide)
    · intro L1 hL1 L2 hL2 heq
      have hB1 : layerB L1 = M := (Finset.mem_filter.mp hL1).2
      have hB2 : layerB L2 = M := (Finset.mem_filter.mp hL2).2
      exact layering_eq_of_layerA_layerB heq (hB1.trans hB2.symm)
    · intro A hA
      have hsub : A ⊆ Finset.univ \ M := Finset.mem_powerset.mp hA
      let L : Layering n := fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2
      have hLB : layerB L = M := by
        ext x
        simp only [layerB, L, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · simp [hxM]
        · simp only [if_neg hxM]
          by_cases hxA : x ∈ A <;> simp [hxA, hxM]
      have hLA : layerA L = A := by
        ext x
        simp only [layerA, L, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · simp only [if_pos hxM]
          constructor
          · intro h; exact absurd h (by decide)
          · intro hxA; exact absurd hxM (Finset.mem_sdiff.mp (hsub hxA)).2
        · simp only [if_neg hxM]
          by_cases hxA : x ∈ A <;> simp [hxA]
      exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ L, hLB⟩, hLA⟩
  rw [hbij, Finset.card_powerset, card_sdiff_eq (Finset.subset_univ M),
    Finset.card_univ, Fintype.card_fin]

private lemma sum_by_middle_eq_normalizer (n : ℕ) :
    (∑ M : Finset (Fin n), 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) = normalizer n := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun M : Finset (Fin n) => M.card)
    (t := Finset.range (n + 1))
    (fun M _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using M.card_le_univ)))]
  unfold normalizer
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = b),
        2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
      (Finset.univ.filter (fun M : Finset (Fin n) => M.card = b)).card *
        (2 ^ (n - b) * 2 ^ (b * (n - b))) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.mp hM).2]
  rw [hconst, ← mul_assoc]
  congr 1
  congr 1
  have hpc : Finset.univ.filter (fun M : Finset (Fin n) => M.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
    ext M
    simp [Finset.mem_powersetCard]
  rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_powerset_eq_normalizer (n : ℕ) :
    (∑ L : Layering n, ((optionalPairs L).powerset).card) = normalizer n := by
  classical
  have h1 : ∀ L : Layering n,
      ((optionalPairs L).powerset).card = 2 ^ ((layerB L).card * (n - (layerB L).card)) := by
    intro L
    rw [Finset.card_powerset, optionalPairs_card_eq]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun L : Layering n => layerB L)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← sum_by_middle_eq_normalizer n]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hconst :
      (∑ L ∈ Finset.univ.filter (fun L : Layering n => layerB L = M),
        2 ^ ((layerB L).card * (n - (layerB L).card))) =
      (Finset.univ.filter (fun L : Layering n => layerB L = M)).card *
        2 ^ (M.card * (n - M.card)) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [(Finset.mem_filter.mp hL).2]
  rw [hconst, card_fiber_layerB]

private lemma normalizer_pos_local (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < n.choose 0 * 2 ^ (n - 0) * 2 ^ (0 * (n - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, pow_zero, one_mul, mul_one]
    positivity
  omega

private lemma pow_half_le_normalizer (n : ℕ) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ normalizer n := by
  unfold normalizer
  have hm : n / 2 ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n 2))
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) hm
  have hch : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have hp : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_pow _ _ (by omega)
  have hmul : 1 ≤ n.choose (n / 2) * 2 ^ (n - n / 2) := Nat.mul_pos hch hp
  calc
    2 ^ ((n / 2) * (n - n / 2))
        = 1 * 2 ^ ((n / 2) * (n - n / 2)) := (one_mul _).symm
    _ ≤ n.choose (n / 2) * 2 ^ (n - n / 2) * 2 ^ ((n / 2) * (n - n / 2)) :=
        Nat.mul_le_mul_right _ hmul
    _ ≤ _ := hle

private def IsRigid {n : ℕ} (L : Layering n) (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ x : Fin n, L x = 0 → ∃ y : Fin n, L y = 1 ∧ (x, y) ∈ S) ∧
  (∀ x : Fin n, L x = 2 → ∃ y : Fin n, L y = 1 ∧ (y, x) ∈ S) ∧
  (∀ x : Fin n, L x = 1 →
    (∃ a : Fin n, L a = 0 ∧ (a, x) ∈ S) ∧
    (∃ c : Fin n, L c = 2 ∧ (x, c) ∈ S))

private noncomputable def badCount {n : ℕ} (L : Layering n) : ℕ := by
  classical
  exact ((optionalPairs L).powerset.filter fun S => ¬ IsRigid L S).card

private lemma relationFromLayers_strict {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) {x y : Fin n}
    (hR : relationFromLayers L S x y = true) (hne : x ≠ y) :
    (L x).val < (L y).val := by
  simp only [relationFromLayers, decide_eq_true_eq] at hR
  rcases hR with rfl | ⟨hx0, hy2⟩ | hxyS
  · exact absurd rfl hne
  · omega
  · have hmem := (Finset.mem_filter.mp (hS hxyS)).2
    dsimp only at hmem
    omega

private lemma rigid_hasIn_hasOut {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hR : IsRigid L S) (x : Fin n) :
    (L x = 0 → (∀ u : Fin n, u ≠ x → relationFromLayers L S u x ≠ true) ∧
      (∃ w : Fin n, w ≠ x ∧ relationFromLayers L S x w = true)) ∧
    (L x = 1 → (∃ u : Fin n, u ≠ x ∧ relationFromLayers L S u x = true) ∧
      (∃ w : Fin n, w ≠ x ∧ relationFromLayers L S x w = true)) ∧
    (L x = 2 → (∃ u : Fin n, u ≠ x ∧ relationFromLayers L S u x = true) ∧
      (∀ w : Fin n, w ≠ x → relationFromLayers L S x w ≠ true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx0
    refine ⟨?_, ?_⟩
    · intro u hne hux
      have hlt := relationFromLayers_strict hS hux hne
      rw [hx0] at hlt
      exact absurd hlt (by simp)
    · obtain ⟨y, hy1, hxy⟩ := hR.1 x hx0
      refine ⟨y, ?_, ?_⟩
      · intro h; subst h; rw [hx0] at hy1; exact absurd hy1 (by decide)
      · simp [relationFromLayers, hxy]
  · intro hx1
    obtain ⟨⟨a, ha0, hax⟩, ⟨c, hc2, hxc⟩⟩ := hR.2.2 x hx1
    refine ⟨⟨a, ?_, ?_⟩, ⟨c, ?_, ?_⟩⟩
    · intro h; subst h; rw [hx1] at ha0; exact absurd ha0 (by decide)
    · simp [relationFromLayers, hax]
    · intro h; subst h; rw [hx1] at hc2; exact absurd hc2 (by decide)
    · simp [relationFromLayers, hxc]
  · intro hx2
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy1, hyx⟩ := hR.2.1 x hx2
      refine ⟨y, ?_, ?_⟩
      · intro h; subst h; rw [hx2] at hy1; exact absurd hy1 (by decide)
      · simp [relationFromLayers, hyx]
    · intro w hne hxw
      have hlt := relationFromLayers_strict hS hxw hne.symm
      have hwlt := (L w).isLt
      rw [hx2] at hlt
      simp only [Fin.val_two] at hlt
      omega

private lemma rigid_layering_eq {n : ℕ} {L L' : Layering n}
    {S S' : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hS' : S' ⊆ optionalPairs L')
    (hR : IsRigid L S) (hR' : IsRigid L' S')
    (heq : relationFromLayers L S = relationFromLayers L' S') :
    L = L' := by
  funext x
  have h1 := rigid_hasIn_hasOut hS hR x
  have h2 := rigid_hasIn_hasOut hS' hR' x
  rw [heq] at h1
  have hLx : L x = 0 ∨ L x = 1 ∨ L x = 2 := by
    have hlt := (L x).isLt
    have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
    rcases this with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have hL'x : L' x = 0 ∨ L' x = 1 ∨ L' x = 2 := by
    have hlt := (L' x).isLt
    have : (L' x).val = 0 ∨ (L' x).val = 1 ∨ (L' x).val = 2 := by omega
    rcases this with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  rcases hLx with hx0 | hx1 | hx2 <;> rcases hL'x with hx0' | hx1' | hx2'
  · rw [hx0, hx0']
  · exfalso
    obtain ⟨u, hne, hu⟩ := (h2.2.1 hx1').1
    exact (h1.1 hx0).1 u hne hu
  · exfalso
    obtain ⟨u, hne, hu⟩ := (h2.2.2 hx2').1
    exact (h1.1 hx0).1 u hne hu
  · exfalso
    obtain ⟨u, hne, hu⟩ := (h1.2.1 hx1).1
    exact (h2.1 hx0').1 u hne hu
  · rw [hx1, hx1']
  · exfalso
    obtain ⟨w, hne, hw⟩ := (h1.2.1 hx1).2
    exact (h2.2.2 hx2').2 w hne hw
  · exfalso
    obtain ⟨u, hne, hu⟩ := (h1.2.2 hx2).1
    exact (h2.1 hx0').1 u hne hu
  · exfalso
    obtain ⟨w, hne, hw⟩ := (h2.2.1 hx1').2
    exact (h1.2.2 hx2).2 w hne hw
  · rw [hx2, hx2']

private lemma relationFromLayers_mem_iff {n : ℕ} {L : Layering n}
    {S : Finset (Fin n × Fin n)} {x y : Fin n}
    (hopt : (x, y) ∈ optionalPairs L) :
    relationFromLayers L S x y = true ↔ (x, y) ∈ S := by
  have hstep : (L x).val + 1 = (L y).val := (Finset.mem_filter.mp hopt).2
  simp only [relationFromLayers, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨hx0, hy2⟩ | hmem)
    · omega
    · omega
    · exact hmem
  · intro hmem
    right; right; exact hmem

private lemma rigid_pair_eq {n : ℕ} {L L' : Layering n}
    {S S' : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hS' : S' ⊆ optionalPairs L')
    (hR : IsRigid L S) (hR' : IsRigid L' S')
    (heq : relationFromLayers L S = relationFromLayers L' S') :
    L = L' ∧ S = S' := by
  have hL : L = L' := rigid_layering_eq hS hS' hR hR' heq
  subst hL
  refine ⟨rfl, ?_⟩
  ext ⟨x, y⟩
  constructor
  · intro hmem
    have hopt : (x, y) ∈ optionalPairs L := hS hmem
    have ht : relationFromLayers L S x y = true :=
      (relationFromLayers_mem_iff hopt).mpr hmem
    rw [heq] at ht
    exact (relationFromLayers_mem_iff hopt).mp ht
  · intro hmem
    have hopt : (x, y) ∈ optionalPairs L := hS' hmem
    have ht : relationFromLayers L S' x y = true :=
      (relationFromLayers_mem_iff hopt).mpr hmem
    rw [← heq] at ht
    exact (relationFromLayers_mem_iff hopt).mp ht

private lemma sum_three_pow_sub_card {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ A ∈ U.powerset, 3 ^ (U.card - A.card)) = 4 ^ U.card := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun A : Finset α => A.card)
    (t := Finset.range (U.card + 1))
    (fun A hA => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA))))]
  have hterm : ∀ k ∈ Finset.range (U.card + 1),
      (∑ A ∈ U.powerset.filter (fun A => A.card = k), 3 ^ (U.card - A.card)) =
      1 ^ k * 3 ^ (U.card - k) * U.card.choose k := by
    intro k _
    have hconst :
        (∑ A ∈ U.powerset.filter (fun A => A.card = k), 3 ^ (U.card - A.card)) =
        (U.powerset.filter (fun A => A.card = k)).card * 3 ^ (U.card - k) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [(Finset.mem_filter.mp hA).2]
    rw [hconst]
    have hpc : U.powerset.filter (fun A => A.card = k) = Finset.powersetCard k U := by
      ext A
      simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hpc, Finset.card_powersetCard, one_pow, one_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hbin : (1 + 3 : ℕ) ^ U.card =
      ∑ m ∈ Finset.range (U.card + 1), 1 ^ m * 3 ^ (U.card - m) * U.card.choose m := by
    simpa using add_pow (1 : ℕ) 3 U.card
  rw [← hbin]

private lemma card_powerset_small_le {α : Type*} [DecidableEq α] (U : Finset α) :
    ((U.powerset.filter fun A => A.card ≤ U.card / 4).card : ℝ) ≤
      (8 / 9 : ℝ) ^ U.card * (2 : ℝ) ^ U.card := by
  let r := U.card
  let F := U.powerset.filter fun A => A.card ≤ r / 4
  have hnat : F.card * 3 ^ (r - r / 4) ≤ 4 ^ r := by
    calc
      F.card * 3 ^ (r - r / 4)
          = ∑ _A ∈ F, 3 ^ (r - r / 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ F, 3 ^ (r - A.card) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hle : A.card ≤ r / 4 := (Finset.mem_filter.mp hA).2
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ∑ A ∈ U.powerset, 3 ^ (r - A.card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 4 ^ r := sum_three_pow_sub_card U
  have hreal : (F.card : ℝ) * (3 : ℝ) ^ (r - r / 4) ≤ (4 : ℝ) ^ r := by
    exact_mod_cast hnat
  have hpow4 : ((F.card : ℝ) * (3 : ℝ) ^ (r - r / 4)) ^ 4 ≤ ((4 : ℝ) ^ r) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hreal 4
  have h3le : (27 : ℝ) ^ r ≤ ((3 : ℝ) ^ (r - r / 4)) ^ 4 := by
    rw [← pow_mul]
    have h27 : (27 : ℝ) ^ r = (3 : ℝ) ^ (3 * r) := by
      rw [pow_mul]
      norm_num
    rw [h27]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hleft : (F.card : ℝ) ^ 4 * (27 : ℝ) ^ r ≤ (16 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 4 := by
    calc
      (F.card : ℝ) ^ 4 * (27 : ℝ) ^ r
          ≤ (F.card : ℝ) ^ 4 * ((3 : ℝ) ^ (r - r / 4)) ^ 4 :=
            mul_le_mul_of_nonneg_left h3le (by positivity)
      _ = ((F.card : ℝ) * (3 : ℝ) ^ (r - r / 4)) ^ 4 := (mul_pow _ _ 4).symm
      _ ≤ ((4 : ℝ) ^ r) ^ 4 := hpow4
      _ = (16 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 4 := by
          rw [← pow_mul, ← pow_mul]
          have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
          have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [h4, h16, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
  have hfrac : (16 : ℝ) ^ r ≤ ((8 / 9 : ℝ) ^ r) ^ 4 * (27 : ℝ) ^ r := by
    rw [← pow_mul, mul_comm r 4, pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ r
    norm_num
  have h4le : (F.card : ℝ) ^ 4 ≤ ((8 / 9 : ℝ) ^ r * (2 : ℝ) ^ r) ^ 4 := by
    have h27pos : (0 : ℝ) < (27 : ℝ) ^ r := by positivity
    rw [mul_pow]
    have hmul : (F.card : ℝ) ^ 4 * (27 : ℝ) ^ r ≤
        (((8 / 9 : ℝ) ^ r) ^ 4 * ((2 : ℝ) ^ r) ^ 4) * (27 : ℝ) ^ r := by
      calc
        (F.card : ℝ) ^ 4 * (27 : ℝ) ^ r
            ≤ (16 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ 4 := hleft
        _ ≤ (((8 / 9 : ℝ) ^ r) ^ 4 * (27 : ℝ) ^ r) * ((2 : ℝ) ^ r) ^ 4 :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (((8 / 9 : ℝ) ^ r) ^ 4 * ((2 : ℝ) ^ r) ^ 4) * (27 : ℝ) ^ r := by ring
    exact le_of_mul_le_mul_right hmul h27pos
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4le

private lemma card_powerset_large_le {α : Type*} [DecidableEq α] (U : Finset α) :
    ((U.powerset.filter fun A => U.card - A.card ≤ U.card / 4).card : ℝ) ≤
      (8 / 9 : ℝ) ^ U.card * (2 : ℝ) ^ U.card := by
  have heq : (U.powerset.filter fun A => U.card - A.card ≤ U.card / 4).card =
      (U.powerset.filter fun A => A.card ≤ U.card / 4).card := by
    refine Finset.card_bij (fun A _ => U \ A) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [card_sdiff_eq hA.1]
      exact hA.2
    · intro A1 hA1 A2 hA2 h
      have h1 : A1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA1).1
      have h2 : A2 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA2).1
      have := congrArg (fun B => U \ B) h
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro B hB
      rw [Finset.mem_filter, Finset.mem_powerset] at hB
      refine ⟨U \ B, ?_, Finset.sdiff_sdiff_eq_self hB.1⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [card_sdiff_eq hB.1]
      have hle : B.card ≤ U.card := Finset.card_le_card hB.1
      omega
  rw [heq]
  exact card_powerset_small_le U

private lemma card_powerset_disjoint_le {α : Type*} [DecidableEq α]
    (E D : Finset α) (hDE : D ⊆ E) (k : ℕ) (hk : k ≤ D.card) :
    ((E.powerset.filter fun S => Disjoint S D).card : ℝ) ≤
      (1 / 2 : ℝ) ^ k * (2 ^ E.card : ℝ) := by
  have hfilt : E.powerset.filter (fun S => Disjoint S D) = (E \ D).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hfilt, Finset.card_powerset, card_sdiff_eq hDE]
  have hDle : D.card ≤ E.card := Finset.card_le_card hDE
  have hnat : 2 ^ (E.card - D.card) * 2 ^ k ≤ 2 ^ E.card := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hreal : ((2 ^ (E.card - D.card) : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (2 ^ E.card : ℝ) := by
    exact_mod_cast hnat
  have hpow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc
    ((2 ^ (E.card - D.card) : ℕ) : ℝ)
        = ((2 ^ (E.card - D.card) : ℕ) : ℝ) * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hpow, mul_one]
    _ ≤ (2 ^ E.card : ℝ) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (2 ^ E.card : ℝ) := mul_comm _ _

private lemma imbalance_exponent_gap {n b : ℕ} (hn : 64 ≤ n) (hbn : b ≤ n)
    (himb : b < n / 4 ∨ n - b < n / 4) :
    b * (n - b) + 3 * n ≤ (n / 2) * (n - n / 2) := by
  set m := n / 2
  have hm1 : 2 * m ≤ n := by omega
  have hm2 : n ≤ 2 * m + 1 := by omega
  have hmn : m ≤ n := Nat.div_le_self n 2
  zify [hbn, hmn] at hm1 hm2 ⊢
  have hsq : (2 * (n : ℤ) - 4 * (b : ℤ)) ^ 2 ≥ (n : ℤ) ^ 2 := by
    rcases himb with h1 | h2
    · have hb4 : 4 * (b : ℤ) ≤ (n : ℤ) := by omega
      nlinarith
    · have hb4 : 4 * ((n : ℤ) - (b : ℤ)) ≤ (n : ℤ) := by omega
      nlinarith
  have hm_id : 16 * ((m : ℤ) * ((n : ℤ) - (m : ℤ))) =
      4 * (n : ℤ) ^ 2 - 4 * ((n : ℤ) - 2 * (m : ℤ)) ^ 2 := by ring
  have hb_id : 16 * ((b : ℤ) * ((n : ℤ) - (b : ℤ))) =
      4 * (n : ℤ) ^ 2 - (2 * (n : ℤ) - 4 * (b : ℤ)) ^ 2 := by ring
  have hm_rem : ((n : ℤ) - 2 * (m : ℤ)) ^ 2 ≤ 1 := by nlinarith
  have hn64 : (64 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  nlinarith

private lemma badCount_balanced_le {n : ℕ} (L : Layering n)
    (ha : n / 16 ≤ (layerA L).card)
    (hb : n / 16 ≤ (layerB L).card)
    (hc : n / 16 ≤ (layerC L).card) :
    (badCount L : ℝ) ≤
      2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (((optionalPairs L).powerset).card : ℝ) := by
  classical
  unfold badCount
  let E := optionalPairs L
  let failAt (x : Fin n) (S : Finset (Fin n × Fin n)) : Prop :=
    (L x = 0 ∧ ∀ y : Fin n, L y = 1 → (x, y) ∉ S) ∨
    (L x = 2 ∧ ∀ y : Fin n, L y = 1 → (y, x) ∉ S) ∨
    (L x = 1 ∧ ((∀ a : Fin n, L a = 0 → (a, x) ∉ S) ∨
                (∀ c : Fin n, L c = 2 → (x, c) ∉ S)))
  have hsub : E.powerset.filter (fun S => ¬ IsRigid L S) ⊆
      Finset.univ.biUnion (fun x : Fin n => E.powerset.filter (failAt x)) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply hS.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0
      by_contra hnone
      push Not at hnone
      have hmem := hno x (Finset.mem_univ x)
      rw [Finset.mem_filter] at hmem
      exact hmem ⟨hS.1, Or.inl ⟨hx0, hnone⟩⟩
    · intro x hx2
      by_contra hnone
      push Not at hnone
      have hmem := hno x (Finset.mem_univ x)
      rw [Finset.mem_filter] at hmem
      exact hmem ⟨hS.1, Or.inr (Or.inl ⟨hx2, hnone⟩)⟩
    · intro x hx1
      constructor
      · by_contra hnone
        push Not at hnone
        have hmem := hno x (Finset.mem_univ x)
        rw [Finset.mem_filter] at hmem
        exact hmem ⟨hS.1, Or.inr (Or.inr ⟨hx1, Or.inl hnone⟩)⟩
      · by_contra hnone
        push Not at hnone
        have hmem := hno x (Finset.mem_univ x)
        rw [Finset.mem_filter] at hmem
        exact hmem ⟨hS.1, Or.inr (Or.inr ⟨hx1, Or.inr hnone⟩)⟩
  have hper : ∀ x : Fin n,
      ((E.powerset.filter (failAt x)).card : ℝ) ≤
        2 * (1 / 2 : ℝ) ^ (n / 16) * (2 ^ E.card : ℝ) := by
    intro x
    have hLx : L x = 0 ∨ L x = 1 ∨ L x = 2 := by
      have hlt := (L x).isLt
      have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
      rcases this with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    rcases hLx with hx0 | hx1 | hx2
    · let D := (layerB L).image fun y => (x, y)
      have hDE : D ⊆ E := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
        have hy1 : L y = 1 := (Finset.mem_filter.mp hy).2
        simp only [E, optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, hx0, hy1]
        decide
      have hDcard : D.card = (layerB L).card :=
        Finset.card_image_of_injective _ fun y1 y2 h => (Prod.mk.inj h).2
      have hsubD : E.powerset.filter (failAt x) ⊆ E.powerset.filter (fun S => Disjoint S D) := by
        intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨hS.1, ?_⟩
        rw [Finset.disjoint_right]
        intro p hpD hpS
        rcases Finset.mem_image.mp hpD with ⟨y, hy, rfl⟩
        have hy1 : L y = 1 := (Finset.mem_filter.mp hy).2
        rcases hS.2 with ⟨_, hall⟩ | ⟨h02, _⟩ | ⟨h01, _⟩
        · exact hall y hy1 hpS
        · exact absurd (hx0.symm.trans h02) (by decide)
        · exact absurd (hx0.symm.trans h01) (by decide)
      have h1 : ((E.powerset.filter (failAt x)).card : ℝ) ≤
          ((E.powerset.filter (fun S => Disjoint S D)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubD
      have h2 := card_powerset_disjoint_le E D hDE (n / 16) (by rw [hDcard]; exact hb)
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 16) * (2 ^ E.card : ℝ) by positivity]
    · let D1 := (layerA L).image fun a => (a, x)
      let D2 := (layerC L).image fun c => (x, c)
      have hD1E : D1 ⊆ E := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have ha0 : L a = 0 := (Finset.mem_filter.mp ha).2
        simp only [E, optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, ha0, hx1]
        decide
      have hD2E : D2 ⊆ E := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
        have hc2 : L c = 2 := (Finset.mem_filter.mp hc).2
        simp only [E, optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, hx1, hc2]
        decide
      have hD1card : D1.card = (layerA L).card :=
        Finset.card_image_of_injective _ fun a1 a2 h => (Prod.mk.inj h).1
      have hD2card : D2.card = (layerC L).card :=
        Finset.card_image_of_injective _ fun c1 c2 h => (Prod.mk.inj h).2
      have hsub12 : E.powerset.filter (failAt x) ⊆
          E.powerset.filter (fun S => Disjoint S D1) ∪
          E.powerset.filter (fun S => Disjoint S D2) := by
        intro S hS
        rw [Finset.mem_filter] at hS
        rw [Finset.mem_union]
        rcases hS.2 with ⟨h10, _⟩ | ⟨h12, _⟩ | ⟨_, hleft | hright⟩
        · exact absurd (hx1.symm.trans h10) (by decide)
        · exact absurd (hx1.symm.trans h12) (by decide)
        · left
          rw [Finset.mem_filter]
          refine ⟨hS.1, Finset.disjoint_right.mpr fun p hpD hpS => ?_⟩
          rcases Finset.mem_image.mp hpD with ⟨a, ha, rfl⟩
          exact hleft a (Finset.mem_filter.mp ha).2 hpS
        · right
          rw [Finset.mem_filter]
          refine ⟨hS.1, Finset.disjoint_right.mpr fun p hpD hpS => ?_⟩
          rcases Finset.mem_image.mp hpD with ⟨c, hc, rfl⟩
          exact hright c (Finset.mem_filter.mp hc).2 hpS
      have hcard_le : (E.powerset.filter (failAt x)).card ≤
          (E.powerset.filter (fun S => Disjoint S D1)).card +
          (E.powerset.filter (fun S => Disjoint S D2)).card :=
        (Finset.card_le_card hsub12).trans (Finset.card_union_le _ _)
      have hreal : ((E.powerset.filter (failAt x)).card : ℝ) ≤
          ((E.powerset.filter (fun S => Disjoint S D1)).card : ℝ) +
          ((E.powerset.filter (fun S => Disjoint S D2)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hb1 := card_powerset_disjoint_le E D1 hD1E (n / 16) (by rw [hD1card]; exact ha)
      have hb2 := card_powerset_disjoint_le E D2 hD2E (n / 16) (by rw [hD2card]; exact hc)
      linarith
    · let D := (layerB L).image fun y => (y, x)
      have hDE : D ⊆ E := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
        have hy1 : L y = 1 := (Finset.mem_filter.mp hy).2
        simp only [E, optionalPairs, Finset.mem_filter, Finset.mem_univ, true_and, hy1, hx2]
        decide
      have hDcard : D.card = (layerB L).card :=
        Finset.card_image_of_injective _ fun y1 y2 h => (Prod.mk.inj h).1
      have hsubD : E.powerset.filter (failAt x) ⊆ E.powerset.filter (fun S => Disjoint S D) := by
        intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨hS.1, ?_⟩
        rw [Finset.disjoint_right]
        intro p hpD hpS
        rcases Finset.mem_image.mp hpD with ⟨y, hy, rfl⟩
        have hy1 : L y = 1 := (Finset.mem_filter.mp hy).2
        rcases hS.2 with ⟨h20, _⟩ | ⟨_, hall⟩ | ⟨h21, _⟩
        · exact absurd (hx2.symm.trans h20) (by decide)
        · exact hall y hy1 hpS
        · exact absurd (hx2.symm.trans h21) (by decide)
      have h1 : ((E.powerset.filter (failAt x)).card : ℝ) ≤
          ((E.powerset.filter (fun S => Disjoint S D)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubD
      have h2 := card_powerset_disjoint_le E D hDE (n / 16) (by rw [hDcard]; exact hb)
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 16) * (2 ^ E.card : ℝ) by positivity]
  have hbi : (E.powerset.filter fun S => ¬ IsRigid L S).card ≤
      ∑ x : Fin n, (E.powerset.filter (failAt x)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : ((E.powerset.filter fun S => ¬ IsRigid L S).card : ℝ) ≤
      ∑ x : Fin n, ((E.powerset.filter (failAt x)).card : ℝ) := by
    exact_mod_cast hbi
  calc
    ((E.powerset.filter fun S => ¬ IsRigid L S).card : ℝ)
        ≤ ∑ x : Fin n, ((E.powerset.filter (failAt x)).card : ℝ) := hreal
    _ ≤ ∑ _x : Fin n, (2 * (1 / 2 : ℝ) ^ (n / 16) * (2 ^ E.card : ℝ)) :=
        Finset.sum_le_sum fun x _ => hper x
    _ = (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (n / 16) * (2 ^ E.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (((optionalPairs L).powerset).card : ℝ) := by
        rw [Finset.card_powerset]
        push_cast
        ring

private lemma total_bad_bound {n : ℕ} (hn : 64 ≤ n) :
    ((∑ L : Layering n, badCount L : ℕ) : ℝ) ≤
      ((1 / 2 : ℝ) ^ n + 2 * (8 / 9 : ℝ) ^ (n / 4) +
        2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16)) * (normalizer n : ℝ) := by
  classical
  let bad (L : Layering n) : ℕ := badCount L
  let P1 (L : Layering n) : Prop := (layerB L).card < n / 4 ∨ n - (layerB L).card < n / 4
  let P2 (L : Layering n) : Prop :=
    ¬ P1 L ∧ ((layerA L).card ≤ (n - (layerB L).card) / 4 ∨
              (layerC L).card ≤ (n - (layerB L).card) / 4)
  let P3 (L : Layering n) : Prop :=
    ¬ P1 L ∧ ¬ ((layerA L).card ≤ (n - (layerB L).card) / 4 ∨
                (layerC L).card ≤ (n - (layerB L).card) / 4)
  have hsplit :
      (∑ L : Layering n, bad L) ≤
        (∑ L ∈ Finset.univ.filter P1, bad L) +
        (∑ L ∈ Finset.univ.filter P2, bad L) +
        (∑ L ∈ Finset.univ.filter P3, bad L) := by
    have hpt : ∀ L : Layering n,
        bad L ≤ (if P1 L then bad L else 0) + (if P2 L then bad L else 0) +
          (if P3 L then bad L else 0) := by
      intro L
      by_cases h1 : P1 L
      · simp [h1, P2, P3]
      · by_cases h2 : (layerA L).card ≤ (n - (layerB L).card) / 4 ∨
            (layerC L).card ≤ (n - (layerB L).card) / 4
        · have hP2 : P2 L := ⟨h1, h2⟩
          have hP3 : ¬ P3 L := fun h => h.2 h2
          simp [h1, hP2, hP3]
        · have hP2 : ¬ P2 L := fun h => h2 h.2
          have hP3 : P3 L := ⟨h1, h2⟩
          simp [h1, hP2, hP3]
    calc
      ∑ L : Layering n, bad L
          ≤ ∑ L : Layering n, ((if P1 L then bad L else 0) + (if P2 L then bad L else 0) +
              (if P3 L then bad L else 0)) := Finset.sum_le_sum fun L _ => hpt L
      _ = (∑ L ∈ Finset.univ.filter P1, bad L) +
          (∑ L ∈ Finset.univ.filter P2, bad L) +
          (∑ L ∈ Finset.univ.filter P3, bad L) := by
          simp only [Finset.sum_add_distrib, Finset.sum_filter]
  -- Bound Part 1
  have hS1 : ((∑ L ∈ Finset.univ.filter P1, bad L : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ n * (normalizer n : ℝ) := by
    have hnat : (∑ L ∈ Finset.univ.filter P1, bad L) * 2 ^ (3 * n) ≤
        2 ^ (2 * n) * normalizer n := by
      rw [Finset.sum_mul]
      calc
        ∑ L ∈ Finset.univ.filter P1, bad L * 2 ^ (3 * n)
            ≤ ∑ _L ∈ Finset.univ.filter P1, normalizer n := by
              refine Finset.sum_le_sum fun L hL => ?_
              have hP1 : P1 L := (Finset.mem_filter.mp hL).2
              have hbad_le : bad L ≤ 2 ^ ((layerB L).card * (n - (layerB L).card)) := by
                calc
                  bad L ≤ ((optionalPairs L).powerset).card := by
                    unfold bad badCount
                    exact Finset.card_le_card (Finset.filter_subset _ _)
                  _ = 2 ^ ((layerB L).card * (n - (layerB L).card)) := by
                    rw [Finset.card_powerset, optionalPairs_card_eq]
              have hbn : (layerB L).card ≤ n := by
                simpa [Fintype.card_fin] using (layerB L).card_le_univ
              have hgap := imbalance_exponent_gap hn hbn hP1
              calc
                bad L * 2 ^ (3 * n)
                    ≤ 2 ^ ((layerB L).card * (n - (layerB L).card)) * 2 ^ (3 * n) :=
                      Nat.mul_le_mul_right _ hbad_le
                _ = 2 ^ ((layerB L).card * (n - (layerB L).card) + 3 * n) := (pow_add _ _ _).symm
                _ ≤ 2 ^ ((n / 2) * (n - n / 2)) := Nat.pow_le_pow_right (by omega) hgap
                _ ≤ normalizer n := pow_half_le_normalizer n
        _ = (Finset.univ.filter P1).card * normalizer n := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (2 * n) * normalizer n := by
            refine Nat.mul_le_mul_right _ ?_
            calc
              (Finset.univ.filter P1).card
                  ≤ (Finset.univ : Finset (Layering n)).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
              _ = 3 ^ n := by simp [Finset.card_univ, Fintype.card_fin]
              _ ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
              _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    have hreal : ((∑ L ∈ Finset.univ.filter P1, bad L : ℕ) : ℝ) * (2 : ℝ) ^ (3 * n) ≤
        (2 : ℝ) ^ (2 * n) * (normalizer n : ℝ) := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * n) := by positivity
    have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) = (2 : ℝ) ^ (2 * n) := by
      have h3 : 3 * n = 2 * n + n := by omega
      rw [h3, pow_add, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ n), mul_assoc, ← mul_pow]
      norm_num
    refine le_of_mul_le_mul_right ?_ hpos
    calc
      ((∑ L ∈ Finset.univ.filter P1, bad L : ℕ) : ℝ) * (2 : ℝ) ^ (3 * n)
          ≤ (2 : ℝ) ^ (2 * n) * (normalizer n : ℝ) := hreal
      _ = (1 / 2 : ℝ) ^ n * (normalizer n : ℝ) * (2 : ℝ) ^ (3 * n) := by
          rw [← hpow]; ring
  -- Bound Part 2
  have hS2 : ((∑ L ∈ Finset.univ.filter P2, bad L : ℕ) : ℝ) ≤
      2 * (8 / 9 : ℝ) ^ (n / 4) * (normalizer n : ℝ) := by
    have hle_opt : (∑ L ∈ Finset.univ.filter P2, bad L) ≤
        ∑ M : Finset (Fin n),
          ((Finset.univ.filter P2).filter fun L => layerB L = M).card *
            2 ^ (M.card * (n - M.card)) := by
      calc
        ∑ L ∈ Finset.univ.filter P2, bad L
            ≤ ∑ L ∈ Finset.univ.filter P2, 2 ^ ((layerB L).card * (n - (layerB L).card)) := by
              refine Finset.sum_le_sum fun L _ => ?_
              calc
                bad L ≤ ((optionalPairs L).powerset).card := by
                  unfold bad badCount
                  exact Finset.card_le_card (Finset.filter_subset _ _)
                _ = 2 ^ ((layerB L).card * (n - (layerB L).card)) := by
                  rw [Finset.card_powerset, optionalPairs_card_eq]
        _ = ∑ M : Finset (Fin n),
              ∑ L ∈ (Finset.univ.filter P2).filter (fun L => layerB L = M),
                2 ^ ((layerB L).card * (n - (layerB L).card)) :=
            (Finset.sum_fiberwise_of_maps_to
              (g := fun L : Layering n => layerB L)
              (t := Finset.univ)
              (f := fun L : Layering n => 2 ^ ((layerB L).card * (n - (layerB L).card)))
              (fun _ _ => Finset.mem_univ _)).symm
        _ = ∑ M : Finset (Fin n),
              ((Finset.univ.filter P2).filter fun L => layerB L = M).card *
                2 ^ (M.card * (n - M.card)) := by
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [(Finset.mem_filter.mp hL).2]
    have hreal : ((∑ L ∈ Finset.univ.filter P2, bad L : ℕ) : ℝ) ≤
        ∑ M : Finset (Fin n),
          (((Finset.univ.filter P2).filter fun L => layerB L = M).card : ℝ) *
            ((2 ^ (M.card * (n - M.card)) : ℕ) : ℝ) := by
      exact_mod_cast hle_opt
    have hfiber : ∀ M : Finset (Fin n),
        (((Finset.univ.filter P2).filter fun L => layerB L = M).card : ℝ) ≤
          2 * (8 / 9 : ℝ) ^ (n / 4) * ((2 ^ (n - M.card) : ℕ) : ℝ) := by
      intro M
      by_cases hM : M.card < n / 4 ∨ n - M.card < n / 4
      · have hemp : (Finset.univ.filter P2).filter (fun L => layerB L = M) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro L hL hLM
          have hP2 := (Finset.mem_filter.mp hL).2
          exact hP2.1 (by simp only [P1, hLM]; exact hM)
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · push Not at hM
        let U := Finset.univ \ M
        have hUcard : U.card = n - M.card := by
          rw [card_sdiff_eq (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
        have hcard_le : ((Finset.univ.filter P2).filter fun L => layerB L = M).card ≤
            (U.powerset.filter fun A => A.card ≤ U.card / 4).card +
            (U.powerset.filter fun A => U.card - A.card ≤ U.card / 4).card := by
          have hinj : ((Finset.univ.filter P2).filter fun L => layerB L = M).card ≤
              (U.powerset.filter fun A => A.card ≤ U.card / 4 ∨ U.card - A.card ≤ U.card / 4).card := by
            refine Finset.card_le_card_of_injOn (fun L => layerA L) ?_ ?_
            · intro L hL
              rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
              have hP2 := (Finset.mem_filter.mp hL.1).2
              have hLM : layerB L = M := hL.2
              have hAsub : layerA L ⊆ U := by
                intro x hx
                rw [Finset.mem_sdiff]
                refine ⟨Finset.mem_univ x, ?_⟩
                intro hxM
                rw [← hLM] at hxM
                simp only [layerA, layerB, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxM
                exact absurd (hx.symm.trans hxM) (by decide)
              refine ⟨Finset.mem_powerset.mpr hAsub, ?_⟩
              have hsum := layer_card_sum L
              dsimp only
              rw [hUcard, ← hLM]
              rcases hP2.2 with hA | hC'
              · left; exact hA
              · right; omega
            · intro L1 hL1 L2 hL2 heqA
              rw [Finset.mem_coe, Finset.mem_filter] at hL1 hL2
              exact layering_eq_of_layerA_layerB heqA (hL1.2.trans hL2.2.symm)
          calc
            ((Finset.univ.filter P2).filter fun L => layerB L = M).card
                ≤ (U.powerset.filter fun A => A.card ≤ U.card / 4 ∨
                    U.card - A.card ≤ U.card / 4).card := hinj
            _ = (U.powerset.filter (fun A => A.card ≤ U.card / 4) ∪
                 U.powerset.filter (fun A => U.card - A.card ≤ U.card / 4)).card := by
                 rw [Finset.filter_or]
            _ ≤ _ := Finset.card_union_le _ _
        have hcast : (((Finset.univ.filter P2).filter fun L => layerB L = M).card : ℝ) ≤
            ((U.powerset.filter fun A => A.card ≤ U.card / 4).card : ℝ) +
            ((U.powerset.filter fun A => U.card - A.card ≤ U.card / 4).card : ℝ) := by
          exact_mod_cast hcard_le
        have hb1 := card_powerset_small_le U
        have hb2 := card_powerset_large_le U
        have hpow_le : (8 / 9 : ℝ) ^ U.card ≤ (8 / 9 : ℝ) ^ (n / 4) := by
          rw [hUcard]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hM.2
        have h2eq : (2 : ℝ) ^ U.card = ((2 ^ (n - M.card) : ℕ) : ℝ) := by
          rw [hUcard]; push_cast; rfl
        rw [h2eq] at hb1 hb2
        calc
          (((Finset.univ.filter P2).filter fun L => layerB L = M).card : ℝ)
              ≤ 2 * (8 / 9 : ℝ) ^ U.card * ((2 ^ (n - M.card) : ℕ) : ℝ) := by linarith
          _ ≤ 2 * (8 / 9 : ℝ) ^ (n / 4) * ((2 ^ (n - M.card) : ℕ) : ℝ) := by
              have hnn : (0 : ℝ) ≤ ((2 ^ (n - M.card) : ℕ) : ℝ) := by positivity
              nlinarith
    calc
      ((∑ L ∈ Finset.univ.filter P2, bad L : ℕ) : ℝ)
          ≤ ∑ M : Finset (Fin n),
              (((Finset.univ.filter P2).filter fun L => layerB L = M).card : ℝ) *
                ((2 ^ (M.card * (n - M.card)) : ℕ) : ℝ) := hreal
      _ ≤ ∑ M : Finset (Fin n),
            (2 * (8 / 9 : ℝ) ^ (n / 4) * ((2 ^ (n - M.card) : ℕ) : ℝ)) *
              ((2 ^ (M.card * (n - M.card)) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun M _ =>
            mul_le_mul_of_nonneg_right (hfiber M) (by positivity)
      _ = 2 * (8 / 9 : ℝ) ^ (n / 4) *
            ∑ M : Finset (Fin n),
              (((2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) : ℕ)) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ => ?_
          push_cast; ring
      _ = 2 * (8 / 9 : ℝ) ^ (n / 4) * (normalizer n : ℝ) := by
          rw [← Nat.cast_sum, sum_by_middle_eq_normalizer n]
  -- Bound Part 3
  have hS3 : ((∑ L ∈ Finset.univ.filter P3, bad L : ℕ) : ℝ) ≤
      2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (normalizer n : ℝ) := by
    rw [Nat.cast_sum]
    calc
      ∑ L ∈ Finset.univ.filter P3, (bad L : ℝ)
          ≤ ∑ L ∈ Finset.univ.filter P3,
              2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (((optionalPairs L).powerset).card : ℝ) := by
            refine Finset.sum_le_sum fun L hL => ?_
            have hP3 := (Finset.mem_filter.mp hL).2
            have hnot1 := hP3.1
            have hnot2 := hP3.2
            simp only [P1, not_or, not_lt] at hnot1
            push Not at hnot2
            have ha16 : n / 16 ≤ (layerA L).card := by omega
            have hb16 : n / 16 ≤ (layerB L).card := by omega
            have hc16 : n / 16 ≤ (layerC L).card := by omega
            exact badCount_balanced_le L ha16 hb16 hc16
      _ ≤ ∑ L : Layering n,
            2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (((optionalPairs L).powerset).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16) * (normalizer n : ℝ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, sum_powerset_eq_normalizer n]
  have hsplitR :
      ((∑ L : Layering n, bad L : ℕ) : ℝ) ≤
        ((∑ L ∈ Finset.univ.filter P1, bad L : ℕ) : ℝ) +
        ((∑ L ∈ Finset.univ.filter P2, bad L : ℕ) : ℝ) +
        ((∑ L ∈ Finset.univ.filter P3, bad L : ℕ) : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma nat_le_two_mul_three_halves_pow (k : ℕ) :
    (k : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

private lemma tendsto_div_const_atTop (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => n / d) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨d * b, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hn)

private lemma error_tendsto_zero :
    Tendsto
      (fun n : ℕ =>
        (1 / 2 : ℝ) ^ n + 2 * (8 / 9 : ℝ) ^ (n / 4) +
          2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 2 * (8 / 9 : ℝ) ^ (n / 4)) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 9 : ℝ))
      (by norm_num) (by norm_num)).comp (tendsto_div_const_atTop 4 (by omega))
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hpow
  have h3 : Tendsto (fun n : ℕ => 2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16)) atTop (nhds 0) := by
    have hupper : Tendsto
        (fun n : ℕ =>
          64 * (3 / 4 : ℝ) ^ (n / 16) + 32 * (1 / 2 : ℝ) ^ (n / 16))
        atTop (nhds 0) := by
      have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).comp (tendsto_div_const_atTop 16 (by omega))
      have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).comp (tendsto_div_const_atTop 16 (by omega))
      have hA := (tendsto_const_nhds (x := (64 : ℝ))).mul ha
      have hB := (tendsto_const_nhds (x := (32 : ℝ))).mul hb
      simpa using hA.add hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => by positivity) (fun n => ?_)
    have hn_le : (n : ℝ) ≤ 16 * ((n / 16 : ℕ) : ℝ) + 16 := by
      exact_mod_cast (show n ≤ 16 * (n / 16) + 16 by omega)
    have hk := nat_le_two_mul_three_halves_pow (n / 16)
    have hprod : (3 / 2 : ℝ) ^ (n / 16) * (1 / 2 : ℝ) ^ (n / 16) = (3 / 4 : ℝ) ^ (n / 16) := by
      rw [← mul_pow]
      norm_num
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 16) := by positivity
    calc
      2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16)
          ≤ 2 * (16 * ((n / 16 : ℕ) : ℝ) + 16) * (1 / 2 : ℝ) ^ (n / 16) := by nlinarith
      _ = 32 * ((n / 16 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n / 16) +
            32 * (1 / 2 : ℝ) ^ (n / 16) := by ring
      _ ≤ 32 * (2 * (3 / 2 : ℝ) ^ (n / 16)) * (1 / 2 : ℝ) ^ (n / 16) +
            32 * (1 / 2 : ℝ) ^ (n / 16) := by nlinarith
      _ = 64 * ((3 / 2 : ℝ) ^ (n / 16) * (1 / 2 : ℝ) ^ (n / 16)) +
            32 * (1 / 2 : ℝ) ^ (n / 16) := by ring
      _ = 64 * (3 / 4 : ℝ) ^ (n / 16) + 32 * (1 / 2 : ℝ) ^ (n / 16) := by rw [hprod]
  simpa using (h1.add h2).add h3

private lemma card_image_bounds (n : ℕ) :
    (normalizer n : ℝ) -
        ((∑ L : Layering n, badCount L : ℕ) : ℝ) ≤
      (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) ∧
    (Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R} : ℝ) ≤
      (normalizer n : ℝ) := by
  classical
  let total : Finset (Σ L : Layering n, Finset (Fin n × Fin n)) :=
    Finset.univ.sigma fun L => (optionalPairs L).powerset
  let img : Finset (Rel n) :=
    Finset.univ.filter fun R => ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R
  have himg_card : Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L,
      relationFromLayers L S = R} = img.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htot_card : total.card = normalizer n := by
    rw [Finset.card_sigma, sum_powerset_eq_normalizer n]
  rw [himg_card]
  constructor
  · let rigid := total.filter fun p => IsRigid p.1 p.2
    let bad := total.filter fun p => ¬ IsRigid p.1 p.2
    have hpart : rigid.card + bad.card = normalizer n := by
      rw [← htot_card]
      exact Finset.card_filter_add_card_filter_not (s := total) (p := fun p => IsRigid p.1 p.2)
    have hbad_eq : bad.card = ∑ L : Layering n, badCount L := by
      have hbd : bad = Finset.univ.sigma fun L =>
          (optionalPairs L).powerset.filter fun S => ¬ IsRigid L S := by
        ext ⟨L, S⟩
        simp [bad, total]
      rw [hbd, Finset.card_sigma]
      refine Finset.sum_congr rfl fun L _ => ?_
      unfold badCount
      congr 1
    have hrigid_le : rigid.card ≤ img.card := by
      refine Finset.card_le_card_of_injOn (fun p => relationFromLayers p.1 p.2) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        have hS : p.2 ⊆ optionalPairs p.1 :=
          Finset.mem_powerset.mp (Finset.mem_sigma.mp hp.1).2
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨p.1, p.2, hS, rfl⟩⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        have hS1 : p1.2 ⊆ optionalPairs p1.1 :=
          Finset.mem_powerset.mp (Finset.mem_sigma.mp hp1.1).2
        have hS2 : p2.2 ⊆ optionalPairs p2.1 :=
          Finset.mem_powerset.mp (Finset.mem_sigma.mp hp2.1).2
        have ⟨hL, hS⟩ := rigid_pair_eq hS1 hS2 hp1.2 hp2.2 heq
        rcases p1 with ⟨L1, S1⟩
        rcases p2 with ⟨L2, S2⟩
        dsimp only at hL hS
        subst hL
        subst hS
        rfl
    have hpartR : (rigid.card : ℝ) + (bad.card : ℝ) = (normalizer n : ℝ) := by
      exact_mod_cast hpart
    have hrigidR : (rigid.card : ℝ) ≤ (img.card : ℝ) := by exact_mod_cast hrigid_le
    rw [hbad_eq] at hpartR
    linarith
  · have hsub : img ⊆ total.image fun p => relationFromLayers p.1 p.2 := by
      intro R hR
      obtain ⟨L, S, hS, rfl⟩ := (Finset.mem_filter.mp hR).2
      rw [Finset.mem_image]
      exact ⟨⟨L, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ L, Finset.mem_powerset.mpr hS⟩, rfl⟩
    have hle : img.card ≤ normalizer n :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans htot_card.le)
    exact_mod_cast hle

private theorem h1_proof : H1 := by
  unfold H1
  have hlower_tend :
      Tendsto
        (fun n : ℕ =>
          1 - ((1 / 2 : ℝ) ^ n + 2 * (8 / 9 : ℝ) ^ (n / 4) +
            2 * (n : ℝ) * (1 / 2 : ℝ) ^ (n / 16)))
        atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub error_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend tendsto_const_nhds ?_ ?_
  · rw [eventually_atTop]
    refine ⟨64, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < (normalizer n : ℝ) := by exact_mod_cast normalizer_pos_local n
    have hlb := (card_image_bounds n).1
    have hbad := total_bad_bound hn
    rw [le_div_iff₀ hpos]
    nlinarith
  · rw [eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    have hpos : (0 : ℝ) < (normalizer n : ℝ) := by exact_mod_cast normalizer_pos_local n
    have hub := (card_image_bounds n).2
    exact (div_le_one hpos).mpr hub

end OMA.Proof_mo_491212_R1_H1

theorem OMA.solution : OMA.R_mo_491212_R1.H1 :=
  OMA.Proof_mo_491212_R1_H1.h1_proof
