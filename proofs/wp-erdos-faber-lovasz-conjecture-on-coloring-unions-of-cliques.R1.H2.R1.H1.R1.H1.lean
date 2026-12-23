import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1
import Mathlib

/-!
Unconditional proof of `OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1.H1`:
every non-sunflower Erdős–Faber–Lovász family of `3 ≤ k ≤ 10` cliques satisfying either `k ≤ 6`
(arbitrary vertex multiplicities) or having at most one vertex of clique-multiplicity `≥ 3` is
properly `k`-colorable.

Architecture:
1. Dual Linear Hypergraph Bridge: maps shared vertices `v` (lying in `≥ 2` cliques) injectively to
   their clique-membership hyperedges `cliqueSet C v ⊆ Fin k` of size `2 ≤ |E| < k` with pairwise
   intersections `≤ 1`, and extends any proper `k`-coloring of the dual hypergraph to all private
   vertices of every clique via `Fintype.equivOfCardEq`.
2. Arbitrary-Multiplicity Small-`k` Regime (`3 ≤ k ≤ 6`): embeds subsets of `Fin k` into `6`-bit
   masks (`0 .. 63`) with exact intersection counter `overlapCount6`, and proves via a verified
   structural configurator and `k`-coloring search (`rfl` in the kernel) that every linear
   hypergraph on `Fin k` (`3 ≤ k ≤ 6`) is `k`-colorable.
3. Single-Hub / Pairwise-Simple Regime (`3 ≤ k ≤ 10`, at most one `≥ 3`-clique vertex): proves
   `k`-colorability for `7 ≤ k ≤ 10` via symmetric pair-coloring tables (`(k - 1)`-edge-colorings
   for even `k ∈ {8, 10}`, modular cross/complement formulas for `k ≤ 2s`, and explicit tables
   for `(k, s) ∈ {(7, 3), (9, 3), (9, 4)}`).
-/

namespace EFLProof

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-! ### Section 1: Dual Hypergraph Reduction and Private-Vertex Extension -/

def cliqueSet {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V) (v : V) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v ∈ C i)

def sharedVerts {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V) : Finset V :=
  (Finset.univ.biUnion C).filter (fun v => 2 ≤ (cliqueSet C v).card)

def hubVerts {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V) : Finset V :=
  (Finset.univ.biUnion C).filter (fun v => 3 ≤ (cliqueSet C v).card)

def dualHypergraph {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V) :
    Finset (Finset (Fin k)) :=
  (sharedVerts C).image (cliqueSet C)

lemma mem_cliqueSet {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V) {v : V} {i : Fin k} :
    i ∈ cliqueSet C v ↔ v ∈ C i := by
  simp [cliqueSet]

lemma cliqueSet_inter_le_one {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) {u w : V} (huw : u ≠ w) :
    (cliqueSet C u ∩ cliqueSet C w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  rw [Finset.mem_inter, mem_cliqueSet, mem_cliqueSet] at hi hj
  have hsub : ({u, w} : Finset V) ⊆ C i ∩ C j := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hi.1, hj.1⟩
    · exact Finset.mem_inter.mpr ⟨hi.2, hj.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_pair huw
  have h3 := hint i j hij
  omega

lemma cliqueSet_injOn_shared {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) :
    Set.InjOn (cliqueSet C) (sharedVerts C : Set V) := by
  intro u hu w hw heq
  by_contra huw
  have hu2 : 2 ≤ (cliqueSet C u).card := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
  have hle1 := cliqueSet_inter_le_one C hint huw
  rw [← heq, Finset.inter_self] at hle1
  omega

lemma cliqueSet_card_lt {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (hnsun : ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀})) (v : V) :
    (cliqueSet C v).card < k := by
  by_contra hge
  have hsub : cliqueSet C v ⊆ Finset.univ := Finset.subset_univ _
  have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
  have heq : cliqueSet C v = Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  apply hnsun
  refine ⟨v, fun i j hij x hx => ?_⟩
  rw [Finset.mem_singleton]
  by_contra hxv
  have hvi : v ∈ C i := (mem_cliqueSet C).mp (heq.symm ▸ Finset.mem_univ i)
  have hvj : v ∈ C j := (mem_cliqueSet C).mp (heq.symm ▸ Finset.mem_univ j)
  have hvij : v ∈ C i ∩ C j := Finset.mem_inter.mpr ⟨hvi, hvj⟩
  have hpair : ({x, v} : Finset V) ⊆ C i ∩ C j :=
    Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hvij⟩
  have h1 := Finset.card_le_card hpair
  have h2 := Finset.card_pair hxv
  have h3 := hint i j hij
  omega

def IsLinearHypergraph (k : ℕ) (H : Finset (Finset (Fin k))) : Prop :=
  (∀ E ∈ H, 2 ≤ E.card ∧ E.card < k) ∧
  (∀ E₁ ∈ H, ∀ E₂ ∈ H, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)

def HypergraphColorable (k : ℕ) (H : Finset (Finset (Fin k))) : Prop :=
  ∃ c : Finset (Fin k) → Fin k,
    ∀ E₁ ∈ H, ∀ E₂ ∈ H, E₁ ≠ E₂ → ¬ Disjoint E₁ E₂ → c E₁ ≠ c E₂

lemma dualHypergraph_isLinear {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (hnsun : ¬ (∃ v₀ : V, ∀ i j : Fin k, i ≠ j → C i ∩ C j ⊆ {v₀})) :
    IsLinearHypergraph k (dualHypergraph C) := by
  refine ⟨?_, ?_⟩
  · intro E hE
    rcases Finset.mem_image.mp hE with ⟨v, hv, rfl⟩
    exact ⟨(Finset.mem_filter.mp hv).2, cliqueSet_card_lt C hint hnsun v⟩
  · intro E₁ hE₁ E₂ hE₂ hne
    rcases Finset.mem_image.mp hE₁ with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hE₂ with ⟨w, _, rfl⟩
    have huw : u ≠ w := fun h => hne (h ▸ rfl)
    exact cliqueSet_inter_le_one C hint huw

lemma dualHypergraph_hubs_card {V : Type} [DecidableEq V] {k : ℕ} (C : Fin k → Finset V)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) :
    ((dualHypergraph C).filter (fun E => 3 ≤ E.card)).card = (hubVerts C).card := by
  have hfilter : (dualHypergraph C).filter (fun E => 3 ≤ E.card) =
      (hubVerts C).image (cliqueSet C) := by
    ext E
    simp only [dualHypergraph, sharedVerts, hubVerts, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, ⟨hvU, _⟩, rfl⟩, hv3⟩
      exact ⟨v, ⟨hvU, hv3⟩, rfl⟩
    · rintro ⟨v, ⟨hvU, hv3⟩, rfl⟩
      exact ⟨⟨v, ⟨hvU, by omega⟩, rfl⟩, hv3⟩
  rw [hfilter]
  have hsub : (hubVerts C : Set V) ⊆ (sharedVerts C : Set V) := by
    intro v hv
    have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv'.1, by omega⟩)
  exact Finset.card_image_of_injOn ((cliqueSet_injOn_shared C hint).mono hsub)

lemma filter_add_filter_not_card {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

lemma card_sdiff_univ_fin {k : ℕ} (A : Finset (Fin k)) :
    (Finset.univ \ A).card + A.card = k := by
  have hA : A = Finset.univ.filter (fun x : Fin k => x ∈ A) := by
    ext x; simp
  have hC : Finset.univ \ A = Finset.univ.filter (fun x : Fin k => ¬ x ∈ A) := by
    ext x; simp
  have hsum := filter_add_filter_not_card (Finset.univ : Finset (Fin k)) (fun x : Fin k => x ∈ A)
  rw [← hA, ← hC, Finset.card_fin] at hsum
  omega

lemma exists_priv_clique_coloring {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (C : Fin k → Finset V) (hcard : ∀ i, (C i).card = k)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (c : Finset (Fin k) → Fin k)
    (hc : ∀ E₁ ∈ dualHypergraph C, ∀ E₂ ∈ dualHypergraph C,
      E₁ ≠ E₂ → ¬ Disjoint E₁ E₂ → c E₁ ≠ c E₂)
    (i : Fin k) :
    ∃ φ : V → Fin k,
      (∀ v ∈ C i, ¬ 2 ≤ (cliqueSet C v).card →
        φ v ∉ ((C i).filter (fun u => 2 ≤ (cliqueSet C u).card)).image (fun u => c (cliqueSet C u))) ∧
      (∀ x ∈ C i, ∀ y ∈ C i,
        ¬ 2 ≤ (cliqueSet C x).card → ¬ 2 ≤ (cliqueSet C y).card → x ≠ y → φ x ≠ φ y) := by
  let Sh : Finset V := (C i).filter (fun u => 2 ≤ (cliqueSet C u).card)
  let Pr : Finset V := (C i).filter (fun u => ¬ 2 ≤ (cliqueSet C u).card)
  let Used : Finset (Fin k) := Sh.image (fun u => c (cliqueSet C u))
  let Avail : Finset (Fin k) := Finset.univ \ Used
  have hinj_sh : Set.InjOn (fun u => c (cliqueSet C u)) (Sh : Set V) := by
    intro u hu w hw heq
    by_contra huw
    have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    have hu_sh : u ∈ sharedVerts C :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu'.1⟩, hu'.2⟩
    have hw_sh : w ∈ sharedVerts C :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hw'.1⟩, hw'.2⟩
    have hEu : cliqueSet C u ∈ dualHypergraph C := Finset.mem_image_of_mem _ hu_sh
    have hEw : cliqueSet C w ∈ dualHypergraph C := Finset.mem_image_of_mem _ hw_sh
    have hEne : cliqueSet C u ≠ cliqueSet C w := fun h =>
      huw (cliqueSet_injOn_shared C hint (Finset.mem_coe.mpr hu_sh) (Finset.mem_coe.mpr hw_sh) h)
    have hnd : ¬ Disjoint (cliqueSet C u) (cliqueSet C w) :=
      Finset.not_disjoint_iff.mpr ⟨i, (mem_cliqueSet C).mpr hu'.1, (mem_cliqueSet C).mpr hw'.1⟩
    exact hc _ hEu _ hEw hEne hnd heq
  have hUsed_card : Used.card = Sh.card := Finset.card_image_of_injOn hinj_sh
  have hShPr : Sh.card + Pr.card = k := by
    have h := filter_add_filter_not_card (C i) (fun u => 2 ≤ (cliqueSet C u).card)
    rw [hcard i] at h
    exact h
  have hAvailUsed : Avail.card + Used.card = k := card_sdiff_univ_fin Used
  have hPrAvail : Fintype.card ↥Pr = Fintype.card ↥Avail := by
    rw [Fintype.card_coe, Fintype.card_coe]
    omega
  let e : ↥Pr ≃ ↥Avail := Fintype.equivOfCardEq hPrAvail
  let φ : V → Fin k := fun v => if hv : v ∈ Pr then (e ⟨v, hv⟩).1 else ⟨0, hk⟩
  refine ⟨φ, ?_, ?_⟩
  · intro v hvC hv2
    have hvPr : v ∈ Pr := Finset.mem_filter.mpr ⟨hvC, hv2⟩
    dsimp only [φ]
    rw [dif_pos hvPr]
    exact (Finset.mem_sdiff.mp (e ⟨v, hvPr⟩).2).2
  · intro x hxC y hyC hx2 hy2 hxy
    have hxPr : x ∈ Pr := Finset.mem_filter.mpr ⟨hxC, hx2⟩
    have hyPr : y ∈ Pr := Finset.mem_filter.mpr ⟨hyC, hy2⟩
    dsimp only [φ]
    rw [dif_pos hxPr, dif_pos hyPr]
    intro heq
    exact hxy (congrArg Subtype.val (e.injective (Subtype.ext heq)))

lemma colorable_of_dualHypergraph {V : Type} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (C : Fin k → Finset V)
    (hcard : ∀ i, (C i).card = k)
    (hint : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    (hcov : ∀ v : V, ∃ i, v ∈ C i)
    (hcol : HypergraphColorable k (dualHypergraph C)) :
    (unionGraph C).Colorable k := by
  rcases hcol with ⟨c, hc⟩
  let φ : Fin k → V → Fin k := fun i =>
    Classical.choose (exists_priv_clique_coloring hk C hcard hint c hc i)
  have hφ : ∀ i : Fin k,
      (∀ v ∈ C i, ¬ 2 ≤ (cliqueSet C v).card →
        φ i v ∉ ((C i).filter (fun u => 2 ≤ (cliqueSet C u).card)).image (fun u => c (cliqueSet C u))) ∧
      (∀ x ∈ C i, ∀ y ∈ C i,
        ¬ 2 ≤ (cliqueSet C x).card → ¬ 2 ≤ (cliqueSet C y).card → x ≠ y → φ i x ≠ φ i y) :=
    fun i => Classical.choose_spec (exists_priv_clique_coloring hk C hcard hint c hc i)
  let idx : V → Fin k := fun v => Classical.choose (hcov v)
  have hidx_mem : ∀ v : V, v ∈ C (idx v) := fun v => Classical.choose_spec (hcov v)
  have hidx_eq : ∀ {v : V} {m : Fin k}, ¬ 2 ≤ (cliqueSet C v).card → v ∈ C m → idx v = m := by
    intro v m hv2 hvm
    have hle1 : (cliqueSet C v).card ≤ 1 := by omega
    exact Finset.card_le_one.mp hle1 (idx v) ((mem_cliqueSet C).mpr (hidx_mem v))
      m ((mem_cliqueSet C).mpr hvm)
  let color : V → Fin k := fun v =>
    if 2 ≤ (cliqueSet C v).card then c (cliqueSet C v) else φ (idx v) v
  have hinj_clique : ∀ (m : Fin k) {x y : V}, x ∈ C m → y ∈ C m → x ≠ y → color x ≠ color y := by
    intro m x y hxm hym hxy
    dsimp only [color]
    by_cases hx2 : 2 ≤ (cliqueSet C x).card <;> by_cases hy2 : 2 ≤ (cliqueSet C y).card
    · rw [if_pos hx2, if_pos hy2]
      have hx_sh : x ∈ sharedVerts C :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hxm⟩, hx2⟩
      have hy_sh : y ∈ sharedVerts C :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hym⟩, hy2⟩
      have hEx : cliqueSet C x ∈ dualHypergraph C := Finset.mem_image_of_mem _ hx_sh
      have hEy : cliqueSet C y ∈ dualHypergraph C := Finset.mem_image_of_mem _ hy_sh
      have hEne : cliqueSet C x ≠ cliqueSet C y := fun h =>
        hxy (cliqueSet_injOn_shared C hint (Finset.mem_coe.mpr hx_sh) (Finset.mem_coe.mpr hy_sh) h)
      have hnd : ¬ Disjoint (cliqueSet C x) (cliqueSet C y) :=
        Finset.not_disjoint_iff.mpr ⟨m, (mem_cliqueSet C).mpr hxm, (mem_cliqueSet C).mpr hym⟩
      exact hc _ hEx _ hEy hEne hnd
    · rw [if_pos hx2, if_neg hy2, hidx_eq hy2 hym]
      intro heq
      have hmem : c (cliqueSet C x) ∈
          ((C m).filter (fun u => 2 ≤ (cliqueSet C u).card)).image (fun u => c (cliqueSet C u)) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxm, hx2⟩)
      rw [heq] at hmem
      exact (hφ m).1 y hym hy2 hmem
    · rw [if_neg hx2, if_pos hy2, hidx_eq hx2 hxm]
      intro heq
      have hmem : c (cliqueSet C y) ∈
          ((C m).filter (fun u => 2 ≤ (cliqueSet C u).card)).image (fun u => c (cliqueSet C u)) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hym, hy2⟩)
      rw [← heq] at hmem
      exact (hφ m).1 x hxm hx2 hmem
    · rw [if_neg hx2, if_neg hy2, hidx_eq hx2 hxm, hidx_eq hy2 hym]
      exact (hφ m).2 x hxm y hym hx2 hy2 hxy
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hadj
  rw [unionGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hxy, ⟨m, hxm, hym⟩ | ⟨m, hym, hxm⟩⟩ := hadj
  · exact hinj_clique m hxm hym hxy
  · exact hinj_clique m hxm hym hxy

/-! ### Section 2: Bitmask Search and Soundness for `3 ≤ k ≤ 6` (Arbitrary Multiplicities) -/

lemma nat_beq_eq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · constructor
    · intro _ hab
      have ht : Nat.beq a b = true := Nat.beq_eq.mpr hab
      rw [h] at ht
      cases ht
    · intro _
      rfl
  · constructor
    · intro hft
      cases hft
    · intro hne
      exact absurd (Nat.beq_eq.mp h) hne

def bit6 (m d : ℕ) : ℕ := (m / d) % 2

def overlapCount6 (m₁ m₂ : ℕ) : ℕ :=
  bit6 m₁ 1 * bit6 m₂ 1 +
  bit6 m₁ 2 * bit6 m₂ 2 +
  bit6 m₁ 4 * bit6 m₂ 4 +
  bit6 m₁ 8 * bit6 m₂ 8 +
  bit6 m₁ 16 * bit6 m₂ 16 +
  bit6 m₁ 32 * bit6 m₂ 32

lemma overlapCount6_comm (m₁ m₂ : ℕ) : overlapCount6 m₁ m₂ = overlapCount6 m₂ m₁ := by
  dsimp only [overlapCount6]
  ring

def colorFree (m : ℕ) (assigned : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  assigned.all (fun p => (Nat.beq (overlapCount6 m p.1) 0) || !(Nat.beq p.2 c))

def tryColors (m : ℕ) (assigned : List (ℕ × ℕ)) (bound : ℕ)
    (cont : ℕ → Option (List (ℕ × ℕ))) : List ℕ → Option (List (ℕ × ℕ))
  | [] => none
  | c :: cs =>
      if Nat.ble c bound && colorFree m assigned c then
        match cont c with
        | some res => some res
        | none => tryColors m assigned bound cont cs
      else
        tryColors m assigned bound cont cs

def searchColoring (colors : List ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Option (List (ℕ × ℕ))
  | [], assigned, _ => some assigned
  | m :: rest, assigned, bound =>
      tryColors m assigned bound
        (fun c => searchColoring colors rest ((m, c) :: assigned) (Nat.max bound (c + 1)))
        colors

def checkLeaf (colors twoPool chosen : List ℕ) : Bool :=
  let edges := chosen ++ twoPool.filter (fun e => chosen.all (fun b => Nat.ble (overlapCount6 e b) 1))
  (searchColoring colors edges [] 0).isSome

def walkConfigs (colors twoPool : List ℕ) : List ℕ → List ℕ → Bool
  | [], chosen => checkLeaf colors twoPool chosen
  | m :: rest, chosen =>
      walkConfigs colors twoPool rest chosen &&
      (if chosen.all (fun c => Nat.ble (overlapCount6 m c) 1) then
        walkConfigs colors twoPool rest (m :: chosen)
      else
        true)

def bigPool (k : ℕ) : List ℕ :=
  (List.range (2 ^ k)).filter (fun m =>
    Nat.ble 3 (overlapCount6 m m) && Nat.ble (overlapCount6 m m) (k - 1))

def twoPool (k : ℕ) : List ℕ :=
  (List.range (2 ^ k)).filter (fun m => Nat.beq (overlapCount6 m m) 2)

lemma k3_all_ok : walkConfigs (List.range 3) (twoPool 3) (bigPool 3) [] = true := rfl
lemma k4_all_ok : walkConfigs (List.range 4) (twoPool 4) (bigPool 4) [] = true := rfl
lemma k5_all_ok : walkConfigs (List.range 5) (twoPool 5) (bigPool 5) [] = true := rfl
lemma k6_all_ok : walkConfigs (List.range 6) (twoPool 6) (bigPool 6) [] = true := rfl

def ValidAssign (k : ℕ) (assigned : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ assigned, p.2 < k) ∧
  (∀ p₁ ∈ assigned, ∀ p₂ ∈ assigned, p₁.1 ≠ p₂.1 → overlapCount6 p₁.1 p₂.1 ≠ 0 → p₁.2 ≠ p₂.2)

lemma validAssign_cons {k m c : ℕ} {assigned : List (ℕ × ℕ)}
    (hv : ValidAssign k assigned) (hc : c < k) (hfree : colorFree m assigned c = true) :
    ValidAssign k ((m, c) :: assigned) := by
  have hall := List.all_eq_true.mp hfree
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hc
    · exact hv.1 p hp'
  · intro p₁ hp₁ p₂ hp₂ hne hov
    rcases List.mem_cons.mp hp₁ with rfl | hp₁' <;> rcases List.mem_cons.mp hp₂ with rfl | hp₂'
    · exact absurd rfl hne
    · have hf := hall p₂ hp₂'
      rw [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', nat_beq_eq_false_iff] at hf
      rcases hf with h0 | hnec
      · exact absurd h0 hov
      · exact hnec.symm
    · have hf := hall p₁ hp₁'
      rw [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', nat_beq_eq_false_iff] at hf
      rcases hf with h0 | hnec
      · rw [overlapCount6_comm] at h0
        exact absurd h0 hov
      · exact hnec
    · exact hv.2 p₁ hp₁' p₂ hp₂' hne hov

lemma tryColors_spec {m bound : ℕ} {assigned res : List (ℕ × ℕ)}
    {cont : ℕ → Option (List (ℕ × ℕ))} {cs : List ℕ}
    (h : tryColors m assigned bound cont cs = some res) :
    ∃ c ∈ cs, colorFree m assigned c = true ∧ cont c = some res := by
  induction cs with
  | nil => simp [tryColors] at h
  | cons c cs ih =>
    simp only [tryColors] at h
    split_ifs at h with hcond
    · rw [Bool.and_eq_true] at hcond
      cases hcont : cont c with
      | some r =>
        rw [hcont] at h
        injection h with hr
        subst hr
        exact ⟨c, List.mem_cons.mpr (Or.inl rfl), hcond.2, hcont⟩
      | none =>
        rw [hcont] at h
        rcases ih h with ⟨c', hc', hfree', hcont'⟩
        exact ⟨c', List.mem_cons.mpr (Or.inr hc'), hfree', hcont'⟩
    · rcases ih h with ⟨c', hc', hfree', hcont'⟩
      exact ⟨c', List.mem_cons.mpr (Or.inr hc'), hfree', hcont'⟩

lemma searchColoring_sound {k : ℕ} {colors : List ℕ}
    (hcolors : ∀ c ∈ colors, c < k) :
    ∀ (rem : List ℕ) (assigned : List (ℕ × ℕ)) (bound : ℕ) (res : List (ℕ × ℕ)),
      ValidAssign k assigned →
      searchColoring colors rem assigned bound = some res →
      ValidAssign k res ∧ (∀ x, (x ∈ rem ∨ ∃ c, (x, c) ∈ assigned) → ∃ c, (x, c) ∈ res)
  | [], assigned, _, res, hv, h => by
      simp only [searchColoring, Option.some.injEq] at h
      subst h
      refine ⟨hv, fun x hx => ?_⟩
      rcases hx with hx_nil | hex
      · simp at hx_nil
      · exact hex
  | m :: rest, assigned, bound, res, hv, h => by
      simp only [searchColoring] at h
      rcases tryColors_spec h with ⟨c, hc_mem, hfree, hrec⟩
      have hc_lt : c < k := hcolors c hc_mem
      have hv' : ValidAssign k ((m, c) :: assigned) := validAssign_cons hv hc_lt hfree
      obtain ⟨hres_v, hres_cov⟩ := searchColoring_sound hcolors rest ((m, c) :: assigned)
        (Nat.max bound (c + 1)) res hv' hrec
      refine ⟨hres_v, fun x hx => hres_cov x ?_⟩
      rcases hx with hx_rem | ⟨c', hc'⟩
      · rcases List.mem_cons.mp hx_rem with rfl | hx_rest
        · exact Or.inr ⟨c, List.mem_cons.mpr (Or.inl rfl)⟩
        · exact Or.inl hx_rest
      · exact Or.inr ⟨c', List.mem_cons.mpr (Or.inr hc')⟩

lemma walkConfigs_sound {colors twoPool : List ℕ} {B : Finset ℕ}
    (hcompat : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → overlapCount6 m₁ m₂ ≤ 1) :
    ∀ (pool chosen : List ℕ),
      (∀ c ∈ chosen, c ∈ B) →
      (∀ x ∈ B, x ∈ chosen ∨ x ∈ pool) →
      (∀ x ∈ pool, x ∉ chosen) →
      pool.Nodup →
      walkConfigs colors twoPool pool chosen = true →
      ∃ chosenFinal : List ℕ,
        (∀ c ∈ chosenFinal, c ∈ B) ∧
        (∀ x ∈ B, x ∈ chosenFinal) ∧
        checkLeaf colors twoPool chosenFinal = true
  | [], chosen, hsub, hcov, _, _, hwalk => by
      refine ⟨chosen, hsub, fun x hx => ?_, hwalk⟩
      rcases hcov x hx with h1 | h2
      · exact h1
      · simp at h2
  | m :: rest, chosen, hsub, hcov, hdisj, hnodup, hwalk => by
      simp only [walkConfigs, Bool.and_eq_true] at hwalk
      obtain ⟨hskip, htake⟩ := hwalk
      obtain ⟨hm_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
      by_cases hmB : m ∈ B
      · have hall : chosen.all (fun c => Nat.ble (overlapCount6 m c) 1) = true := by
          rw [List.all_eq_true]
          intro c hc
          have hmc : m ≠ c := fun heq => hdisj m (List.mem_cons.mpr (Or.inl rfl)) (heq ▸ hc)
          have hle : overlapCount6 m c ≤ 1 := hcompat m hmB c (hsub c hc) hmc
          exact Nat.ble_eq.mpr hle
        rw [if_pos hall] at htake
        apply walkConfigs_sound hcompat rest (m :: chosen)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hmB
          · exact hsub c hc'
        · intro x hx
          rcases hcov x hx with hxc | hxp
          · exact Or.inl (List.mem_cons.mpr (Or.inr hxc))
          · rcases List.mem_cons.mp hxp with rfl | hxr
            · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
            · exact Or.inr hxr
        · intro x hxr hxc
          rcases List.mem_cons.mp hxc with rfl | hxc'
          · exact hm_not_rest hxr
          · exact hdisj x (List.mem_cons.mpr (Or.inr hxr)) hxc'
        · exact hrest_nodup
        · exact htake
      · apply walkConfigs_sound hcompat rest chosen hsub
        · intro x hx
          rcases hcov x hx with hxc | hxp
          · exact Or.inl hxc
          · rcases List.mem_cons.mp hxp with rfl | hxr
            · exact absurd hx hmB
            · exact Or.inr hxr
        · intro x hxr
          exact hdisj x (List.mem_cons.mpr (Or.inr hxr))
        · exact hrest_nodup
        · exact hskip

def lookupColor : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: ps, m => if Nat.beq p.1 m then p.2 else lookupColor ps m

lemma lookupColor_mem : ∀ (ps : List (ℕ × ℕ)) (m : ℕ),
    (∃ c, (m, c) ∈ ps) → (m, lookupColor ps m) ∈ ps
  | [], _, ⟨_, h⟩ => by simp at h
  | p :: ps, m, hex => by
      dsimp only [lookupColor]
      by_cases hpm : Nat.beq p.1 m = true
      · rw [if_pos hpm]
        have heq : p.1 = m := Nat.beq_eq.mp hpm
        have hp : (m, p.2) = p := Prod.ext heq.symm rfl
        rw [hp]
        exact List.mem_cons.mpr (Or.inl rfl)
      · rw [if_neg hpm]
        rcases hex with ⟨c, hc⟩
        rcases List.mem_cons.mp hc with hhead | htail
        · exfalso
          have heq : p.1 = m := (congrArg Prod.fst hhead).symm
          exact hpm (Nat.beq_eq.mpr heq)
        · exact List.mem_cons.mpr (Or.inr (lookupColor_mem ps m ⟨c, htail⟩))

def mask6 (E : Finset (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ E then 1 else 0) +
  (if (1 : Fin 6) ∈ E then 2 else 0) +
  (if (2 : Fin 6) ∈ E then 4 else 0) +
  (if (3 : Fin 6) ∈ E then 8 else 0) +
  (if (4 : Fin 6) ∈ E then 16 else 0) +
  (if (5 : Fin 6) ∈ E then 32 else 0)

lemma bit6_decomp {b0 b1 b2 b3 b4 b5 : ℕ}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1) :
    let m := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5
    bit6 m 1 = b0 ∧ bit6 m 2 = b1 ∧ bit6 m 4 = b2 ∧
    bit6 m 8 = b3 ∧ bit6 m 16 = b4 ∧ bit6 m 32 = b5 := by
  dsimp only [bit6]
  omega

lemma bit6_mask6 (E : Finset (Fin 6)) :
    bit6 (mask6 E) 1 = (if (0 : Fin 6) ∈ E then 1 else 0) ∧
    bit6 (mask6 E) 2 = (if (1 : Fin 6) ∈ E then 1 else 0) ∧
    bit6 (mask6 E) 4 = (if (2 : Fin 6) ∈ E then 1 else 0) ∧
    bit6 (mask6 E) 8 = (if (3 : Fin 6) ∈ E then 1 else 0) ∧
    bit6 (mask6 E) 16 = (if (4 : Fin 6) ∈ E then 1 else 0) ∧
    bit6 (mask6 E) 32 = (if (5 : Fin 6) ∈ E then 1 else 0) := by
  let b0 := if (0 : Fin 6) ∈ E then 1 else 0
  let b1 := if (1 : Fin 6) ∈ E then 1 else 0
  let b2 := if (2 : Fin 6) ∈ E then 1 else 0
  let b3 := if (3 : Fin 6) ∈ E then 1 else 0
  let b4 := if (4 : Fin 6) ∈ E then 1 else 0
  let b5 := if (5 : Fin 6) ∈ E then 1 else 0
  have h0 : b0 = 0 ∨ b0 = 1 := by dsimp only [b0]; split_ifs <;> omega
  have h1 : b1 = 0 ∨ b1 = 1 := by dsimp only [b1]; split_ifs <;> omega
  have h2 : b2 = 0 ∨ b2 = 1 := by dsimp only [b2]; split_ifs <;> omega
  have h3 : b3 = 0 ∨ b3 = 1 := by dsimp only [b3]; split_ifs <;> omega
  have h4 : b4 = 0 ∨ b4 = 1 := by dsimp only [b4]; split_ifs <;> omega
  have h5 : b5 = 0 ∨ b5 = 1 := by dsimp only [b5]; split_ifs <;> omega
  have hm : mask6 E = b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 := by
    dsimp only [mask6, b0, b1, b2, b3, b4, b5]
    have e1 : (if (1 : Fin 6) ∈ E then 2 else 0) = 2 * (if (1 : Fin 6) ∈ E then 1 else 0) := by
      split_ifs <;> omega
    have e2 : (if (2 : Fin 6) ∈ E then 4 else 0) = 4 * (if (2 : Fin 6) ∈ E then 1 else 0) := by
      split_ifs <;> omega
    have e3 : (if (3 : Fin 6) ∈ E then 8 else 0) = 8 * (if (3 : Fin 6) ∈ E then 1 else 0) := by
      split_ifs <;> omega
    have e4 : (if (4 : Fin 6) ∈ E then 16 else 0) = 16 * (if (4 : Fin 6) ∈ E then 1 else 0) := by
      split_ifs <;> omega
    have e5 : (if (5 : Fin 6) ∈ E then 32 else 0) = 32 * (if (5 : Fin 6) ∈ E then 1 else 0) := by
      split_ifs <;> omega
    omega
  rw [hm]
  exact bit6_decomp h0 h1 h2 h3 h4 h5

lemma mask6_inj : Function.Injective mask6 := by
  intro E₁ E₂ heq
  have hb1 := bit6_mask6 E₁
  have hb2 := bit6_mask6 E₂
  rw [heq] at hb1
  ext i
  fin_cases i
  · have h := hb1.1.symm.trans hb2.1; split_ifs at h <;> simp_all
  · have h := hb1.2.1.symm.trans hb2.2.1; split_ifs at h <;> simp_all
  · have h := hb1.2.2.1.symm.trans hb2.2.2.1; split_ifs at h <;> simp_all
  · have h := hb1.2.2.2.1.symm.trans hb2.2.2.2.1; split_ifs at h <;> simp_all
  · have h := hb1.2.2.2.2.1.symm.trans hb2.2.2.2.2.1; split_ifs at h <;> simp_all
  · have h := hb1.2.2.2.2.2.symm.trans hb2.2.2.2.2.2; split_ifs at h <;> simp_all

lemma card_fin6_eq (S : Finset (Fin 6)) :
    S.card =
      (if (0 : Fin 6) ∈ S then 1 else 0) +
      (if (1 : Fin 6) ∈ S then 1 else 0) +
      (if (2 : Fin 6) ∈ S then 1 else 0) +
      (if (3 : Fin 6) ∈ S then 1 else 0) +
      (if (4 : Fin 6) ∈ S then 1 else 0) +
      (if (5 : Fin 6) ∈ S then 1 else 0) := by
  have hS : S = Finset.univ.filter (fun x : Fin 6 => x ∈ S) := by ext x; simp
  conv_lhs => rw [hS]
  rw [Finset.card_filter, Fin.sum_univ_six]

lemma overlapCount6_mask6 (E₁ E₂ : Finset (Fin 6)) :
    overlapCount6 (mask6 E₁) (mask6 E₂) = (E₁ ∩ E₂).card := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := bit6_mask6 E₁
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := bit6_mask6 E₂
  rw [card_fin6_eq (E₁ ∩ E₂)]
  dsimp only [overlapCount6]
  rw [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  have mul_ind : ∀ (x : Fin 6),
      (if x ∈ E₁ then 1 else 0) * (if x ∈ E₂ then 1 else 0) =
      (if x ∈ E₁ ∩ E₂ then 1 else 0) := by
    intro x
    by_cases hx1 : x ∈ E₁ <;> by_cases hx2 : x ∈ E₂ <;> simp [hx1, hx2]
  rw [mul_ind 0, mul_ind 1, mul_ind 2, mul_ind 3, mul_ind 4, mul_ind 5]

def embFin6 {k : ℕ} (hk : k ≤ 6) : Fin k ↪ Fin 6 :=
  ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
   fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

def maskK {k : ℕ} (hk : k ≤ 6) (E : Finset (Fin k)) : ℕ :=
  mask6 (E.map (embFin6 hk))

lemma maskK_inj {k : ℕ} (hk : k ≤ 6) : Function.Injective (maskK hk) := by
  intro E₁ E₂ h
  have hmap : E₁.map (embFin6 hk) = E₂.map (embFin6 hk) := mask6_inj h
  ext x
  have := Finset.ext_iff.mp hmap (embFin6 hk x)
  simpa using this

lemma overlapCount6_maskK {k : ℕ} (hk : k ≤ 6) (E₁ E₂ : Finset (Fin k)) :
    overlapCount6 (maskK hk E₁) (maskK hk E₂) = (E₁ ∩ E₂).card := by
  dsimp only [maskK]
  rw [overlapCount6_mask6, ← Finset.map_inter, Finset.card_map]

lemma maskK_lt {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ 6) (E : Finset (Fin k)) :
    maskK hk E < 2 ^ k := by
  have not_mem_ge : ∀ (j : Fin 6), k ≤ j.val → j ∉ E.map (embFin6 hk) := by
    intro j hj hmem
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi_eq⟩
    have hval : i.val = j.val := congrArg Fin.val hi_eq
    omega
  dsimp only [maskK, mask6]
  have h0 : (if (0 : Fin 6) ∈ E.map (embFin6 hk) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if (1 : Fin 6) ∈ E.map (embFin6 hk) then 2 else 0) ≤ 2 := by split_ifs <;> omega
  have h2 : (if (2 : Fin 6) ∈ E.map (embFin6 hk) then 4 else 0) ≤ 4 := by split_ifs <;> omega
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl
  · rw [if_neg (not_mem_ge 3 (by decide)), if_neg (not_mem_ge 4 (by decide)),
      if_neg (not_mem_ge 5 (by decide))]
    omega
  · have h3 : (if (3 : Fin 6) ∈ E.map (embFin6 hk) then 8 else 0) ≤ 8 := by split_ifs <;> omega
    rw [if_neg (not_mem_ge 4 (by decide)), if_neg (not_mem_ge 5 (by decide))]
    omega
  · have h3 : (if (3 : Fin 6) ∈ E.map (embFin6 hk) then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if (4 : Fin 6) ∈ E.map (embFin6 hk) then 16 else 0) ≤ 16 := by split_ifs <;> omega
    rw [if_neg (not_mem_ge 5 (by decide))]
    omega
  · have h3 : (if (3 : Fin 6) ∈ E.map (embFin6 hk) then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if (4 : Fin 6) ∈ E.map (embFin6 hk) then 16 else 0) ≤ 16 := by split_ifs <;> omega
    have h5 : (if (5 : Fin 6) ∈ E.map (embFin6 hk) then 32 else 0) ≤ 32 := by split_ifs <;> omega
    omega

lemma hypergraphColorable_of_walkConfigs {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    (hwalk : walkConfigs (List.range k) (twoPool k) (bigPool k) [] = true)
    {H : Finset (Finset (Fin k))} (hlin : IsLinearHypergraph k H) :
    HypergraphColorable k H := by
  have hk_pos : 0 < k := by omega
  let B : Finset ℕ := (H.filter (fun E => 3 ≤ E.card)).image (maskK hk6)
  have hB_compat : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → overlapCount6 m₁ m₂ ≤ 1 := by
    intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨E₁, hE₁, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨E₂, hE₂, rfl⟩
    have hEne : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
    rw [overlapCount6_maskK]
    exact hlin.2 E₁ (Finset.mem_filter.mp hE₁).1 E₂ (Finset.mem_filter.mp hE₂).1 hEne
  have hB_in_pool : ∀ x ∈ B, x ∈ ([] : List ℕ) ∨ x ∈ bigPool k := by
    intro x hx
    right
    rcases Finset.mem_image.mp hx with ⟨E, hE, rfl⟩
    obtain ⟨hEH, hE3⟩ := Finset.mem_filter.mp hE
    have hElt : E.card < k := (hlin.1 E hEH).2
    have hself : overlapCount6 (maskK hk6 E) (maskK hk6 E) = E.card := by
      rw [overlapCount6_maskK, Finset.inter_self]
    rw [bigPool, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, hself]
    exact ⟨maskK_lt hk3 hk6 E, hE3, by omega⟩
  have hpool_nodup : (bigPool k).Nodup := (List.nodup_range).filter _
  obtain ⟨chosenFinal, hcf_sub, hcf_cov, hleaf⟩ :=
    walkConfigs_sound hB_compat (bigPool k) [] (by simp) hB_in_pool (by simp) hpool_nodup hwalk
  dsimp only [checkLeaf] at hleaf
  let edges : List ℕ :=
    chosenFinal ++ (twoPool k).filter (fun e => chosenFinal.all (fun b => Nat.ble (overlapCount6 e b) 1))
  have hisSome : (searchColoring (List.range k) edges [] 0).isSome = true := hleaf
  rcases Option.isSome_iff_exists.mp hisSome with ⟨res, hres⟩
  have hcolors_lt : ∀ c ∈ List.range k, c < k := fun c hc => List.mem_range.mp hc
  have hv0 : ValidAssign k [] := ⟨by simp, by simp⟩
  obtain ⟨hres_valid, hres_cov⟩ := searchColoring_sound hcolors_lt edges [] 0 res hv0 hres
  have hH_in_edges : ∀ E ∈ H, maskK hk6 E ∈ edges := by
    intro E hE
    by_cases hE3 : 3 ≤ E.card
    · have hmB : maskK hk6 E ∈ B :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE, hE3⟩)
      exact List.mem_append_left _ (hcf_cov _ hmB)
    · have hE2 : E.card = 2 := by have := (hlin.1 E hE).1; omega
      apply List.mem_append_right
      rw [List.mem_filter]
      constructor
      · rw [twoPool, List.mem_filter, List.mem_range, Nat.beq_eq,
          overlapCount6_maskK, Finset.inter_self]
        exact ⟨maskK_lt hk3 hk6 E, hE2⟩
      · rw [List.all_eq_true]
        intro b hb
        rcases Finset.mem_image.mp (hcf_sub b hb) with ⟨E', hE', rfl⟩
        obtain ⟨hE'H, hE'3⟩ := Finset.mem_filter.mp hE'
        have hne : E ≠ E' := by intro h; subst h; omega
        rw [Nat.ble_eq, overlapCount6_maskK]
        exact hlin.2 E hE E' hE'H hne
  let colMask : ℕ → Fin k := fun m =>
    let c := lookupColor res m
    if hc : c < k then ⟨c, hc⟩ else ⟨0, hk_pos⟩
  have hcolMask_mem : ∀ m ∈ edges, (m, (colMask m).val) ∈ res := by
    intro m hm
    have hmem : (m, lookupColor res m) ∈ res := lookupColor_mem res m (hres_cov m (Or.inl hm))
    have hlt : lookupColor res m < k := hres_valid.1 _ hmem
    dsimp only [colMask]
    rw [dif_pos hlt]
    exact hmem
  refine ⟨fun E => colMask (maskK hk6 E), ?_⟩
  intro E₁ hE₁ E₂ hE₂ hne hnd
  have hm1 : (maskK hk6 E₁, (colMask (maskK hk6 E₁)).val) ∈ res :=
    hcolMask_mem _ (hH_in_edges E₁ hE₁)
  have hm2 : (maskK hk6 E₂, (colMask (maskK hk6 E₂)).val) ∈ res :=
    hcolMask_mem _ (hH_in_edges E₂ hE₂)
  have hm_ne : maskK hk6 E₁ ≠ maskK hk6 E₂ := fun h => hne (maskK_inj hk6 h)
  have hov : overlapCount6 (maskK hk6 E₁) (maskK hk6 E₂) ≠ 0 := by
    rw [overlapCount6_maskK]
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    have hpos : 0 < (E₁ ∩ E₂).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    omega
  have hval_ne := hres_valid.2 _ hm1 _ hm2 hm_ne hov
  exact fun h => hval_ne (congrArg Fin.val h)

lemma hypergraphColorable_le_six {k : ℕ} (hk3 : 3 ≤ k) (hk6 : k ≤ 6)
    {H : Finset (Finset (Fin k))} (hlin : IsLinearHypergraph k H) :
    HypergraphColorable k H := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl
  · exact hypergraphColorable_of_walkConfigs hk3 hk6 k3_all_ok hlin
  · exact hypergraphColorable_of_walkConfigs hk3 hk6 k4_all_ok hlin
  · exact hypergraphColorable_of_walkConfigs hk3 hk6 k5_all_ok hlin
  · exact hypergraphColorable_of_walkConfigs hk3 hk6 k6_all_ok hlin

/-! ### Section 3: Symmetric Pair-Coloring Tables and Single-Hub Regime (`7 ≤ k ≤ 10`) -/

lemma HypergraphColorable.equiv {k : ℕ} {H : Finset (Finset (Fin k))} (σ : Fin k ≃ Fin k)
    (hcol : HypergraphColorable k (H.image (fun E => E.image σ))) :
    HypergraphColorable k H := by
  rcases hcol with ⟨c', hc'⟩
  refine ⟨fun E => c' (E.image σ), ?_⟩
  intro E₁ hE₁ E₂ hE₂ hne hnd
  have hE₁' : E₁.image σ ∈ H.image (fun E => E.image σ) := Finset.mem_image_of_mem _ hE₁
  have hE₂' : E₂.image σ ∈ H.image (fun E => E.image σ) := Finset.mem_image_of_mem _ hE₂
  have hne' : E₁.image σ ≠ E₂.image σ := by
    intro heq
    apply hne
    ext x
    have hmem := Finset.ext_iff.mp heq (σ x)
    simpa [σ.injective.eq_iff] using hmem
  have hnd' : ¬ Disjoint (E₁.image σ) (E₂.image σ) := by
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.not_disjoint_iff.mpr ⟨σ x, Finset.mem_image_of_mem σ hx1,
      Finset.mem_image_of_mem σ hx2⟩
  exact hc' _ hE₁' _ hE₂' hne' hnd'

lemma isLinear_image_equiv {k : ℕ} {H : Finset (Finset (Fin k))} (σ : Fin k ≃ Fin k)
    (hlin : IsLinearHypergraph k H) :
    IsLinearHypergraph k (H.image (fun E => E.image σ)) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    rcases Finset.mem_image.mp hF with ⟨E, hE, rfl⟩
    rw [Finset.card_image_of_injective E σ.injective]
    exact hlin.1 E hE
  · intro F₁ hF₁ F₂ hF₂ hne
    rcases Finset.mem_image.mp hF₁ with ⟨E₁, hE₁, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨E₂, hE₂, rfl⟩
    have hEne : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
    have hinter : E₁.image σ ∩ E₂.image σ = (E₁ ∩ E₂).image σ := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
        have h12 : x₁ = x₂ := σ.injective hx_eq.symm
        subst h12
        exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ σ.injective]
    exact hlin.2 E₁ hE₁ E₂ hE₂ hEne

def prefixSet (k s : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun x : Fin k => x.val < s)

lemma prefixSet_card {k s : ℕ} (hs : s ≤ k) : (prefixSet k s).card = s := by
  let emb : Fin s ↪ Fin k :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have heq : prefixSet k s = Finset.univ.map emb := by
    ext x
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

lemma exists_equiv_prefixSet {k : ℕ} (E₀ : Finset (Fin k)) :
    ∃ σ : Fin k ≃ Fin k, E₀.image σ = prefixSet k E₀.card := by
  let s := E₀.card
  have hs : s ≤ k := by
    have h := Finset.card_le_card (Finset.subset_univ E₀)
    rwa [Finset.card_fin] at h
  let T₀ : Finset (Fin k) := prefixSet k s
  have hT₀_card : T₀.card = s := prefixSet_card hs
  have h1_card : Fintype.card ↥E₀ = Fintype.card ↥T₀ := by
    rw [Fintype.card_coe, Fintype.card_coe, hT₀_card]
  have h2_card : Fintype.card ↥(Finset.univ \ E₀) = Fintype.card ↥(Finset.univ \ T₀) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have c1 := card_sdiff_univ_fin E₀
    have c2 := card_sdiff_univ_fin T₀
    omega
  let e₁ : ↥E₀ ≃ ↥T₀ := Fintype.equivOfCardEq h1_card
  let e₂ : ↥(Finset.univ \ E₀) ≃ ↥(Finset.univ \ T₀) := Fintype.equivOfCardEq h2_card
  let toF : Fin k → Fin k := fun x =>
    if hx : x ∈ E₀ then (e₁ ⟨x, hx⟩).1
    else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  let invF : Fin k → Fin k := fun y =>
    if hy : y ∈ T₀ then (e₁.symm ⟨y, hy⟩).1
    else (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    by_cases hx : x ∈ E₀
    · rw [dif_pos hx, dif_pos (e₁ ⟨x, hx⟩).2]
      exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
    · have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ T₀ :=
        (Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      rw [dif_neg hx, dif_neg hnot]
      exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    by_cases hy : y ∈ T₀
    · rw [dif_pos hy, dif_pos (e₁.symm ⟨y, hy⟩).2]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    · have hnot : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ E₀ :=
        (Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      rw [dif_neg hy, dif_neg hnot]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩)
  let σ : Fin k ≃ Fin k := ⟨toF, invF, hleft, hright⟩
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    show toF x ∈ T₀
    dsimp only [toF]
    rw [dif_pos hx]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨invF y, ?_, hright y⟩
    dsimp only [invF]
    rw [dif_pos hy]
    exact (e₁.symm ⟨y, hy⟩).2

lemma eq_pair_min_max {k : ℕ} {e : Finset (Fin k)} (he : e.card = 2) :
    ∃ hne : e.Nonempty, e = {e.min' hne, e.max' hne} ∧ e.min' hne ≠ e.max' hne := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  let a := e.min' hne
  let b := e.max' hne
  have ha : a ∈ e := Finset.min'_mem e hne
  have hb : b ∈ e := Finset.max'_mem e hne
  have hab : a ≠ b := by
    intro heq
    have hsub : e ⊆ {a} := by
      intro x hx
      rw [Finset.mem_singleton]
      have h1 : a ≤ x := Finset.min'_le e x hx
      have h2 : x ≤ b := Finset.le_max' e x hx
      rw [← heq] at h2
      exact le_antisymm h2 h1
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle1
    omega
  have hpair_sub : ({a, b} : Finset (Fin k)) ⊆ e :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hpair_card : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
  have heq_set : ({a, b} : Finset (Fin k)) = e :=
    Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  exact ⟨hne, heq_set.symm, hab⟩

lemma exists_other_of_card_two {k : ℕ} {e : Finset (Fin k)} (he : e.card = 2) (i : Fin k) :
    ∃ j ∈ e, j ≠ i := by
  obtain ⟨hne, _, hab⟩ := eq_pair_min_max he
  by_cases hi : e.min' hne = i
  · refine ⟨e.max' hne, Finset.max'_mem e hne, ?_⟩
    intro h
    exact hab (hi.trans h.symm)
  · exact ⟨e.min' hne, Finset.min'_mem e hne, hi⟩

lemma symm_eval_min_max {k : ℕ} {α : Type} {f : Fin k → Fin k → α}
    (hsym : ∀ i j : Fin k, f i j = f j i)
    {e : Finset (Fin k)} (he : e.card = 2) (hne : e.Nonempty)
    {x y : Fin k} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    f (e.min' hne) (e.max' hne) = f x y := by
  obtain ⟨_, hpair, _⟩ := eq_pair_min_max he
  have hx' : x = e.min' hne ∨ x = e.max' hne := by
    have := hpair ▸ hx
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  have hy' : y = e.min' hne ∨ y = e.max' hne := by
    have := hpair ▸ hy
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact hsym _ _
  · exact absurd rfl hxy

def ValidSymmTable (k : ℕ) (inHub : Fin k → Bool) (c₀ : Fin k) (f : Fin k → Fin k → Fin k) : Prop :=
  (∀ i j : Fin k, f i j = f j i) ∧
  (∀ i j : Fin k, i ≠ j → (inHub i && inHub j) = false → (inHub i || inHub j) = true → f i j ≠ c₀) ∧
  (∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l →
    (inHub i && inHub j) = false → (inHub i && inHub l) = false → f i j ≠ f i l)

def validSymmTableB (k : ℕ) (inHub : Fin k → Bool) (c₀ : Fin k) (f : Fin k → Fin k → Fin k) : Bool :=
  let rng := List.finRange k
  rng.all (fun i => rng.all (fun j => Nat.beq (f i j).val (f j i).val)) &&
  rng.all (fun i => rng.all (fun j =>
    (Nat.beq i.val j.val) || (inHub i && inHub j) || !(inHub i || inHub j) ||
    !(Nat.beq (f i j).val c₀.val))) &&
  rng.all (fun i => rng.all (fun j => rng.all (fun l =>
    (Nat.beq i.val j.val) || (Nat.beq i.val l.val) || (Nat.beq j.val l.val) ||
    (inHub i && inHub j) || (inHub i && inHub l) ||
    !(Nat.beq (f i j).val (f i l).val))))

lemma validSymmTable_of_bool {k : ℕ} {inHub : Fin k → Bool} {c₀ : Fin k} {f : Fin k → Fin k → Fin k}
    (hb : validSymmTableB k inHub c₀ f = true) :
    ValidSymmTable k inHub c₀ f := by
  dsimp only [validSymmTableB] at hb
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    exact Fin.ext (Nat.beq_eq.mp hj)
  · intro i j hij hboth hor heq
    have hi := List.all_eq_true.mp h2 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have b1 : Nat.beq i.val j.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hij (Fin.ext h))
    have b2 : Nat.beq (f i j).val c₀.val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val heq)
    rw [b1, hboth, hor, b2] at hj
    simp at hj
  · intro i j l hij hil hjl hbij hbil heq
    have hi := List.all_eq_true.mp h3 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have hl := List.all_eq_true.mp hj l (List.mem_finRange l)
    have b1 : Nat.beq i.val j.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hij (Fin.ext h))
    have b2 : Nat.beq i.val l.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hil (Fin.ext h))
    have b3 : Nat.beq j.val l.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hjl (Fin.ext h))
    have b4 : Nat.beq (f i j).val (f i l).val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val heq)
    rw [b1, b2, b3, hbij, hbil, b4] at hl
    simp at hl

def StrongSymmTable (k : ℕ) (c₀ : Fin k) (f : Fin k → Fin k → Fin k) : Prop :=
  (∀ i j : Fin k, f i j = f j i) ∧
  (∀ i j : Fin k, f i j ≠ c₀) ∧
  (∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l → f i j ≠ f i l)

def strongSymmTableB (k : ℕ) (c₀ : Fin k) (f : Fin k → Fin k → Fin k) : Bool :=
  let rng := List.finRange k
  rng.all (fun i => rng.all (fun j => Nat.beq (f i j).val (f j i).val)) &&
  rng.all (fun i => rng.all (fun j => !(Nat.beq (f i j).val c₀.val))) &&
  rng.all (fun i => rng.all (fun j => rng.all (fun l =>
    (Nat.beq i.val j.val) || (Nat.beq i.val l.val) || (Nat.beq j.val l.val) ||
    !(Nat.beq (f i j).val (f i l).val))))

lemma strongSymmTable_of_bool {k : ℕ} {c₀ : Fin k} {f : Fin k → Fin k → Fin k}
    (hb : strongSymmTableB k c₀ f = true) :
    StrongSymmTable k c₀ f := by
  dsimp only [strongSymmTableB] at hb
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    exact Fin.ext (Nat.beq_eq.mp hj)
  · intro i j heq
    have hi := List.all_eq_true.mp h2 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have b1 : Nat.beq (f i j).val c₀.val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val heq)
    rw [b1] at hj
    simp at hj
  · intro i j l hij hil hjl heq
    have hi := List.all_eq_true.mp h3 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    have hl := List.all_eq_true.mp hj l (List.mem_finRange l)
    have b1 : Nat.beq i.val j.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hij (Fin.ext h))
    have b2 : Nat.beq i.val l.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hil (Fin.ext h))
    have b3 : Nat.beq j.val l.val = false :=
      (nat_beq_eq_false_iff _ _).mpr (fun h => hjl (Fin.ext h))
    have b4 : Nat.beq (f i j).val (f i l).val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val heq)
    rw [b1, b2, b3, b4] at hl
    simp at hl

lemma StrongSymmTable.toValid {k : ℕ} {c₀ : Fin k} {f : Fin k → Fin k → Fin k}
    (hs : StrongSymmTable k c₀ f) (inHub : Fin k → Bool) :
    ValidSymmTable k inHub c₀ f :=
  ⟨hs.1, fun i j _ _ _ => hs.2.1 i j, fun i j l hij hil hjl _ _ => hs.2.2 i j l hij hil hjl⟩

lemma singleHub_colorable_of_table {k : ℕ}
    {H : Finset (Finset (Fin k))} (hlin : IsLinearHypergraph k H)
    (E₀ : Finset (Fin k)) (hbig : H.filter (fun E => 3 ≤ E.card) ⊆ {E₀})
    (inHub : Fin k → Bool) (hinHub : ∀ i : Fin k, inHub i = true ↔ i ∈ E₀)
    (c₀ : Fin k) (f : Fin k → Fin k → Fin k)
    (htab : ValidSymmTable k inHub c₀ f)
    (hnot_sub : ∀ e ∈ H, e ≠ E₀ → ¬ e ⊆ E₀) :
    HypergraphColorable k H := by
  let c : Finset (Fin k) → Fin k := fun E =>
    if E = E₀ then c₀
    else if h : E.Nonempty then f (E.min' h) (E.max' h)
    else c₀
  have hcard2_of_ne : ∀ {e : Finset (Fin k)}, e ∈ H → e ≠ E₀ → e.card = 2 := by
    intro e he hne
    by_cases h3 : 3 ≤ e.card
    · have hmem : e ∈ ({E₀} : Finset (Finset (Fin k))) :=
        hbig (Finset.mem_filter.mpr ⟨he, h3⟩)
      exact absurd (Finset.mem_singleton.mp hmem) hne
    · have h2 := (hlin.1 e he).1
      omega
  have hnot_both : ∀ {e : Finset (Fin k)} {x y : Fin k},
      e ∈ H → e ≠ E₀ → x ∈ e → y ∈ e → x ≠ y → (inHub x && inHub y) = false := by
    intro e x y he hne hx hy hxy
    by_contra hboth
    have htrue : (inHub x && inHub y) = true := Bool.eq_true_of_not_eq_false hboth
    rw [Bool.and_eq_true] at htrue
    have hx0 : x ∈ E₀ := (hinHub x).mp htrue.1
    have hy0 : y ∈ E₀ := (hinHub y).mp htrue.2
    have he2 : e.card = 2 := hcard2_of_ne he hne
    have hpair_sub : ({x, y} : Finset (Fin k)) ⊆ e :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hpair_eq : ({x, y} : Finset (Fin k)) = e :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hxy, he2])
    apply hnot_sub e he hne
    rw [← hpair_eq]
    exact Finset.insert_subset_iff.mpr ⟨hx0, Finset.singleton_subset_iff.mpr hy0⟩
  refine ⟨c, ?_⟩
  intro E₁ hE₁ E₂ hE₂ hne hnd
  dsimp only [c]
  by_cases h1 : E₁ = E₀ <;> by_cases h2 : E₂ = E₀
  · exact absurd (h1.trans h2.symm) hne
  · rw [if_pos h1, if_neg h2]
    subst h1
    have hE₂_card : E₂.card = 2 := hcard2_of_ne hE₂ h2
    have hE₂_ne : E₂.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hE₂_ne]
    obtain ⟨i, hi0, hi2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨j, hj2, hji⟩ := exists_other_of_card_two hE₂_card i
    rw [symm_eval_min_max htab.1 hE₂_card hE₂_ne hi2 hj2 hji.symm]
    have hnb := hnot_both hE₂ h2 hi2 hj2 hji.symm
    have hor : (inHub i || inHub j) = true := Bool.or_eq_true _ _ |>.mpr (Or.inl ((hinHub i).mpr hi0))
    exact (htab.2.1 i j hji.symm hnb hor).symm
  · rw [if_neg h1, if_pos h2]
    subst h2
    have hE₁_card : E₁.card = 2 := hcard2_of_ne hE₁ h1
    have hE₁_ne : E₁.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hE₁_ne]
    obtain ⟨i, hi1, hi0⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨j, hj1, hji⟩ := exists_other_of_card_two hE₁_card i
    rw [symm_eval_min_max htab.1 hE₁_card hE₁_ne hi1 hj1 hji.symm]
    have hnb := hnot_both hE₁ h1 hi1 hj1 hji.symm
    have hor : (inHub i || inHub j) = true := Bool.or_eq_true _ _ |>.mpr (Or.inl ((hinHub i).mpr hi0))
    exact htab.2.1 i j hji.symm hnb hor
  · rw [if_neg h1, if_neg h2]
    have hE₁_card : E₁.card = 2 := hcard2_of_ne hE₁ h1
    have hE₂_card : E₂.card = 2 := hcard2_of_ne hE₂ h2
    have hE₁_ne : E₁.Nonempty := Finset.card_pos.mp (by omega)
    have hE₂_ne : E₂.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hE₁_ne, dif_pos hE₂_ne]
    obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨j, hj1, hji⟩ := exists_other_of_card_two hE₁_card i
    obtain ⟨l, hl2, hli⟩ := exists_other_of_card_two hE₂_card i
    have hjl : j ≠ l := by
      intro heq
      subst heq
      have hp1 : ({i, j} : Finset (Fin k)) = E₁ :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hi1, Finset.singleton_subset_iff.mpr hj1⟩)
          (by rw [Finset.card_pair hji.symm, hE₁_card])
      have hp2 : ({i, j} : Finset (Fin k)) = E₂ :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hi2, Finset.singleton_subset_iff.mpr hl2⟩)
          (by rw [Finset.card_pair hji.symm, hE₂_card])
      exact hne (hp1.symm.trans hp2)
    rw [symm_eval_min_max htab.1 hE₁_card hE₁_ne hi1 hj1 hji.symm,
      symm_eval_min_max htab.1 hE₂_card hE₂_ne hi2 hl2 hli.symm]
    exact htab.2.2 i j l hji.symm hli.symm hjl
      (hnot_both hE₁ h1 hi1 hj1 hji.symm)
      (hnot_both hE₂ h2 hi2 hl2 hli.symm)

def c2EvenVal (k i j : ℕ) : ℕ :=
  if Nat.beq i (k - 1) then (2 * j) % (k - 1)
  else if Nat.beq j (k - 1) then (2 * i) % (k - 1)
  else (i + j) % (k - 1)

def c2Even8 (i j : Fin 8) : Fin 8 := ⟨(c2EvenVal 8 i.val j.val) % 8, Nat.mod_lt _ (by decide)⟩
def c2Even10 (i j : Fin 10) : Fin 10 := ⟨(c2EvenVal 10 i.val j.val) % 10, Nat.mod_lt _ (by decide)⟩

def c2Add (k : ℕ) (hk : 0 < k) (i j : Fin k) : Fin k :=
  ⟨(i.val + j.val) % k, Nat.mod_lt _ hk⟩

def c2SmallRemVal (k s i j : ℕ) : ℕ :=
  if Nat.blt i s && Nat.ble s j then (i + (j - s)) % s
  else if Nat.ble s i && Nat.blt j s then (j + (i - s)) % s
  else if Nat.ble s i && Nat.ble s j then s + ((i - s) + (j - s)) % (k - s)
  else 0

def c2SmallRem (k : ℕ) (hk : 0 < k) (s : ℕ) (i j : Fin k) : Fin k :=
  ⟨(c2SmallRemVal k s i.val j.val) % k, Nat.mod_lt _ hk⟩

def tableLookup (k : ℕ) (hk : 0 < k) (rows : List (List ℕ)) (i j : Fin k) : Fin k :=
  ⟨((rows.getD i.val []).getD j.val 0) % k, Nat.mod_lt _ hk⟩

def rows7_3 : List (List ℕ) :=
  [[0, 0, 0, 3, 4, 5, 6],
   [0, 0, 0, 4, 3, 6, 5],
   [0, 0, 0, 5, 6, 3, 4],
   [3, 4, 5, 0, 0, 1, 2],
   [4, 3, 6, 0, 0, 2, 1],
   [5, 6, 3, 1, 2, 0, 0],
   [6, 5, 4, 2, 1, 0, 0]]

def rows9_3 : List (List ℕ) :=
  [[0, 0, 0, 5, 6, 3, 4, 7, 8],
   [0, 0, 0, 6, 5, 7, 8, 1, 2],
   [0, 0, 0, 7, 8, 4, 3, 2, 1],
   [5, 6, 7, 0, 0, 1, 2, 3, 4],
   [6, 5, 8, 0, 0, 2, 1, 4, 3],
   [3, 7, 4, 1, 2, 0, 0, 5, 6],
   [4, 8, 3, 2, 1, 0, 0, 6, 5],
   [7, 1, 2, 3, 4, 5, 6, 0, 0],
   [8, 2, 1, 4, 3, 6, 5, 0, 0]]

def rows9_4 : List (List ℕ) :=
  [[0, 0, 0, 0, 4, 3, 6, 5, 1],
   [0, 0, 0, 0, 5, 6, 3, 7, 8],
   [0, 0, 0, 0, 6, 5, 8, 4, 7],
   [0, 0, 0, 0, 7, 8, 4, 3, 2],
   [4, 5, 6, 7, 0, 0, 1, 2, 3],
   [3, 6, 5, 8, 0, 0, 2, 1, 4],
   [6, 3, 8, 4, 1, 2, 0, 0, 5],
   [5, 7, 4, 3, 2, 1, 0, 0, 6],
   [1, 8, 7, 2, 3, 4, 5, 6, 0]]

lemma even8_ok : StrongSymmTable 8 ⟨7, by decide⟩ c2Even8 :=
  strongSymmTable_of_bool (by decide)
lemma even10_ok : StrongSymmTable 10 ⟨9, by decide⟩ c2Even10 :=
  strongSymmTable_of_bool (by decide)

lemma add7_ok : ValidSymmTable 7 (fun _ => false) ⟨0, by decide⟩ (c2Add 7 (by decide)) :=
  validSymmTable_of_bool (by decide)
lemma add9_ok : ValidSymmTable 9 (fun _ => false) ⟨0, by decide⟩ (c2Add 9 (by decide)) :=
  validSymmTable_of_bool (by decide)

lemma tab7_3_ok : ValidSymmTable 7 (fun i => Nat.blt i.val 3) ⟨0, by decide⟩
    (tableLookup 7 (by decide) rows7_3) := validSymmTable_of_bool (by decide)
lemma rem7_4_ok : ValidSymmTable 7 (fun i => Nat.blt i.val 4) ⟨4, by decide⟩
    (c2SmallRem 7 (by decide) 4) := validSymmTable_of_bool (by decide)
lemma rem7_5_ok : ValidSymmTable 7 (fun i => Nat.blt i.val 5) ⟨5, by decide⟩
    (c2SmallRem 7 (by decide) 5) := validSymmTable_of_bool (by decide)
lemma rem7_6_ok : ValidSymmTable 7 (fun i => Nat.blt i.val 6) ⟨6, by decide⟩
    (c2SmallRem 7 (by decide) 6) := validSymmTable_of_bool (by decide)

lemma tab9_3_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 3) ⟨0, by decide⟩
    (tableLookup 9 (by decide) rows9_3) := validSymmTable_of_bool (by decide)
lemma tab9_4_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 4) ⟨0, by decide⟩
    (tableLookup 9 (by decide) rows9_4) := validSymmTable_of_bool (by decide)
lemma rem9_5_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 5) ⟨5, by decide⟩
    (c2SmallRem 9 (by decide) 5) := validSymmTable_of_bool (by decide)
lemma rem9_6_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 6) ⟨6, by decide⟩
    (c2SmallRem 9 (by decide) 6) := validSymmTable_of_bool (by decide)
lemma rem9_7_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 7) ⟨7, by decide⟩
    (c2SmallRem 9 (by decide) 7) := validSymmTable_of_bool (by decide)
lemma rem9_8_ok : ValidSymmTable 9 (fun i => Nat.blt i.val 8) ⟨8, by decide⟩
    (c2SmallRem 9 (by decide) 8) := validSymmTable_of_bool (by decide)

lemma not_sub_hub_of_mem {k : ℕ} {H : Finset (Finset (Fin k))}
    (hlin : IsLinearHypergraph k H) {E₀ : Finset (Fin k)} (hE₀ : E₀ ∈ H) :
    ∀ e ∈ H, e ≠ E₀ → ¬ e ⊆ E₀ := by
  intro e he hne hsub
  have he2 : 2 ≤ e.card := (hlin.1 e he).1
  have hinter : e ∩ E₀ = e := Finset.inter_eq_left.mpr hsub
  have hle1 := hlin.2 e he E₀ hE₀ hne
  rw [hinter] at hle1
  omega

lemma not_sub_empty {k : ℕ} {H : Finset (Finset (Fin k))}
    (hlin : IsLinearHypergraph k H) :
    ∀ e ∈ H, e ≠ (∅ : Finset (Fin k)) → ¬ e ⊆ ∅ := by
  intro e he _ hsub
  have he2 : 2 ≤ e.card := (hlin.1 e he).1
  have hempty : e = ∅ := Finset.subset_empty.mp hsub
  subst hempty
  simp at he2

lemma even_singleHub_colorable {k : ℕ} {H : Finset (Finset (Fin k))}
    (hlin : IsLinearHypergraph k H)
    (hhub : (H.filter (fun E => 3 ≤ E.card)).card ≤ 1)
    {c₀ : Fin k} {f : Fin k → Fin k → Fin k} (hs : StrongSymmTable k c₀ f) :
    HypergraphColorable k H := by
  let B := H.filter (fun E => 3 ≤ E.card)
  by_cases hB : B.Nonempty
  · obtain ⟨E₀, hE₀B⟩ := hB
    have hsub : B ⊆ {E₀} := by
      intro E hE
      rw [Finset.mem_singleton]
      exact Finset.card_le_one.mp hhub E hE E₀ hE₀B
    exact singleHub_colorable_of_table hlin E₀ hsub (fun i => decide (i ∈ E₀))
      (fun i => decide_eq_true_iff) c₀ f (hs.toValid _)
      (not_sub_hub_of_mem hlin (Finset.mem_filter.mp hE₀B).1)
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hsub : B ⊆ {∅} := by rw [hB]; exact Finset.empty_subset _
    exact singleHub_colorable_of_table hlin ∅ hsub (fun _ => false)
      (fun i => by simp) c₀ f (hs.toValid _) (not_sub_empty hlin)

lemma prefixSet_mem_blt {k s : ℕ} (i : Fin k) :
    Nat.blt i.val s = true ↔ i ∈ prefixSet k s := by
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.blt_eq]

lemma odd7_singleHub_colorable {H : Finset (Finset (Fin 7))}
    (hlin : IsLinearHypergraph 7 H)
    (hhub : (H.filter (fun E => 3 ≤ E.card)).card ≤ 1) :
    HypergraphColorable 7 H := by
  let B := H.filter (fun E => 3 ≤ E.card)
  by_cases hB : B.Nonempty
  · obtain ⟨E₀, hE₀B⟩ := hB
    obtain ⟨hE₀H, hE₀3⟩ := Finset.mem_filter.mp hE₀B
    have hE₀lt : E₀.card < 7 := (hlin.1 E₀ hE₀H).2
    obtain ⟨σ, hσ⟩ := exists_equiv_prefixSet E₀
    apply HypergraphColorable.equiv σ
    let H' := H.image (fun E => E.image σ)
    have hlin' : IsLinearHypergraph 7 H' := isLinear_image_equiv σ hlin
    have hE₀' : prefixSet 7 E₀.card ∈ H' := by
      rw [← hσ]; exact Finset.mem_image_of_mem _ hE₀H
    have hsub' : H'.filter (fun E => 3 ≤ E.card) ⊆ {prefixSet 7 E₀.card} := by
      intro F hF
      obtain ⟨hFH', hF3⟩ := Finset.mem_filter.mp hF
      rcases Finset.mem_image.mp hFH' with ⟨E, hEH, rfl⟩
      rw [Finset.card_image_of_injective E σ.injective] at hF3
      have hEB : E ∈ B := Finset.mem_filter.mpr ⟨hEH, hF3⟩
      have hEE₀ : E = E₀ := Finset.card_le_one.mp hhub E hEB E₀ hE₀B
      rw [Finset.mem_singleton, hEE₀, hσ]
    rcases (by omega : E₀.card = 3 ∨ E₀.card = 4 ∨ E₀.card = 5 ∨ E₀.card = 6) with
      hs | hs | hs | hs
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 7 3) hsub' _ prefixSet_mem_blt
        _ _ tab7_3_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 7 4) hsub' _ prefixSet_mem_blt
        _ _ rem7_4_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 7 5) hsub' _ prefixSet_mem_blt
        _ _ rem7_5_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 7 6) hsub' _ prefixSet_mem_blt
        _ _ rem7_6_ok (not_sub_hub_of_mem hlin' hE₀')
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hsub : B ⊆ {∅} := by rw [hB]; exact Finset.empty_subset _
    exact singleHub_colorable_of_table hlin ∅ hsub (fun _ => false)
      (fun i => by simp) _ _ add7_ok (not_sub_empty hlin)

lemma odd9_singleHub_colorable {H : Finset (Finset (Fin 9))}
    (hlin : IsLinearHypergraph 9 H)
    (hhub : (H.filter (fun E => 3 ≤ E.card)).card ≤ 1) :
    HypergraphColorable 9 H := by
  let B := H.filter (fun E => 3 ≤ E.card)
  by_cases hB : B.Nonempty
  · obtain ⟨E₀, hE₀B⟩ := hB
    obtain ⟨hE₀H, hE₀3⟩ := Finset.mem_filter.mp hE₀B
    have hE₀lt : E₀.card < 9 := (hlin.1 E₀ hE₀H).2
    obtain ⟨σ, hσ⟩ := exists_equiv_prefixSet E₀
    apply HypergraphColorable.equiv σ
    let H' := H.image (fun E => E.image σ)
    have hlin' : IsLinearHypergraph 9 H' := isLinear_image_equiv σ hlin
    have hE₀' : prefixSet 9 E₀.card ∈ H' := by
      rw [← hσ]; exact Finset.mem_image_of_mem _ hE₀H
    have hsub' : H'.filter (fun E => 3 ≤ E.card) ⊆ {prefixSet 9 E₀.card} := by
      intro F hF
      obtain ⟨hFH', hF3⟩ := Finset.mem_filter.mp hF
      rcases Finset.mem_image.mp hFH' with ⟨E, hEH, rfl⟩
      rw [Finset.card_image_of_injective E σ.injective] at hF3
      have hEB : E ∈ B := Finset.mem_filter.mpr ⟨hEH, hF3⟩
      have hEE₀ : E = E₀ := Finset.card_le_one.mp hhub E hEB E₀ hE₀B
      rw [Finset.mem_singleton, hEE₀, hσ]
    rcases (by omega : E₀.card = 3 ∨ E₀.card = 4 ∨ E₀.card = 5 ∨ E₀.card = 6 ∨
        E₀.card = 7 ∨ E₀.card = 8) with hs | hs | hs | hs | hs | hs
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 3) hsub' _ prefixSet_mem_blt
        _ _ tab9_3_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 4) hsub' _ prefixSet_mem_blt
        _ _ tab9_4_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 5) hsub' _ prefixSet_mem_blt
        _ _ rem9_5_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 6) hsub' _ prefixSet_mem_blt
        _ _ rem9_6_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 7) hsub' _ prefixSet_mem_blt
        _ _ rem9_7_ok (not_sub_hub_of_mem hlin' hE₀')
    · rw [hs] at hE₀' hsub'
      exact singleHub_colorable_of_table hlin' (prefixSet 9 8) hsub' _ prefixSet_mem_blt
        _ _ rem9_8_ok (not_sub_hub_of_mem hlin' hE₀')
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hsub : B ⊆ {∅} := by rw [hB]; exact Finset.empty_subset _
    exact singleHub_colorable_of_table hlin ∅ hsub (fun _ => false)
      (fun i => by simp) _ _ add9_ok (not_sub_empty hlin)

/-! ### Section 4: Final Assembly of `H1` -/

theorem h1_proof :
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1.H1 := by
  intro V _ k C hk3 hk10 hcard hint hcov _ hnsun hregime
  have hk_pos : 0 < k := by omega
  have hlin : IsLinearHypergraph k (dualHypergraph C) := dualHypergraph_isLinear C hint hnsun
  apply colorable_of_dualHypergraph hk_pos C hcard hint hcov
  by_cases hk6 : k ≤ 6
  · exact hypergraphColorable_le_six hk3 hk6 hlin
  · rcases hregime with hk6' | hhubs
    · exact absurd hk6' hk6
    · have hhub_dual : ((dualHypergraph C).filter (fun E => 3 ≤ E.card)).card ≤ 1 := by
        rw [dualHypergraph_hubs_card C hint]
        exact hhubs
      rcases (by omega : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) with rfl | rfl | rfl | rfl
      · exact odd7_singleHub_colorable hlin hhub_dual
      · exact even_singleHub_colorable hlin hhub_dual even8_ok
      · exact odd9_singleHub_colorable hlin hhub_dual
      · exact even_singleHub_colorable hlin hhub_dual even10_ok

end EFLProof

theorem OMA.solution : OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R1_H1_R1.H1 :=
  EFLProof.h1_proof
