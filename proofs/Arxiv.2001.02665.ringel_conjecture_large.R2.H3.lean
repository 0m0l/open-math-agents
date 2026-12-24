-- Formalizes Section 7 of Richard Montgomery, Alexey Pokrovskiy, and Benny Sudakov, A proof of Ringel’s Conjecture, arXiv:2001.02665, DOI 10.1007/s00039-021-00576-2.
-- Credit: @MBimrose
import OMAReductions.R_Arxiv_2001_02665_ringel_conjecture_large_R2
import Mathlib

/-
Ringel R2.H3 unconditional formalization candidate.

Self-contained original formalization assembled from the H3 leaf-partition,
leaf-attachment, slot-embedding, large-hub and low-risk assembly components.
The root theorem below is the unconditional H3 target.
-/



-- ===== BEGIN H3_leaf_partition.lean =====


/-!
 MPS Case C (Ringel R2.H3) pruned-core leaf partition structure

Self-contained structural facts about the pruned core of a tree in the MPS
Case C reduction.  The definitions mirror the reduction's `leafNeighbours` and
`prunedCore`, and the results expose:

* the equivalence between being outside the core and being a leaf adjacent to
  a hub (a vertex with at least `L^4` leaf-neighbours);
* disjointness of the leaf-neighbour stars of distinct hubs and the resulting
  exact partition identity for the complement of the core;
* nonemptiness of the core and the fact that the induced graph on the core is
  a tree;
* the hub counting bounds `|Hubs| * L^4 ≤ n` and `|Hubs| * (8L) ≤ n/100`.
-/

namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2
namespace H3LeafPartition

open SimpleGraph
open scoped BigOperators

/-- The MPS scale `L(n) = 2^{⌊√(log₂ n)⌋}`. -/
abbrev h3L (n : ℕ) : ℕ := 2 ^ Nat.sqrt (Nat.log 2 n)

/-- Degree alias avoiding a `DecidableRel` argument in theorem statements. -/
noncomputable def h3Degree {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : ℕ := by
  classical
  exact T.degree v

/-- Leaf neighbours of `v`: neighbours of `v` having degree one. -/
noncomputable def h3LeafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => T.Adj v u ∧ T.degree u = 1)

/-- The pruned core: vertices that are not leaves adjacent to a vertex with at
least `L^4` leaf-neighbours. -/
noncomputable def h3Core {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun w =>
    ¬ (T.degree w = 1 ∧ ∃ v, T.Adj v w ∧
      (h3L n) ^ 4 ≤ (h3LeafNbrs T v).card))

/-- Hubs: vertices with at least `L^4` leaf-neighbours. -/
noncomputable def h3Hubs {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun v => (h3L n) ^ 4 ≤ (h3LeafNbrs T v).card)

/-- Case C: the pruned core has at most `n/100` vertices. -/
def h3CaseC {n : ℕ} (T : SimpleGraph (Fin (n + 1))) : Prop :=
  (h3Core T).card ≤ n / 100

/-  Basic membership and degree facts -/

lemma mem_h3LeafNbrs {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {u v : Fin (n + 1)} :
    u ∈ h3LeafNbrs T v ↔ T.Adj v u ∧ h3Degree T u = 1 := by
  classical
  simp [h3LeafNbrs, h3Degree]

lemma mem_h3Core {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} :
    w ∈ h3Core T ↔
      ¬ (h3Degree T w = 1 ∧
        ∃ v, T.Adj v w ∧ (h3L n) ^ 4 ≤ (h3LeafNbrs T v).card) := by
  classical
  simp [h3Core, h3Degree]

lemma mem_h3Hubs {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {v : Fin (n + 1)} :
    v ∈ h3Hubs T ↔ (h3L n) ^ 4 ≤ (h3LeafNbrs T v).card := by
  classical
  simp [h3Hubs]

lemma leafNbrs_adj {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {u v : Fin (n + 1)} (h : u ∈ h3LeafNbrs T v) : T.Adj v u :=
  ((mem_h3LeafNbrs).mp h).1

lemma leafNbrs_degree {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {u v : Fin (n + 1)} (h : u ∈ h3LeafNbrs T v) : h3Degree T u = 1 :=
  ((mem_h3LeafNbrs).mp h).2

/-- A degree-one vertex has a unique neighbour. -/
lemma adj_eq_of_degree_one {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w a b : Fin (n + 1)} (hdeg : h3Degree T w = 1)
    (ha : T.Adj w a) (hb : T.Adj w b) : a = b := by
  classical
  have hdeg' : T.degree w = 1 := by
    simpa [h3Degree] using hdeg
  obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg'
  exact (huniq a ha).trans (huniq b hb).symm

/-- The leaf-neighbour sets of distinct vertices are disjoint. -/
lemma h3LeafNbrs_disjoint {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {v v' : Fin (n + 1)} (hv : v ≠ v') :
    Disjoint (h3LeafNbrs T v) (h3LeafNbrs T v') := by
  classical
  rw [Finset.disjoint_left]
  intro w hw hw'
  have h1 := leafNbrs_adj hw
  have h2 := leafNbrs_adj hw'
  have hdeg := leafNbrs_degree hw
  exact hv (adj_eq_of_degree_one hdeg h1.symm h2.symm)

/-  Scale arithmetic -/

lemma h3L_ge_16384 {n : ℕ} (hn : 2 ^ 196 ≤ n) : 16384 ≤ h3L n := by
  have hlog : 196 ≤ Nat.log 2 n := by
    have h := Nat.log_mono (b := 2) (c := 2) (m := 2 ^ 196) (n := n)
      (by norm_num) (le_refl 2) hn
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hsqrt : 14 ≤ Nat.sqrt (Nat.log 2 n) := by
    rw [Nat.le_sqrt]
    omega
  have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ Nat.sqrt (Nat.log 2 n) :=
    Nat.pow_le_pow_right (by norm_num) hsqrt
  norm_num at hpow ⊢
  exact hpow

lemma h3L_four_ge_two {n : ℕ} (hn : 2 ^ 196 ≤ n) : 2 ≤ (h3L n) ^ 4 := by
  have hL := h3L_ge_16384 hn
  have h2 : 2 ≤ h3L n := by omega
  have hpow := Nat.pow_le_pow_left h2 4
  norm_num at hpow
  omega

/-  Hubs inside the core and the core complement equivalence -/

/-- Every hub belongs to the pruned core. -/
lemma h3Hubs_subset_core {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) : h3Hubs T ⊆ h3Core T := by
  classical
  intro v hv
  rw [mem_h3Hubs] at hv
  rw [mem_h3Core]
  rintro ⟨hdegv, w, hAdjwv, _⟩
  have hsub : h3LeafNbrs T v ⊆ {w} := by
    intro u hu
    have hadj := leafNbrs_adj hu
    have huw : u = w :=
      adj_eq_of_degree_one hdegv hadj hAdjwv.symm
    simpa using huw
  have hcardle : (h3LeafNbrs T v).card ≤ 1 := by
    calc
      (h3LeafNbrs T v).card ≤ ({w} : Finset (Fin (n + 1))).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton w
  have hle : (h3L n) ^ 4 ≤ 1 := le_trans hv hcardle
  have hge := h3L_four_ge_two hn
  omega

/-- A vertex lies outside the core exactly when it is a leaf neighbour of a hub. -/
lemma mem_compl_core_iff {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} :
    w ∉ h3Core T ↔ ∃ v ∈ h3Hubs T, w ∈ h3LeafNbrs T v := by
  classical
  have hiff : w ∉ h3Core T ↔
      (h3Degree T w = 1 ∧
        ∃ v, T.Adj v w ∧ (h3L n) ^ 4 ≤ (h3LeafNbrs T v).card) := by
    rw [mem_h3Core]
    simp
  constructor
  · intro hw
    obtain ⟨hdegw, v, hadj, hlarge⟩ := hiff.mp hw
    exact ⟨v, (mem_h3Hubs).mpr hlarge, (mem_h3LeafNbrs).mpr ⟨hadj, hdegw⟩⟩
  · rintro ⟨v, hv, hwleaf⟩
    rw [hiff]
    rw [mem_h3Hubs] at hv
    exact ⟨leafNbrs_degree hwleaf, v, leafNbrs_adj hwleaf, hv⟩

/-- Every vertex outside the core is a leaf (has degree one). -/
lemma degree_eq_one_of_not_mem_core {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} (hw : w ∉ h3Core T) : h3Degree T w = 1 := by
  obtain ⟨v, -, hwleaf⟩ := (mem_compl_core_iff).mp hw
  exact leafNbrs_degree hwleaf

/-  Partition of the complement of the core -/

/-- The complement of the core is the disjoint union of the hub leaf-stars. -/
theorem compl_core_eq_biUnion_hubs {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    Finset.univ \ h3Core T =
      (h3Hubs T).biUnion (h3LeafNbrs T) := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact mem_compl_core_iff

/-- Exact count of non-core vertices by summing hub leaf-neighbour counts. -/
theorem sum_leafNbrs_hubs {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    ∑ v ∈ h3Hubs T, (h3LeafNbrs T v).card =
      n + 1 - (h3Core T).card := by
  classical
  have hdisj : (↑(h3Hubs T) : Set (Fin (n + 1))).PairwiseDisjoint
      (h3LeafNbrs T) := by
    intro x _ y _ hxy
    exact h3LeafNbrs_disjoint hxy
  have hcard_bunion :
      ((h3Hubs T).biUnion (h3LeafNbrs T)).card =
        ∑ v ∈ h3Hubs T, (h3LeafNbrs T v).card :=
    Finset.card_biUnion hdisj
  have hcard_sdiff : (Finset.univ \ h3Core T).card =
      n + 1 - (h3Core T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.card_univ]
  rw [← hcard_bunion, ← compl_core_eq_biUnion_hubs, hcard_sdiff]

/-  Nonemptiness and induced tree on the core -/

/-- The pruned core is nonempty. -/
theorem h3Core_nonempty {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) : (h3Core T).Nonempty := by
  classical
  by_cases hhub : (h3Hubs T).Nonempty
  · obtain ⟨v, hv⟩ := hhub
    exact ⟨v, h3Hubs_subset_core hn hv⟩
  · refine ⟨0, ?_⟩
    rw [mem_h3Core]
    rintro ⟨_, v, _, hlarge⟩
    exact hhub ⟨v, (mem_h3Hubs).mpr hlarge⟩

/-- The graph induced by `T` on the pruned core. -/
abbrev h3CoreGraph {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    SimpleGraph {v : Fin (n + 1) // v ∈ h3Core T} :=
  T.induce {v | v ∈ h3Core T}

/-- The induced subgraph on the pruned core of a tree is a tree. -/
theorem h3CoreGraph_isTree {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hT : T.IsTree) (hn : 2 ^ 196 ≤ n) :
    (h3CoreGraph T).IsTree := by
  classical
  have hne : Nonempty {v : Fin (n + 1) // v ∈ h3Core T} := by
    obtain ⟨v, hv⟩ := h3Core_nonempty (T := T) hn
    exact ⟨⟨v, hv⟩⟩
  have hpre : (h3CoreGraph T).Preconnected := by
    apply hT.connected.preconnected.induce_of_degree_eq_one
      (s := {v | v ∈ h3Core T})
    intro v hv
    have hvc : v ∉ h3Core T := hv
    have hdeg := degree_eq_one_of_not_mem_core (T := T) hvc
    intro a ha b hb
    rw [SimpleGraph.mem_neighborSet] at ha hb
    exact adj_eq_of_degree_one hdeg ha hb
  refine SimpleGraph.IsTree.mk ?_ ?_
  · exact SimpleGraph.Connected.mk (nonempty := hne) hpre
  · exact hT.isAcyclic.induce {v | v ∈ h3Core T}

/-  Counting bounds on hubs -/

/-- `|Hubs| * L^4 ≤ n`. -/
theorem h3Hubs_card_mul_L4_le {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) :
    (h3Hubs T).card * (h3L n) ^ 4 ≤ n := by
  classical
  have hsum := sum_leafNbrs_hubs (T := T) (n := n)
  have hsum_ge : (h3Hubs T).card * (h3L n) ^ 4 ≤
      ∑ v ∈ h3Hubs T, (h3LeafNbrs T v).card := by
    have hconst : ∑ v ∈ h3Hubs T, (h3L n) ^ 4 =
        (h3Hubs T).card * (h3L n) ^ 4 := by
      simp [Finset.sum_const]
    rw [← hconst]
    exact Finset.sum_le_sum fun v hv => (mem_h3Hubs).mp hv
  have hcore_pos : 1 ≤ (h3Core T).card :=
    Finset.card_pos.mpr (h3Core_nonempty (T := T) hn)
  calc
    (h3Hubs T).card * (h3L n) ^ 4
        ≤ ∑ v ∈ h3Hubs T, (h3LeafNbrs T v).card := hsum_ge
    _ = n + 1 - (h3Core T).card := hsum
    _ ≤ n := by omega

/-- For `L ≥ 16384`, the hubs occupy at most `n/100` of the scaled budget:
`|Hubs| * (8L) ≤ n/100`. -/
theorem h3Hubs_card_mul_eight_L_le_div {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) (hL : 16384 ≤ h3L n) :
    (h3Hubs T).card * (8 * h3L n) ≤ n / 100 := by
  have hL3 : (800 : ℕ) ≤ (h3L n) ^ 3 := by
    have hpow3 : (16384 : ℕ) ^ 3 ≤ (h3L n) ^ 3 :=
      Nat.pow_le_pow_left hL 3
    have h16384 : (16384 : ℕ) ≤ (16384 : ℕ) ^ 3 := by norm_num
    omega
  have h800L : 800 * h3L n ≤ (h3L n) ^ 4 := by
    calc
      800 * h3L n ≤ (h3L n) ^ 3 * h3L n := Nat.mul_le_mul_right _ hL3
      _ = (h3L n) ^ 4 := by ring
  have hmain : (h3Hubs T).card * (800 * h3L n) ≤ n := by
    calc
      (h3Hubs T).card * (800 * h3L n)
          ≤ (h3Hubs T).card * (h3L n) ^ 4 :=
            Nat.mul_le_mul_left _ h800L
      _ ≤ n := h3Hubs_card_mul_L4_le (T := T) hn
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hcomm : ((h3Hubs T).card * (8 * h3L n)) * 100 =
      (h3Hubs T).card * (800 * h3L n) := by ring
  rw [hcomm]
  exact hmain

/-- The same bound with `L ≥ 16384` derived automatically from `n ≥ 2^196`. -/
theorem h3Hubs_card_mul_eight_L_le_div' {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) :
    (h3Hubs T).card * (8 * h3L n) ≤ n / 100 :=
  h3Hubs_card_mul_eight_L_le_div (T := T) hn (h3L_ge_16384 hn)

/-  Case C core-size bounds -/

lemma h3CaseC_iff {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    h3CaseC T ↔ (h3Core T).card ≤ n / 100 := Iff.rfl

lemma core_card_le_n_div_100 {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (h : h3CaseC T) : (h3Core T).card ≤ n / 100 := h

/-- Under Case C, the complement has at least `n + 1 - n/100` vertices. -/
lemma caseC_compl_card_ge {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (h : h3CaseC T) : n + 1 - n / 100 ≤ n + 1 - (h3Core T).card := by
  exact Nat.sub_le_sub_left h (n + 1)

end H3LeafPartition
end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

-- ===== END H3_leaf_partition.lean =====


-- ===== BEGIN H3_structure.lean =====


/-!
 Structure of the pruned core and rainbow bridge for Ringel `R2.H3`

Self-contained (imports only the target reduction and Mathlib).  It provides:

* local copies of the MPS Section 7 scale, leaf-neighbour set, hub set and pruned core;
* the tree decomposition around the pruned core: every outside-core vertex is a leaf
  with a unique hub neighbour in the pruned core, and conversely leaf neighbours of
  hubs lie outside the core;
* the partition of the outside-core leaves by hubs, the bound `hubs ≤ core ≤ n/100`,
  and that the induced graph on the core is a nonempty tree;
* the rainbow bridge: for a labelling into `Fin (2*n+1)`, being rainbow in the
  signed-difference sense is equivalent to near-distance edge colours distinguishing
  distinct edges;
* the assembly of the local Case C statement from two explicit case hypotheses
  (`large_hub_case` and `bounded_hubs_case`) at the threshold `2^196`.

No unproved placeholders or native decision procedure are used below.
-/

namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

open SimpleGraph Filter
open scoped BigOperators
noncomputable local instance classicalPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/- Local copies of the MPS Section 7 definitions -/

/-- The MPS scale `L(n) = 2^{⌊√(log₂ n)⌋}`. -/
def h3Scale (n : ℕ) : ℕ := 2 ^ Nat.sqrt (Nat.log 2 n)

/-- Leaf neighbours of a vertex: neighbours of degree one. -/
noncomputable def h3LeafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => T.Adj v u ∧ T.degree u = 1)

/-- Hubs: vertices with at least `L(n)^4` leaf neighbours. -/
noncomputable def h3Hub {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun v => (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card)

/-- The pruned core of MPS Section 7. -/
noncomputable def h3Core {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun w =>
    ¬ (T.degree w = 1 ∧ ∃ v, T.Adj v w ∧ (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card))

/-- Case C: the pruned core has at most `n/100` vertices. -/
def h3CaseC {n : ℕ} (T : SimpleGraph (Fin (n + 1))) : Prop :=
  (h3Core T).card ≤ n / 100

@[simp] lemma mem_h3LeafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v u : Fin (n + 1)) :
    u ∈ h3LeafNbrs T v ↔ T.Adj v u ∧ T.degree u = 1 := by
  classical
  unfold h3LeafNbrs
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

@[simp] lemma mem_h3Hub {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    v ∈ h3Hub T ↔ (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card := by
  classical
  simp [h3Hub]

@[simp] lemma mem_h3Core {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (w : Fin (n + 1)) :
    w ∈ h3Core T ↔
      ¬ (T.degree w = 1 ∧
        ∃ v, T.Adj v w ∧ (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card) := by
  classical
  unfold h3Core
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma not_mem_h3Core_iff {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (w : Fin (n + 1)) :
    w ∉ h3Core T ↔
      T.degree w = 1 ∧
        ∃ v, T.Adj v w ∧ (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card := by
  rw [mem_h3Core]
  simp only [not_not]

lemma h3Scale_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ h3Scale n := by
  unfold h3Scale
  have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hsqrt : 1 ≤ Nat.sqrt (Nat.log 2 n) := by
    rw [Nat.le_sqrt]
    simpa using hlog
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Nat.sqrt (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) hsqrt

lemma h3Scale_pow_four_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ (h3Scale n) ^ 4 := by
  have h := h3Scale_ge_two hn
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 1 := le_rfl
    _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    _ ≤ (h3Scale n) ^ 4 := Nat.pow_le_pow_left h 4

/-  Basic degree-one and leaf-neighbour facts -/

lemma adj_unique_of_degree_one {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    {w x y : Fin (n + 1)} (hdeg : T.degree w = 1)
    (hx : T.Adj x w) (hy : T.Adj y w) : x = y := by
  classical
  obtain ⟨z, _hz, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
  exact (huniq x hx.symm).trans (huniq y hy.symm).symm

lemma h3LeafNbrs_card_le_degree {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    (h3LeafNbrs T v).card ≤ T.degree v := by
  classical
  have hsub : h3LeafNbrs T v ⊆ T.neighborFinset v := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    exact ((mem_h3LeafNbrs T v u).mp hu).1
  calc (h3LeafNbrs T v).card ≤ (T.neighborFinset v).card := Finset.card_le_card hsub
    _ = T.degree v := SimpleGraph.card_neighborFinset_eq_degree T v

lemma h3Hub_subset_h3Core {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) : h3Hub T ⊆ h3Core T := by
  classical
  intro v hv
  have hbig : (h3Scale n) ^ 4 ≤ (h3LeafNbrs T v).card := (mem_h3Hub T v).mp hv
  have hle := h3LeafNbrs_card_le_degree T v
  have hge2 := h3Scale_pow_four_ge_two hn
  have hdeg_ne : T.degree v ≠ 1 := by omega
  rw [mem_h3Core]
  tauto

/-  Outside-core vertices and their unique hubs -/

/-- Every vertex outside the pruned core is a leaf whose unique neighbour is a hub
contained in the core. -/
lemma outside_core_structure {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) {w : Fin (n + 1)} (hw : w ∉ h3Core T) :
    T.degree w = 1 ∧
      ∃! v : Fin (n + 1),
        T.Adj v w ∧ v ∈ h3Core T ∧ v ∈ h3Hub T := by
  classical
  obtain ⟨hdegw, v, hvw, hbig⟩ := (not_mem_h3Core_iff T w).mp hw
  have hv_core : v ∈ h3Core T := by
    by_contra hvc
    obtain ⟨hdegv, u, huv, hubig⟩ := (not_mem_h3Core_iff T v).mp hvc
    have huw : u = w := adj_unique_of_degree_one T hdegv huv hvw.symm
    rw [huw] at hubig
    have hle := h3LeafNbrs_card_le_degree T w
    have hge2 := h3Scale_pow_four_ge_two hn
    omega
  have hv_hub : v ∈ h3Hub T := (mem_h3Hub T v).mpr hbig
  refine ⟨hdegw, v, ⟨hvw, hv_core, hv_hub⟩, ?_⟩
  intro v' hv'
  rcases hv' with ⟨hv'w, -, -⟩
  exact adj_unique_of_degree_one T hdegw hv'w hvw

/-- Conversely, every leaf neighbour of a hub is outside the pruned core. -/
lemma leaf_of_hub_not_mem_core {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    {v u : Fin (n + 1)} (hv : v ∈ h3Hub T) (hu : u ∈ h3LeafNbrs T v) :
    u ∉ h3Core T := by
  classical
  have hmem := (mem_h3LeafNbrs T v u).mp hu
  intro huc
  have hnot := (mem_h3Core T u).mp huc
  apply hnot
  exact ⟨hmem.2, v, hmem.1, (mem_h3Hub T v).mp hv⟩

lemma h3LeafNbrs_subset_compl_core {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    {v : Fin (n + 1)} (hv : v ∈ h3Hub T) :
    h3LeafNbrs T v ⊆ Finset.univ \ h3Core T := by
  intro u hu
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, leaf_of_hub_not_mem_core T hv hu⟩

/-- The outside-core vertices are partitioned by the leaf-neighbour sets of hubs. -/
lemma outside_core_eq_biUnion_hub {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) :
    Finset.univ \ h3Core T = (h3Hub T).biUnion (fun v => h3LeafNbrs T v) := by
  classical
  ext w
  constructor
  · intro hw
    have hw' : w ∉ h3Core T := (Finset.mem_sdiff.mp hw).2
    obtain ⟨hdegw, v, hvP, -⟩ := outside_core_structure T hn hw'
    rcases hvP with ⟨hvw, _hvcore, hvhub⟩
    refine Finset.mem_biUnion.mpr ⟨v, hvhub, ?_⟩
    exact (mem_h3LeafNbrs T v w).mpr ⟨hvw, hdegw⟩
  · intro hw
    obtain ⟨v, hvhub, hwleaf⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, leaf_of_hub_not_mem_core T hvhub hwleaf⟩

lemma leafNbrs_disjoint_of_hub_ne {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    {v₁ v₂ : Fin (n + 1)} (hne : v₁ ≠ v₂) :
    Disjoint (h3LeafNbrs T v₁) (h3LeafNbrs T v₂) := by
  classical
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have h1 := (mem_h3LeafNbrs T v₁ u).mp hu1
  have h2 := (mem_h3LeafNbrs T v₂ u).mp hu2
  exact hne (adj_unique_of_degree_one T h2.2 h1.1 h2.1)

lemma outside_core_card_eq {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    (Finset.univ \ h3Core T).card = n + 1 - (h3Core T).card := by
  classical
  have hsub : h3Core T ⊆ Finset.univ := by simp
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hu : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  omega

/-- Total number of outside-core leaves equals `n+1 - |core|`, and equals the sum of
leaf-neighbour counts over hubs. -/
lemma outside_core_card_sum_hubs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) :
    (h3Hub T).sum (fun v => (h3LeafNbrs T v).card) =
      n + 1 - (h3Core T).card := by
  classical
  have hdisj : (h3Hub T : Set (Fin (n + 1))).PairwiseDisjoint
      (fun v => h3LeafNbrs T v) := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact leafNbrs_disjoint_of_hub_ne T hne
  have hcard := Finset.card_biUnion hdisj
  rw [← outside_core_eq_biUnion_hub T hn] at hcard
  have hout := outside_core_card_eq T
  omega

lemma hub_card_le_core_card {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) :
    (h3Hub T).card ≤ (h3Core T).card :=
  Finset.card_le_card (h3Hub_subset_h3Core T hn)

lemma hub_card_le_div100 {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) (hcase : h3CaseC T) :
    (h3Hub T).card ≤ n / 100 :=
  le_trans (hub_card_le_core_card T hn) hcase

/-  The pruned core induces a nonempty tree -/

lemma h3Core_nonempty {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hn : 2 ≤ n) : (h3Core T).Nonempty := by
  classical
  by_cases hne : (h3Core T).Nonempty
  · exact hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    let w : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    have hw : w ∉ h3Core T := by simp [hne]
    obtain ⟨_hdeg, v, hvP, -⟩ := outside_core_structure T hn hw
    rcases hvP with ⟨_hvw, hvcore, _⟩
    simp [hne] at hvcore

lemma h3Core_induce_isTree {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hT : T.IsTree) (hn : 2 ≤ n) :
    (T.induce (h3Core T : Set (Fin (n + 1)))).IsTree := by
  classical
  have hrem : ∀ w ∉ (h3Core T : Set (Fin (n + 1))),
      (T.neighborSet w).Subsingleton := by
    intro w hw a ha b hb
    have hw' : w ∉ h3Core T := by simpa using hw
    obtain ⟨hdeg, -⟩ := outside_core_structure T hn hw'
    have ha' : T.Adj w a := (SimpleGraph.mem_neighborSet T w a).mp ha
    have hb' : T.Adj w b := (SimpleGraph.mem_neighborSet T w b).mp hb
    exact adj_unique_of_degree_one T hdeg ha'.symm hb'.symm
  have hpre : (T.induce (h3Core T : Set (Fin (n + 1)))).Preconnected :=
    hT.connected.preconnected.induce_of_degree_eq_one hrem
  have hne : Nonempty ↥(h3Core T : Set (Fin (n + 1))) := by
    obtain ⟨w, hw⟩ := h3Core_nonempty T hn
    exact ⟨⟨w, hw⟩⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hne, hT.isAcyclic.induce _⟩

/-  Rainbow bridge -/

/-- Near-distance colour of an edge between two residues of `Fin (2*n+1)`. -/
def ndColour {n : ℕ} (x y : Fin (2 * n + 1)) : ℕ :=
  let a := x.val
  let b := y.val
  let d := (a + (2 * n + 1) - b) % (2 * n + 1)
  min d (2 * n + 1 - d)

/-- Local mirror of the reduction's signed-difference rainbow predicate. -/
def h3Rainbow (n : ℕ) {V : Type} (T : SimpleGraph V)
    (g : V → Fin (2 * n + 1)) : Prop :=
  ∀ x y x' y', T.Adj x y → T.Adj x' y' →
    (g x - g y = g x' - g y' ∨ g x - g y = g y' - g x') →
    s(x, y) = s(x', y')

lemma ndColour_eq_min_sub {n : ℕ} (x y : Fin (2 * n + 1)) :
    ndColour x y = min (x - y).val (y - x).val := by
  unfold ndColour
  by_cases hxy : x = y
  · subst y
    simp
  · have hd : (x.val + (2 * n + 1) - y.val) % (2 * n + 1) = (x - y).val := by
      rw [Fin.val_sub]
      congr 1
      have := y.isLt
      omega
    have hdiff : (x - y).val + (y - x).val = 2 * n + 1 := by
      have hsum : (x - y) + (y - x) = 0 := by abel
      have hv := congrArg Fin.val hsum
      simp only [Fin.val_add, Fin.val_zero] at hv
      have ha : (x - y).val ≠ 0 := by
        intro h0
        have hxy0 : x - y = 0 := Fin.ext (by simpa using h0)
        exact hxy (sub_eq_zero.mp hxy0)
      have hb : (y - x).val ≠ 0 := by
        intro h0
        have hxy0 : y - x = 0 := Fin.ext (by simpa using h0)
        exact hxy (sub_eq_zero.mp hxy0).symm
      have hlt1 := (x - y).isLt
      have hlt2 := (y - x).isLt
      have hSpos : 0 < (x - y).val + (y - x).val := by omega
      have hSlt : (x - y).val + (y - x).val < 2 * (2 * n + 1) := by omega
      by_cases hSltm : (x - y).val + (y - x).val < 2 * n + 1
      · rw [Nat.mod_eq_of_lt hSltm] at hv; omega
      · have hSge : 2 * n + 1 ≤ (x - y).val + (y - x).val := le_of_not_gt hSltm
        have hmod : ((x - y).val + (y - x).val) % (2 * n + 1) =
            (x - y).val + (y - x).val - (2 * n + 1) := by
          rw [Nat.mod_eq_sub_mod hSge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv
        omega
    have hmd : 2 * n + 1 - (x - y).val = (y - x).val := by omega
    dsimp only
    rw [hd, hmd]

lemma ndColour_symm {n : ℕ} (x y : Fin (2 * n + 1)) :
    ndColour x y = ndColour y x := by
  rw [ndColour_eq_min_sub, ndColour_eq_min_sub, Nat.min_comm]

lemma ndColour_self {n : ℕ} (x : Fin (2 * n + 1)) : ndColour x x = 0 := by
  unfold ndColour
  simp

lemma ndColour_eq_zero_iff {n : ℕ} (x y : Fin (2 * n + 1)) :
    ndColour x y = 0 ↔ x = y := by
  rw [ndColour_eq_min_sub]
  constructor
  · intro h
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hsum : (x - y) + (y - x) = 0 := by abel
      have hv := congrArg Fin.val hsum
      simp only [Fin.val_add, Fin.val_zero] at hv
      have ha : (x - y).val ≠ 0 := by
        intro h0
        have hxy0 : x - y = 0 := Fin.ext (by simpa using h0)
        exact hxy (sub_eq_zero.mp hxy0)
      have hb : (y - x).val ≠ 0 := by
        intro h0
        have hxy0 : y - x = 0 := Fin.ext (by simpa using h0)
        exact hxy (sub_eq_zero.mp hxy0).symm
      have hlt1 := (x - y).isLt
      have hlt2 := (y - x).isLt
      have hSpos : 0 < (x - y).val + (y - x).val := by omega
      have hSlt : (x - y).val + (y - x).val < 2 * (2 * n + 1) := by omega
      have hsumval : (x - y).val + (y - x).val = 2 * n + 1 := by
        by_cases hSltm : (x - y).val + (y - x).val < 2 * n + 1
        · rw [Nat.mod_eq_of_lt hSltm] at hv; omega
        · have hSge : 2 * n + 1 ≤ (x - y).val + (y - x).val := le_of_not_gt hSltm
          have hmod : ((x - y).val + (y - x).val) % (2 * n + 1) =
              (x - y).val + (y - x).val - (2 * n + 1) := by
            rw [Nat.mod_eq_sub_mod hSge, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hv
          omega
      omega
  · intro h
    subst y
    simp

lemma ndColour_eq_of_sub_eq {n : ℕ} {a b c d : Fin (2 * n + 1)}
    (h : a - b = c - d ∨ a - b = d - c) :
    ndColour a b = ndColour c d := by
  rw [ndColour_eq_min_sub, ndColour_eq_min_sub]
  rcases h with h | h
  · have hneg : b - a = d - c := by
      rw [← neg_sub a b, h, neg_sub c d]
    rw [h, hneg]
  · have hneg : b - a = c - d := by
      rw [← neg_sub a b, h, neg_sub d c]
    rw [h, hneg, Nat.min_comm]

/-- Equality of nonzero near-distance colours is equivalent to equality of the signed
differences up to sign. -/
lemma ndColour_eq_iff_sub_of_ne {n : ℕ} {x y x' y' : Fin (2 * n + 1)}
    (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ndColour x y = ndColour x' y' ↔
      x - y = x' - y' ∨ x - y = y' - x' := by
  rw [ndColour_eq_min_sub, ndColour_eq_min_sub]
  have hsum1 : (x - y).val + (y - x).val = 2 * n + 1 := by
    have h := ndColour_eq_min_sub x y
    -- derive from the same subtraction relation
    have hsum : (x - y) + (y - x) = 0 := by abel
    have hv := congrArg Fin.val hsum
    simp only [Fin.val_add, Fin.val_zero] at hv
    have ha : (x - y).val ≠ 0 := by
      intro h0
      exact hxy (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
    have hb : (y - x).val ≠ 0 := by
      intro h0
      exact hxy (sub_eq_zero.mp (Fin.ext (by simpa using h0))).symm
    have hlt1 := (x - y).isLt
    have hlt2 := (y - x).isLt
    have hSpos : 0 < (x - y).val + (y - x).val := by omega
    have hSlt : (x - y).val + (y - x).val < 2 * (2 * n + 1) := by omega
    by_cases hSltm : (x - y).val + (y - x).val < 2 * n + 1
    · rw [Nat.mod_eq_of_lt hSltm] at hv; omega
    · have hSge : 2 * n + 1 ≤ (x - y).val + (y - x).val := le_of_not_gt hSltm
      have hmod : ((x - y).val + (y - x).val) % (2 * n + 1) =
          (x - y).val + (y - x).val - (2 * n + 1) := by
        rw [Nat.mod_eq_sub_mod hSge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      omega
  have hsum2 : (x' - y').val + (y' - x').val = 2 * n + 1 := by
    have hsum : (x' - y') + (y' - x') = 0 := by abel
    have hv := congrArg Fin.val hsum
    simp only [Fin.val_add, Fin.val_zero] at hv
    have ha : (x' - y').val ≠ 0 := by
      intro h0
      exact hxy' (sub_eq_zero.mp (Fin.ext (by simpa using h0)))
    have hb : (y' - x').val ≠ 0 := by
      intro h0
      exact hxy' (sub_eq_zero.mp (Fin.ext (by simpa using h0))).symm
    have hlt1 := (x' - y').isLt
    have hlt2 := (y' - x').isLt
    have hSpos : 0 < (x' - y').val + (y' - x').val := by omega
    have hSlt : (x' - y').val + (y' - x').val < 2 * (2 * n + 1) := by omega
    by_cases hSltm : (x' - y').val + (y' - x').val < 2 * n + 1
    · rw [Nat.mod_eq_of_lt hSltm] at hv; omega
    · have hSge : 2 * n + 1 ≤ (x' - y').val + (y' - x').val := le_of_not_gt hSltm
      have hmod : ((x' - y').val + (y' - x').val) % (2 * n + 1) =
          (x' - y').val + (y' - x').val - (2 * n + 1) := by
        rw [Nat.mod_eq_sub_mod hSge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      omega
  constructor
  · intro hmin
    have hcase : (x - y).val = (x' - y').val ∨ (x - y).val = (y' - x').val := by
      by_cases h1 : (x - y).val ≤ (y - x).val <;>
      by_cases h2 : (x' - y').val ≤ (y' - x').val
      · left
        simp only [min_eq_left h1, min_eq_left h2] at hmin
        exact hmin
      · right
        simp only [min_eq_left h1, min_eq_right (le_of_not_ge h2)] at hmin
        exact hmin
      · right
        simp only [min_eq_right (le_of_not_ge h1), min_eq_left h2] at hmin
        omega
      · left
        simp only [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)] at hmin
        omega
    rcases hcase with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  · intro h
    rcases h with h | h
    · have hneg : y - x = y' - x' := by
        rw [← neg_sub x y, h, neg_sub x' y']
      rw [h, hneg]
    · have hneg : y - x = x' - y' := by
        rw [← neg_sub x y, h, neg_sub y' x']
      rw [h, hneg, Nat.min_comm]

/-- **Rainbow bridge.** A labelling into `Fin (2*n+1)` is rainbow in the signed-difference
sense iff its near-distance edge colours distinguish distinct edges of `T`. -/
theorem rainbow_bridge {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (g : Fin (n + 1) → Fin (2 * n + 1)) :
    h3Rainbow n T g ↔
      ∀ u v u' v', T.Adj u v → T.Adj u' v' →
        ndColour (g u) (g v) = ndColour (g u') (g v') → s(u, v) = s(u', v') := by
  constructor
  · intro hRain u v u' v' huv hu'v' hcol
    by_cases h1 : g u = g v
    · have hcol0 : ndColour (g u') (g v') = 0 := by
        rw [← hcol, (ndColour_eq_zero_iff _ _).mpr h1]
      have h2 : g u' = g v' := (ndColour_eq_zero_iff _ _).mp hcol0
      refine hRain u v u' v' huv hu'v' ?_
      left
      rw [h1, h2]
      simp
    · by_cases h2 : g u' = g v'
      · have hcol0 : ndColour (g u) (g v) = 0 := by
          rw [hcol, (ndColour_eq_zero_iff _ _).mpr h2]
        exact absurd ((ndColour_eq_zero_iff _ _).mp hcol0) h1
      · have hsub := (ndColour_eq_iff_sub_of_ne h1 h2).mp hcol
        exact hRain u v u' v' huv hu'v' hsub
  · intro hInj u₁ v₁ u₂ v₂ h1 h2 hdiff
    exact hInj u₁ v₁ u₂ v₂ h1 h2 (ndColour_eq_of_sub_eq hdiff)

/-- Embedding version of `rainbow_bridge`. -/
theorem rainbow_bridge_embedding {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (g : Fin (n + 1) ↪ Fin (2 * n + 1)) :
    h3Rainbow n T g ↔
      ∀ u v u' v', T.Adj u v → T.Adj u' v' →
        ndColour (g u) (g v) = ndColour (g u') (g v') → s(u, v) = s(u', v') := by
  exact rainbow_bridge (T := T) (g := ⇑g)

/-- Named skeleton bridge lemma: if edge colours are present and distinct colours force
the same unordered edge, the labelling is rainbow. -/
lemma rainbow_core_leaf_bridge
    {n : ℕ} {T : SimpleGraph (Fin (n + 1))} {g : Fin (n + 1) → Fin (2 * n + 1)}
    {core : Finset (Fin (n + 1))}
    (hEdge : ∀ u v, T.Adj u v → ∃ c : ℕ, ndColour (g u) (g v) = c)
    (hUnique : ∀ u v u' v', T.Adj u v → T.Adj u' v' →
      ndColour (g u) (g v) = ndColour (g u') (g v') → s(u, v) = s(u', v')) :
    h3Rainbow n T g := by
  have _ := hEdge
  have _ := core
  exact (rainbow_bridge g).mpr hUnique

/-- Explicit contrapositive form: rainbow iff distinct edges receive distinct
near-distance colours. -/
theorem rainbow_bridge_distinct {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (g : Fin (n + 1) → Fin (2 * n + 1)) :
    h3Rainbow n T g ↔
      ∀ u v u' v', T.Adj u v → T.Adj u' v' →
        s(u, v) ≠ s(u', v') → ndColour (g u) (g v) ≠ ndColour (g u') (g v') := by
  rw [rainbow_bridge]
  constructor
  · intro h u v u' v' huv hu'v' hne hcol
    exact hne (h u v u' v' huv hu'v' hcol)
  · intro h u v u' v' huv hu'v' hcol
    by_contra hne
    exact h u v u' v' huv hu'v' hne hcol

/-- Embedding version of `rainbow_bridge_distinct`. -/
theorem rainbow_bridge_distinct_embedding {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (g : Fin (n + 1) ↪ Fin (2 * n + 1)) :
    h3Rainbow n T g ↔
      ∀ u v u' v', T.Adj u v → T.Adj u' v' →
        s(u, v) ≠ s(u', v') → ndColour (g u) (g v) ≠ ndColour (g u') (g v') := by
  exact rainbow_bridge_distinct (T := T) (g := ⇑g)

/-  Assembly from the two Section 7 cases -/

/-- **H3 assembly shape.** From the large-hub case and the bounded-hubs case (as explicit
hypotheses, matching MPS Section 7), obtain the local Case C statement for all
`n ≥ 2^196`. -/
theorem H3_assembly
    (large_hub_case : ∀ {n : ℕ} {T : SimpleGraph (Fin (n + 1))},
      T.IsTree → 2 ^ 196 ≤ n →
      (∃ v : Fin (n + 1),
        75 * (n / 100) ≤ (h3LeafNbrs T v).card) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g)
    (bounded_hubs_case : ∀ {n : ℕ} {T : SimpleGraph (Fin (n + 1))},
      T.IsTree → 2 ^ 196 ≤ n → h3CaseC T →
      (∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100)) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g) :
    ∀ᶠ n in Filter.atTop, ∀ (T : SimpleGraph (Fin (n + 1))),
      T.IsTree → h3CaseC T →
        ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 196)] with n hn T hT hcase
  by_cases hbig : ∃ v : Fin (n + 1),
      75 * (n / 100) ≤ (h3LeafNbrs T v).card
  · exact large_hub_case hT hn hbig
  · have hbound : ∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100) := by
      intro v
      exact lt_of_not_ge (fun hv => hbig ⟨v, hv⟩)
    exact bounded_hubs_case hT hn hcase hbound


/-- The same assembly, stated directly as the target reduction's `H3` predicate. -/
theorem H3_target_from_cases
    (large_hub_case : ∀ {n : ℕ} {T : SimpleGraph (Fin (n + 1))},
      T.IsTree → 2 ^ 196 ≤ n →
      (∃ v : Fin (n + 1),
        75 * (n / 100) ≤ (h3LeafNbrs T v).card) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g)
    (bounded_hubs_case : ∀ {n : ℕ} {T : SimpleGraph (Fin (n + 1))},
      T.IsTree → 2 ^ 196 ≤ n → h3CaseC T →
      (∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100)) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g) :
    H3 := by
  unfold H3
  exact H3_assembly large_hub_case bounded_hubs_case

end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

-- ===== END H3_structure.lean =====


-- ===== BEGIN H3_hub_split.lean =====


/-!
 Hub splitting for the bounded-hubs Case C reduction

This file isolates the finite counting step that chooses the hub set `V1`
used by the zigzag leaf-attachment construction.  All arguments are exact
natural-number bounds at the MPS threshold `n ≥ 2^196`; no analytic or
floating-point estimates are used.

The main result is `hub_split_lemma`.
-/

open SimpleGraph
open scoped BigOperators

namespace RingelHubSplit

/-- The MPS scale `L(n) = 2^{⌊√log₂ n⌋}`. -/
noncomputable def mpsScale (n : ℕ) : ℕ :=
  2 ^ Nat.sqrt (Nat.log 2 n)

/-- Degree alias with classical decidability hidden from theorem statements. -/
noncomputable def vdeg {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : ℕ := by
  classical
  exact T.degree v

/-- Neighbours of `v` which have degree one. -/
noncomputable def leafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => T.Adj v u ∧ vdeg T u = 1)

/-- Remove leaves adjacent to a vertex with at least `L^4` leaf-neighbours. -/
noncomputable def prunedCore {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun w =>
    ¬ (vdeg T w = 1 ∧ ∃ v, T.Adj v w ∧
      (mpsScale n) ^ 4 ≤ (leafNbrs T v).card))

/-- Vertices with at least `L^4` leaf-neighbours. -/
noncomputable def hubSet {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun v => (mpsScale n) ^ 4 ≤ (leafNbrs T v).card)

/-  Membership and degree uniqueness -/

lemma mem_leafNbrs {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {u v : Fin (n + 1)} :
    u ∈ leafNbrs T v ↔ T.Adj v u ∧ vdeg T u = 1 := by
  classical
  simp [leafNbrs]

lemma mem_prunedCore {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} :
    w ∈ prunedCore T ↔
      ¬ (vdeg T w = 1 ∧
        ∃ v, T.Adj v w ∧ (mpsScale n) ^ 4 ≤ (leafNbrs T v).card) := by
  classical
  simp [prunedCore]

lemma mem_hubSet {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {v : Fin (n + 1)} :
    v ∈ hubSet T ↔ (mpsScale n) ^ 4 ≤ (leafNbrs T v).card := by
  classical
  simp [hubSet]

/-- A degree-one vertex has at most one neighbour. -/
lemma adj_eq_of_vdeg_one {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w a b : Fin (n + 1)} (hw : vdeg T w = 1)
    (ha : T.Adj w a) (hb : T.Adj w b) : a = b := by
  classical
  have hw' : T.degree w = 1 := by simpa [vdeg] using hw
  obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw'
  exact (huniq a ha).trans (huniq b hb).symm

/-- Distinct vertices have disjoint leaf-neighbour sets. -/
lemma leafNbrs_disjoint {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {v v' : Fin (n + 1)} (hv : v ≠ v') :
    Disjoint (leafNbrs T v) (leafNbrs T v') := by
  classical
  rw [Finset.disjoint_left]
  intro w hw hw'
  have hadj₁ : T.Adj v w := (mem_leafNbrs.mp hw).1
  have hadj₂ : T.Adj v' w := (mem_leafNbrs.mp hw').1
  have hdeg : vdeg T w = 1 := (mem_leafNbrs.mp hw).2
  exact hv (adj_eq_of_vdeg_one hdeg hadj₁.symm hadj₂.symm)

/-  Scale arithmetic -/

lemma scale_ge_16384 {n : ℕ} (hn : 2 ^ 196 ≤ n) : 16384 ≤ mpsScale n := by
  have hlog : 196 ≤ Nat.log 2 n := by
    have h := Nat.log_mono (b := 2) (c := 2) (m := 2 ^ 196) (n := n)
      (by norm_num) (le_refl 2) hn
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hsqrt : 14 ≤ Nat.sqrt (Nat.log 2 n) := by
    rw [Nat.le_sqrt]
    omega
  have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ Nat.sqrt (Nat.log 2 n) :=
    Nat.pow_le_pow_right (by norm_num) hsqrt
  norm_num at hpow ⊢
  exact hpow

lemma div100_ge_ten_billion {n : ℕ} (hn : 2 ^ 196 ≤ n) :
    10000000000 ≤ n / 100 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 100)]
  have hbig : (10 ^ 12 : ℕ) ≤ 2 ^ 196 := by norm_num
  have hn' : (10 ^ 12 : ℕ) ≤ n := hbig.trans hn
  norm_num at hn' ⊢
  omega

lemma scale_four_ge_two {n : ℕ} (hn : 2 ^ 196 ≤ n) :
    2 ≤ (mpsScale n) ^ 4 := by
  have hL := scale_ge_16384 hn
  have h2 : 2 ≤ mpsScale n := by omega
  have hpow := Nat.pow_le_pow_left h2 4
  norm_num at hpow ⊢
  omega

/-  Hub containment and complement partition -/

lemma hubSet_subset_prunedCore {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) : hubSet T ⊆ prunedCore T := by
  classical
  intro v hv
  rw [mem_hubSet] at hv
  rw [mem_prunedCore]
  rintro ⟨hdegv, w, hadjvw, _⟩
  have hsub : leafNbrs T v ⊆ {w} := by
    intro u hu
    have hadjvu : T.Adj v u := (mem_leafNbrs.mp hu).1
    have huw : u = w := adj_eq_of_vdeg_one hdegv hadjvu hadjvw.symm
    simpa using huw
  have hcard : (leafNbrs T v).card ≤ 1 := by
    calc
      (leafNbrs T v).card ≤ ({w} : Finset (Fin (n + 1))).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton w
  have hge2 := scale_four_ge_two hn
  omega

lemma mem_compl_core_iff {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} :
    w ∉ prunedCore T ↔ ∃ v ∈ hubSet T, w ∈ leafNbrs T v := by
  classical
  have hiff : w ∉ prunedCore T ↔
      (vdeg T w = 1 ∧
        ∃ v, T.Adj v w ∧ (mpsScale n) ^ 4 ≤ (leafNbrs T v).card) := by
    rw [mem_prunedCore]
    simp
  constructor
  · intro hw
    obtain ⟨hdegw, v, hadjvw, hlarge⟩ := hiff.mp hw
    exact ⟨v, mem_hubSet.mpr hlarge, mem_leafNbrs.mpr ⟨hadjvw, hdegw⟩⟩
  · rintro ⟨v, hv, hwleaf⟩
    rw [hiff]
    rw [mem_hubSet] at hv
    obtain ⟨hadjvw, hdegw⟩ := mem_leafNbrs.mp hwleaf
    exact ⟨hdegw, v, hadjvw, hv⟩

lemma compl_core_eq_biUnion_hubs {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    Finset.univ \ prunedCore T = (hubSet T).biUnion (leafNbrs T) := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact mem_compl_core_iff

theorem sum_leafNbrs_hubs {n : ℕ} {T : SimpleGraph (Fin (n + 1))} :
    ∑ v ∈ hubSet T, (leafNbrs T v).card =
      n + 1 - (prunedCore T).card := by
  classical
  have hdisj : (↑(hubSet T) : Set (Fin (n + 1))).PairwiseDisjoint
      (leafNbrs T) := by
    intro x _ y _ hxy
    exact leafNbrs_disjoint hxy
  have hcard_union :
      ((hubSet T).biUnion (leafNbrs T)).card =
        ∑ v ∈ hubSet T, (leafNbrs T v).card :=
    Finset.card_biUnion hdisj
  have hcard_sdiff : (Finset.univ \ prunedCore T).card =
      n + 1 - (prunedCore T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.card_univ]
  rw [← hcard_union, ← compl_core_eq_biUnion_hubs, hcard_sdiff]

lemma prunedCore_nonempty {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) : (prunedCore T).Nonempty := by
  classical
  by_cases hh : (hubSet T).Nonempty
  · obtain ⟨v, hv⟩ := hh
    exact ⟨v, hubSet_subset_prunedCore hn hv⟩
  · refine ⟨0, ?_⟩
    rw [mem_prunedCore]
    rintro ⟨_, v, _, hlarge⟩
    exact hh ⟨v, mem_hubSet.mpr hlarge⟩

/-  Counting bounds on hubs -/

theorem hubs_card_mul_L4_le {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) :
    (hubSet T).card * (mpsScale n) ^ 4 ≤ n := by
  classical
  have hsum := sum_leafNbrs_hubs (T := T) (n := n)
  have hsum_ge : (hubSet T).card * (mpsScale n) ^ 4 ≤
      ∑ v ∈ hubSet T, (leafNbrs T v).card := by
    have hconst : ∑ v ∈ hubSet T, (mpsScale n) ^ 4 =
        (hubSet T).card * (mpsScale n) ^ 4 := by
      simp [Finset.sum_const]
    rw [← hconst]
    exact Finset.sum_le_sum fun v hv => mem_hubSet.mp hv
  have hcore_pos : 1 ≤ (prunedCore T).card :=
    Finset.card_pos.mpr (prunedCore_nonempty (T := T) hn)
  calc
    (hubSet T).card * (mpsScale n) ^ 4
        ≤ ∑ v ∈ hubSet T, (leafNbrs T v).card := hsum_ge
    _ = n + 1 - (prunedCore T).card := hsum
    _ ≤ n := by omega

theorem hubs_card_mul_eight_L_le_div {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hn : 2 ^ 196 ≤ n) :
    (hubSet T).card * (8 * mpsScale n) ≤ n / 100 := by
  have hL := scale_ge_16384 hn
  have h800t : (800 : ℕ) ≤ (16384 : ℕ) ^ 3 := by norm_num
  have hL3 : (800 : ℕ) ≤ (mpsScale n) ^ 3 :=
    h800t.trans (Nat.pow_le_pow_left hL 3)
  have h800L : 800 * mpsScale n ≤ (mpsScale n) ^ 4 := by
    calc
      800 * mpsScale n ≤ (mpsScale n) ^ 3 * mpsScale n :=
        Nat.mul_le_mul_right _ hL3
      _ = (mpsScale n) ^ 4 := by ring
  have hmain : (hubSet T).card * (800 * mpsScale n) ≤ n := by
    calc
      (hubSet T).card * (800 * mpsScale n)
          ≤ (hubSet T).card * (mpsScale n) ^ 4 :=
            Nat.mul_le_mul_left _ h800L
      _ ≤ n := hubs_card_mul_L4_le (T := T) hn
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 100)]
  have hcomm : ((hubSet T).card * (8 * mpsScale n)) * 100 =
      (hubSet T).card * (800 * mpsScale n) := by ring
  rw [hcomm]
  exact hmain

/-  Finite subset-sum selection -/

/-- If a finite set of nonnegative weights each at most `5q` has total larger
than `5q`, it has a subset of size at least two with total in `(5q, 10q]`. -/
lemma exists_subset_sum_between {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (q : ℕ)
    (hle : ∀ x ∈ s, f x ≤ 5 * q)
    (hsum : 5 * q < ∑ x ∈ s, f x) :
    ∃ t : Finset α, t ⊆ s ∧ 2 ≤ t.card ∧
      5 * q < ∑ x ∈ t, f x ∧ ∑ x ∈ t, f x ≤ 10 * q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | @insert a s ha ih =>
      by_cases hbig : 5 * q < ∑ x ∈ s, f x
      · have hle' : ∀ x ∈ s, f x ≤ 5 * q :=
          fun x hx => hle x (Finset.mem_insert_of_mem hx)
        obtain ⟨t, hts, hcard, hgt, hle10⟩ := ih hle' hbig
        exact ⟨t, hts.trans (Finset.subset_insert a s), hcard, hgt, hle10⟩
      · have hsum_s_le : ∑ x ∈ s, f x ≤ 5 * q := le_of_not_gt hbig
        have ha_le : f a ≤ 5 * q := hle a (Finset.mem_insert_self a s)
        have hs_nonempty : s.Nonempty := by
          by_contra hne
          have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hs_empty] at hsum
          simp at hsum
          omega
        refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem ha]
          have := hs_nonempty.card_pos
          omega
        · simpa [Finset.sum_insert ha] using hsum
        · rw [Finset.sum_insert ha]
          omega

/-  The hub-splitting theorem -/

/-- Under the bounded-hubs hypothesis and Case C, one can choose a nonempty
collection `V1` of hubs whose total number of leaf-neighbours lies above
`5(n/100)`, satisfies the singleton/multiple split alternative, and whose
size and complement size both fit in the `8L` column budget. -/
theorem hub_split_lemma {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (_hT : T.IsTree)
    (hcore : (prunedCore T).card ≤ n / 100)
    (hbound : ∀ v : Fin (n + 1),
      (leafNbrs T v).card < 75 * (n / 100)) :
    ∃ V1 : Finset (Fin (n + 1)),
      V1 ⊆ hubSet T ∧
      1 ≤ V1.card ∧
      5 * (n / 100) < ∑ v ∈ V1, (leafNbrs T v).card ∧
      ((V1.card = 1 ∧
          ∑ v ∈ V1, (leafNbrs T v).card < 75 * (n / 100)) ∨
        (2 ≤ V1.card ∧
          ∑ v ∈ V1, (leafNbrs T v).card ≤ 10 * (n / 100))) ∧
      V1.card * (8 * mpsScale n) ≤ n / 100 ∧
      (hubSet T \ V1).card * (8 * mpsScale n) ≤ n / 100 := by
  classical
  set q := n / 100 with hq
  have hwidth := hubs_card_mul_eight_L_le_div (T := T) hn
  by_cases hlarge : ∃ v ∈ hubSet T, 5 * q < (leafNbrs T v).card
  · obtain ⟨v₀, hv₀Hub, hv₀Large⟩ := hlarge
    refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀Hub, ?_, ?_,
      Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
    · simp
    · simpa using hv₀Large
    · simp
    · simpa using hbound v₀
    · have hpos : 1 ≤ (hubSet T).card := Finset.card_pos.mpr ⟨v₀, hv₀Hub⟩
      calc
        ({v₀} : Finset (Fin (n + 1))).card * (8 * mpsScale n)
            = 1 * (8 * mpsScale n) := by simp
        _ ≤ (hubSet T).card * (8 * mpsScale n) :=
            Nat.mul_le_mul_right _ hpos
        _ ≤ q := hwidth
    · have hle : (hubSet T \ {v₀}).card ≤ (hubSet T).card :=
        Finset.card_le_card Finset.sdiff_subset
      exact (Nat.mul_le_mul_right _ hle).trans hwidth
  · push Not at hlarge
    have hsum_gt : 5 * q < ∑ v ∈ hubSet T, (leafNbrs T v).card := by
      have hsum := sum_leafNbrs_hubs (T := T) (n := n)
      have h100 : 100 * q ≤ n := Nat.mul_div_le n 100
      have hcore' : (prunedCore T).card ≤ q := by rwa [hq] at hcore
      omega
    obtain ⟨V1, hV1sub, hV1card, hV1gt, hV1le10⟩ :=
      exists_subset_sum_between (hubSet T) (fun v => (leafNbrs T v).card) q
        hlarge hsum_gt
    refine ⟨V1, hV1sub, ?_, hV1gt, Or.inr ⟨hV1card, hV1le10⟩, ?_, ?_⟩
    · omega
    · exact (Nat.mul_le_mul_right _ (Finset.card_le_card hV1sub)).trans hwidth
    · have hle : (hubSet T \ V1).card ≤ (hubSet T).card :=
        Finset.card_le_card Finset.sdiff_subset
      exact (Nat.mul_le_mul_right _ hle).trans hwidth

end RingelHubSplit

-- ===== END H3_hub_split.lean =====


-- ===== BEGIN H3_core_slot_wrapper.lean =====

/-!
 MPS Case C: core slot embedding wrapper

Self-contained core-slot induction for the bounded-hub embedding, exposing an interface
for leaf attachment.  Arithmetic helpers are from H3_arithmetic.lean (same run).
-/

namespace H3CoreSlotWrapper
open SimpleGraph


/-  1. Natural distance arithmetic -/

/-- The absolute difference of two natural numbers. -/
def h3Dist (a b : ℕ) : ℕ := (a - b) + (b - a)

lemma h3Dist_comm (a b : ℕ) : h3Dist a b = h3Dist b a := by
  unfold h3Dist
  omega

lemma h3Dist_pos_iff_ne (a b : ℕ) : 0 < h3Dist a b ↔ a ≠ b := by
  unfold h3Dist
  omega

lemma h3Dist_eq_zero_iff (a b : ℕ) : h3Dist a b = 0 ↔ a = b := by
  unfold h3Dist
  omega

lemma h3Dist_solutions {x y c : ℕ} (h : h3Dist x y = c) :
    y = x + c ∨ y = x - c := by
  unfold h3Dist at h
  omega

lemma h3Dist_of_eq_add (x c : ℕ) : h3Dist x (x + c) = c := by
  unfold h3Dist
  omega

lemma h3Dist_of_eq_sub {x c : ℕ} (hc : c ≤ x) : h3Dist x (x - c) = c := by
  unfold h3Dist
  omega

/-  Cyclic difference on `Fin m` versus `Fin` subtraction -/

/-- The two sides of the cyclic difference on `Fin m`. -/
def h3CycDist {m : ℕ} (x y : Fin m) : ℕ :=
  min (x - y).val (y - x).val

lemma h3Fin_sub_val_formula {m : ℕ} (x y : Fin m) :
    (x - y).val = (x.val + m - y.val) % m := by
  rw [Fin.val_sub]
  congr 1
  omega

lemma h3Fin_sub_val_sum {m : ℕ} [NeZero m] {x y : Fin m} (hxy : x ≠ y) :
    (x - y).val + (y - x).val = m := by
  have hzero : (x - y) + (y - x) = 0 := by abel
  have hv := congrArg Fin.val hzero
  simp only [Fin.val_add, Fin.val_zero] at hv
  have hpos : 0 < (x - y).val + (y - x).val := by
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hvalpos : 0 < (x - y).val := by
      by_contra hc
      have h0 : (x - y).val = 0 := by omega
      exact hne (Fin.ext h0)
    omega
  have hlt1 := (x - y).isLt
  have hlt2 := (y - x).isLt
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  have hk_lt : k < 2 := by
    nlinarith
  have hk_one : k = 1 := by omega
  rw [hk_one, mul_one] at hk
  exact hk

lemma h3Fin_sub_val_complement {m : ℕ} [NeZero m] {x y : Fin m} (hxy : x ≠ y) :
    (y - x).val = m - (x - y).val := by
  have hs := h3Fin_sub_val_sum hxy
  have hlt := (x - y).isLt
  omega

lemma h3CycDist_comm {m : ℕ} (x y : Fin m) : h3CycDist x y = h3CycDist y x := by
  unfold h3CycDist
  exact Nat.min_comm _ _

lemma h3CycDist_eq_min_formula {m : ℕ} [NeZero m] (x y : Fin m) :
    h3CycDist x y =
      min ((x.val + m - y.val) % m) (m - ((x.val + m - y.val) % m)) := by
  by_cases hxy : x = y
  · subst hxy
    have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hxlt := x.isLt
    have hd0 : (x.val + m - x.val) % m = 0 := by
      have hsum : x.val + m - x.val = m := by omega
      rw [hsum, Nat.mod_self]
    have hsub0 : (x - x).val = 0 := by
      rw [h3Fin_sub_val_formula]
      exact hd0
    unfold h3CycDist
    rw [hsub0, hd0]
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hsum := h3Fin_sub_val_sum hxy
    have hdlt : (x.val + m - y.val) % m < m := Nat.mod_lt _ hmpos
    have hform := h3Fin_sub_val_formula (x := x) (y := y)
    have hcomp : (y - x).val = m - (x.val + m - y.val) % m := by
      omega
    unfold h3CycDist
    rw [hform, hcomp]

/-  2. Generic greedy avoidance over a finite candidate set -/

/-- If `C` is larger than the number of already-used positions plus twice the number
of used colours, some `y ∈ C` is simultaneously un-used and has an un-used colour
from `x`. -/
lemma h3_greedy_choice (x : ℕ) (UsedPos UsedCol C : Finset ℕ)
    (hcard : UsedPos.card + 2 * UsedCol.card < C.card) :
    ∃ y ∈ C, y ∉ UsedPos ∧ h3Dist x y ∉ UsedCol := by
  classical
  let shift : ℕ × Bool → ℕ := fun p => if p.2 then x + p.1 else x - p.1
  let badCol := (UsedCol ×ˢ (Finset.univ : Finset Bool)).image shift
  have hbadCol_card : badCol.card ≤ 2 * UsedCol.card := by
    calc
      badCol.card ≤ (UsedCol ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_image_le
      _ = UsedCol.card * (Finset.univ : Finset Bool).card :=
        Finset.card_product _ _
      _ = UsedCol.card * 2 := by simp
      _ = 2 * UsedCol.card := Nat.mul_comm _ _
  have hbad_card : (UsedPos ∪ badCol).card ≤ UsedPos.card + 2 * UsedCol.card := by
    calc
      (UsedPos ∪ badCol).card ≤ UsedPos.card + badCol.card :=
        Finset.card_union_le _ _
      _ ≤ UsedPos.card + 2 * UsedCol.card := by omega
  have hlt : (UsedPos ∪ badCol).card < C.card := by omega
  obtain ⟨y, hyC, hybad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hyPos : y ∉ UsedPos := fun h => hybad (Finset.mem_union_left _ h)
  have hyCol : h3Dist x y ∉ UsedCol := by
    intro hcol
    apply hybad
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    rcases h3Dist_solutions (x := x) (y := y) (c := h3Dist x y) rfl with hsol | hsol
    · refine ⟨(h3Dist x y, true), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hcol, Finset.mem_univ _⟩
      · simp only [shift, if_true]
        exact hsol.symm
    · refine ⟨(h3Dist x y, false), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hcol, Finset.mem_univ _⟩
      · simp only [shift]
        exact hsol.symm
  exact ⟨y, hyC, hyPos, hyCol⟩

/-  3. Residue point selector -/

/-- Choose a point in `[b, b+M)` at signed natural distance congruent to `r` from `x`,
assuming `x` lies outside the half-open interval. -/
def h3ResiduePoint (M x b r : ℕ) : ℕ :=
  if x < b then
    b + ((r + x % M + M - b % M) % M)
  else
    b + (((x - b) % M + M - r) % M)

/-- Modular subtraction reduced to residues modulo a positive `M`. -/
lemma h3_mod_sub_eq {M a b : ℕ} (hM : 0 < M) (hba : b ≤ a) :
    (a - b) % M = (a % M + M - b % M) % M := by
  have haM : a % M < M := Nat.mod_lt _ hM
  have hbM : b % M < M := Nat.mod_lt _ hM
  have h1 : a ≡ a % M + M [MOD M] := by
    change a % M = (a % M + M) % M
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  have h2 : b ≡ b % M [MOD M] := by
    change b % M = b % M % M
    rw [Nat.mod_mod]
  have hdb : b % M ≤ a % M + M := by omega
  have h3 : a - b ≡ (a % M + M) - b % M [MOD M] :=
    Nat.ModEq.sub hba hdb h1 h2
  exact h3

lemma h3ResiduePoint_spec {M x b r : ℕ} (hM : 0 < M) (hr : r < M)
    (hx : x < b ∨ b + M ≤ x) :
    h3ResiduePoint M x b r ∈ Finset.Ico b (b + M) ∧
    h3Dist x (h3ResiduePoint M x b r) % M = r := by
  unfold h3ResiduePoint
  rcases hx with hxb | hbm
  · rw [if_pos hxb]
    let A := r + x % M + M - b % M
    let δ := A % M
    have hδlt : δ < M := Nat.mod_lt _ hM
    have hxM : x % M < M := Nat.mod_lt _ hM
    have hbM : b % M < M := Nat.mod_lt _ hM
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right b δ, Nat.add_lt_add_left hδlt b⟩, ?_⟩
    have hposdist : x < b + δ := by omega
    have hdist : h3Dist x (b + δ) = (b - x) + δ := by
      unfold h3Dist
      omega
    rw [hdist]
    have hbx_mod : (b - x) ≡ (b % M + M - x % M) [MOD M] := by
      change (b - x) % M = (b % M + M - x % M) % M
      exact h3_mod_sub_eq hM (by omega)
    have hδ_mod : δ ≡ A [MOD M] := by
      change δ % M = A % M
      rw [Nat.mod_eq_of_lt hδlt]
    have hadd : (b - x) + δ ≡ (b % M + M - x % M) + A [MOD M] :=
      hbx_mod.add hδ_mod
    have hXA : (b % M + M - x % M) + A = r + 2 * M := by
      dsimp [A]
      omega
    have hr2 : r + 2 * M ≡ r [MOD M] := by
      change (r + 2 * M) % M = r % M
      have hrewrite : r + 2 * M = r + M * 2 := by ring
      rw [hrewrite, Nat.add_mul_mod_self_left]
    have hfinal : (b - x) + δ ≡ r [MOD M] := by
      have h2 : (b % M + M - x % M) + A ≡ r [MOD M] := by
        rw [hXA]
        exact hr2
      exact Nat.ModEq.trans hadd h2
    change ((b - x) + δ) % M = r % M at hfinal
    rwa [Nat.mod_eq_of_lt hr] at hfinal
  · have hnot : ¬ x < b := by omega
    rw [if_neg hnot]
    let v := (x - b) % M
    let δ := (v + M - r) % M
    have hδlt : δ < M := Nat.mod_lt _ hM
    have hvlt : v < M := Nat.mod_lt _ hM
    have hvb : x - b = M * ((x - b) / M) + v := by
      have h := Nat.div_add_mod (x - b) M
      have h' : M * ((x - b) / M) + v = x - b := by simpa [v] using h
      exact h'.symm
    refine ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right b δ, Nat.add_lt_add_left hδlt b⟩, ?_⟩
    have hyx : b + δ < x := by omega
    have hdist : h3Dist x (b + δ) = (x - b) - δ := by
      unfold h3Dist
      omega
    rw [hdist]
    by_cases hrv : r ≤ v
    · have hδ_eq : δ = v - r := by
        dsimp [δ]
        have hrewrite : v + M - r = M + (v - r) := by omega
        rw [hrewrite, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hsub : (x - b) - δ = r + M * ((x - b) / M) := by
        conv_lhs => rw [hvb, hδ_eq]
        omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · have hδ_eq : δ = v + M - r := by
        dsimp [δ]
        exact Nat.mod_eq_of_lt (by omega)
      have hq_pos : 1 ≤ (x - b) / M := by
        have hMle : M ≤ x - b := by omega
        exact Nat.div_pos hMle hM
      have hqeq : (x - b) / M = ((x - b) / M - 1) + 1 := by omega
      have hmul : M * ((x - b) / M) = M * ((x - b) / M - 1) + M := by
        calc
          M * ((x - b) / M) = M * (((x - b) / M - 1) + 1) := by
            conv_lhs => rw [hqeq]
          _ = M * ((x - b) / M - 1) + M := by rw [Nat.mul_add, Nat.mul_one]
      have hsub : (x - b) - δ = r + M * ((x - b) / M - 1) := by
        conv_lhs => rw [hvb, hδ_eq, hmul]
        omega
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-  4. Dyadic slot selection -/

/-- Consecutive slots of width `c`: slot `a` ends before slot `b` begins when `a < b`. -/
lemma h3_slot_step {a b : ℕ} (c : ℕ) (h : a < b) : a * c + c ≤ b * c := by
  have hle : a + 1 ≤ b := by omega
  have hm := Nat.mul_le_mul_right c hle
  simpa [Nat.add_mul] using hm

/-- Half-open slot `[base + j*8L, base + j*8L + 8L)` for slot index `j`. -/
def slotIco (base L : ℕ) {N : ℕ} (j : Fin N) : Finset ℕ :=
  let lo := base + j.val * (8 * L)
  Finset.Ico lo (lo + 8 * L)

lemma slotIco_eq_interval (base L : ℕ) {N : ℕ} (j : Fin N) :
    slotIco base L j =
      Finset.Ico (base + j.val * (8 * L)) ((base + j.val * (8 * L)) + 8 * L) := rfl

lemma slotIco_mem {base L : ℕ} {N : ℕ} {j : Fin N} {y : ℕ} :
    y ∈ slotIco base L j ↔
      base + j.val * (8 * L) ≤ y ∧ y < base + j.val * (8 * L) + 8 * L := by
  simp [slotIco]

lemma slotIco_disjoint {base L : ℕ} {N : ℕ} {j₁ j₂ : Fin N} {y : ℕ}
    (h1 : y ∈ slotIco base L j₁) (h2 : y ∈ slotIco base L j₂) : j₁ = j₂ := by
  rw [slotIco_mem] at h1 h2
  by_contra hne
  have hvalne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · have hm := h3_slot_step (8 * L) hlt
    omega
  · have hm := h3_slot_step (8 * L) hgt
    omega

lemma slotIco_bounds_lt {base L N : ℕ} {j : Fin N} {y : ℕ}
    (hy : y ∈ slotIco base L j) :
    base ≤ y ∧ y < base + N * (8 * L) := by
  rw [slotIco_mem] at hy
  have hjle : j.val + 1 ≤ N := by omega
  have hmul : (j.val + 1) * (8 * L) ≤ N * (8 * L) :=
    Nat.mul_le_mul_right (8 * L) hjle
  have hupper : base + j.val * (8 * L) + 8 * L =
      base + (j.val + 1) * (8 * L) := by ring
  constructor <;> omega

/-- Starting point of the `h`-th half of the slot block for `j` (block width `8L`,
so each of the two halves has width `4L`). -/
def h3HalfStart (base L : ℕ) {m : ℕ} (j : Fin m) (h : Fin 2) : ℕ :=
  base + (2 * j.val + h.val) * (4 * L)

lemma h3_halfStart_bounds {base L : ℕ} {m : ℕ} (j : Fin m) (h : Fin 2) :
    base + j.val * (8 * L) ≤ h3HalfStart base L j h ∧
    h3HalfStart base L j h + 4 * L ≤ base + j.val * (8 * L) + 8 * L := by
  unfold h3HalfStart
  have hh : h.val ≤ 1 := by omega
  have hlow_coeff : 2 * j.val ≤ 2 * j.val + h.val := by omega
  have hlow_mul := Nat.mul_le_mul_right (4 * L) hlow_coeff
  have hlow : j.val * (8 * L) ≤ (2 * j.val + h.val) * (4 * L) := by
    have heq : (2 * j.val) * (4 * L) = j.val * (8 * L) := by ring
    rw [← heq]
    exact hlow_mul
  have hup_coeff : 2 * j.val + h.val + 1 ≤ 2 * j.val + 2 := by omega
  have hup_mul := Nat.mul_le_mul_right (4 * L) hup_coeff
  have hre : (2 * j.val + h.val + 1) * (4 * L) =
      (2 * j.val + h.val) * (4 * L) + 4 * L := by ring
  have heq : (2 * j.val + 2) * (4 * L) = j.val * (8 * L) + 8 * L := by ring
  rw [hre, heq] at hup_mul
  constructor <;> omega

lemma h3_half_mem_block {base L : ℕ} {m : ℕ} {j : Fin m} {h : Fin 2} {y : ℕ}
    (hy : y ∈ Finset.Ico (h3HalfStart base L j h) (h3HalfStart base L j h + 4 * L)) :
    y ∈ slotIco base L j := by
  have hb := h3_halfStart_bounds (base := base) (L := L) j h
  rw [slotIco_mem]
  simp only [Finset.mem_Ico] at hy
  exact ⟨by omega, by omega⟩

lemma h3_halfStart_disjoint {base L : ℕ} {m : ℕ}
    {j₁ j₂ : Fin m} {h₁ h₂ : Fin 2} {y : ℕ}
    (h1 : y ∈ Finset.Ico (h3HalfStart base L j₁ h₁) (h3HalfStart base L j₁ h₁ + 4 * L))
    (h2 : y ∈ Finset.Ico (h3HalfStart base L j₂ h₂) (h3HalfStart base L j₂ h₂ + 4 * L)) :
    j₁ = j₂ ∧ h₁ = h₂ := by
  simp only [Finset.mem_Ico] at h1 h2
  unfold h3HalfStart at h1 h2
  have hidx : 2 * j₁.val + h₁.val = 2 * j₂.val + h₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := h3_slot_step (4 * L) hlt
      omega
    · have hm := h3_slot_step (4 * L) hgt
      omega
  constructor
  · ext
    omega
  · ext
    omega

/-- Used colours falling in a fixed residue class modulo `M`. -/
abbrev h3ResidueCols (S : Finset ℕ) (M r : ℕ) : Finset ℕ :=
  S.filter (fun c => c % M = r)

/-- Cardinality of a residue class among used colours. -/
abbrev h3ResidueCount (S : Finset ℕ) (M r : ℕ) : ℕ :=
  (h3ResidueCols S M r).card

/-- Used colours in the dyadic class `2(a+s) mod 4L`. -/
abbrev h3DyadicCount (S : Finset ℕ) (L a s : ℕ) : ℕ :=
  h3ResidueCount S (4 * L) (2 * (a + s))

/-- Inside each block `[base + j*8L, base + j*8L + 8L)` of `F`, one can find a
point at distance from `x` congruent to `r` modulo `4L` and avoiding all used colours,
provided fewer than `|F|` used colours have residue `r` and `x` avoids every block of `F`.
-/
theorem h3_freeBlockChoice {origin L m : ℕ} (hL : 0 < L)
    (blocks : Finset (Fin m)) (colors : Finset ℕ) (x r : ℕ) (hr : r < 4 * L)
    (hx_out : ∀ j ∈ blocks, x ∉ slotIco origin L j)
    (hcol : h3ResidueCount colors (4 * L) r < blocks.card) :
    ∃ j ∈ blocks, ∃ y ∈ slotIco origin L j,
      h3Dist x y % (4 * L) = r ∧ h3Dist x y ∉ colors := by
  classical
  have hM : 0 < 4 * L := Nat.mul_pos (by norm_num) hL
  let cand : Fin m × Fin 2 → ℕ := fun jh =>
    h3ResiduePoint (4 * L) x (h3HalfStart origin L jh.1 jh.2) r
  let P : Finset ℕ := (blocks ×ˢ (Finset.univ : Finset (Fin 2))).image cand
  have hhalf_out : ∀ jh ∈ blocks ×ˢ (Finset.univ : Finset (Fin 2)),
      x ∉ Finset.Ico (h3HalfStart origin L jh.1 jh.2)
                          (h3HalfStart origin L jh.1 jh.2 + 4 * L) := by
    intro jh hjh hm
    exact hx_out jh.1 (Finset.mem_product.mp hjh).1 (h3_half_mem_block hm)
  have hhalf_cond : ∀ jh ∈ blocks ×ˢ (Finset.univ : Finset (Fin 2)),
      x < h3HalfStart origin L jh.1 jh.2 ∨
        h3HalfStart origin L jh.1 jh.2 + 4 * L ≤ x := by
    intro jh hjh
    by_cases hlt : x < h3HalfStart origin L jh.1 jh.2
    · exact Or.inl hlt
    · right
      by_contra hge
      exact hhalf_out jh hjh (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hinj : Set.InjOn cand ↑(blocks ×ˢ (Finset.univ : Finset (Fin 2))) := by
    rintro ⟨j₁, h₁⟩ hjh1 ⟨j₂, h₂⟩ hjh2 heq
    have hspec1 := h3ResiduePoint_spec (M := 4 * L) (x := x)
      (b := h3HalfStart origin L j₁ h₁) (r := r) hM hr (hhalf_cond (j₁, h₁) hjh1)
    have hspec2 := h3ResiduePoint_spec (M := 4 * L) (x := x)
      (b := h3HalfStart origin L j₂ h₂) (r := r) hM hr (hhalf_cond (j₂, h₂) hjh2)
    have hm1 : cand (j₁, h₁) ∈ Finset.Ico (h3HalfStart origin L j₁ h₁)
        (h3HalfStart origin L j₁ h₁ + 4 * L) := by simpa [cand] using hspec1.1
    have hm2 : cand (j₁, h₁) ∈ Finset.Ico (h3HalfStart origin L j₂ h₂)
        (h3HalfStart origin L j₂ h₂ + 4 * L) := by
      rw [heq]
      simpa [cand] using hspec2.1
    obtain ⟨hj, hh⟩ := h3_halfStart_disjoint hm1 hm2
    rw [hj, hh]
  have hPcard : P.card = blocks.card * 2 := by
    dsimp [P]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    simp
  have hcard : (∅ : Finset ℕ).card +
      2 * h3ResidueCount colors (4 * L) r < P.card := by
    rw [Finset.card_empty, hPcard]
    omega
  obtain ⟨y, hyP, -, hyCol'⟩ :=
    h3_greedy_choice x ∅ (h3ResidueCols colors (4 * L) r) P hcard
  obtain ⟨jh, hjhD, hcand⟩ := Finset.mem_image.mp hyP
  have hjF : jh.1 ∈ blocks := (Finset.mem_product.mp hjhD).1
  subst y
  have hspec := h3ResiduePoint_spec (M := 4 * L) (x := x)
    (b := h3HalfStart origin L jh.1 jh.2) (r := r) hM hr
    (hhalf_cond jh hjhD)
  have hmod : h3Dist x (cand jh) % (4 * L) = r := by
    simpa [cand] using hspec.2
  have hnotUsed : h3Dist x (cand jh) ∉ colors := by
    intro hc
    have hcl : h3Dist x (cand jh) ∈ h3ResidueCols colors (4 * L) r :=
      Finset.mem_filter.mpr ⟨hc, hmod⟩
    exact hyCol' hcl
  have hmem : cand jh ∈ slotIco origin L jh.1 := by
    apply h3_half_mem_block
    simpa [cand] using hspec.1
  exact ⟨jh.1, hjF, cand jh, hmem, hmod, hnotUsed⟩

/-- Pick a free slot among `Finset.univ \ U` in the blocks `[b + j*8L, b + j*8L + 8L)`,
in a dyadic colour class `2*(a+s) mod (4L)`, while maintaining the dyadic capacity
invariant for every `s < L` after incrementing `U.card`. -/
theorem h3_dyadicSlot {L b a N x : ℕ} (hL : 16384 ≤ L)
    (colors : Finset ℕ) (U : Finset (Fin N))
    (hUcard : U.card < N) (hN : N < 2 ^ (L - 2)) (haLe : a ≤ L)
    (havoid : ∀ j ∉ U, x ∉ slotIco b L j)
    (hinv : ∀ s < L,
      h3DyadicCount colors L a s ≤ N / 2 ^ s - (N - U.card)) :
    ∃ j₀ ∉ U, ∃ y ∈ slotIco b L j₀,
      h3Dist x y ∉ colors ∧
      (∃ s < L, h3Dist x y % (4 * L) = 2 * (a + s)) ∧
      ∀ s < L,
        h3DyadicCount (insert (h3Dist x y) colors) L a s ≤
            N / 2 ^ s - (N - (U.card + 1)) := by
  classical
  let D := N - U.card
  have hDpos : 0 < D := by dsimp [D]; omega
  let F : Finset (Fin N) := Finset.univ \ U
  have hFcard : F.card = D := by
    dsimp [F, D]
    rw [Finset.card_sdiff]
    simp
  have hLpos : 0 < L := by omega
  have hex : ∃ s, s < L ∧ h3DyadicCount colors L a s < D := by
    refine ⟨L - 2, by omega, ?_⟩
    have hdiv0 : N / 2 ^ (L - 2) = 0 := Nat.div_eq_of_lt hN
    have hbound := hinv (L - 2) (by omega)
    rw [hdiv0, Nat.zero_sub] at hbound
    omega
  let s₀ := Nat.find hex
  have hs₀ : s₀ < L ∧ h3DyadicCount colors L a s₀ < D := Nat.find_spec hex
  have hs₀_lt : s₀ < L := hs₀.1
  have hs₀_count : h3DyadicCount colors L a s₀ < D := hs₀.2
  have hr : 2 * (a + s₀) < 4 * L := by omega
  have hcol : h3ResidueCount colors (4 * L) (2 * (a + s₀)) < F.card := by
    rw [hFcard]
    exact hs₀_count
  obtain ⟨j₀, hj₀F, y, hyBlock, hmod, hnotUsed⟩ :=
    h3_freeBlockChoice (origin := b) (L := L) (m := N) hLpos F colors x
      (2 * (a + s₀)) hr
      (fun j hj => havoid j (Finset.mem_sdiff.mp hj).2) hcol
  have hj₀notU : j₀ ∉ U := (Finset.mem_sdiff.mp hj₀F).2
  have hD_eq : N - (U.card + 1) = D - 1 := by
    dsimp [D]
    omega
  refine ⟨j₀, hj₀notU, y, hyBlock, hnotUsed, ⟨s₀, hs₀_lt, hmod⟩, ?_⟩
  intro s hs_lt
  rw [hD_eq]
  change (h3ResidueCols (insert (h3Dist x y) colors) (4 * L) (2 * (a + s))).card
      ≤ N / 2 ^ s - (D - 1)
  dsimp only [h3ResidueCols]
  rw [Finset.filter_insert]
  by_cases hss : s = s₀
  · subst s
    rw [if_pos hmod]
    have hnotin : h3Dist x y ∉ h3ResidueCols colors (4 * L) (2 * (a + s₀)) := by
      intro hc
      exact hnotUsed (Finset.mem_filter.mp hc).1
    rw [Finset.card_insert_of_notMem hnotin]
    change h3DyadicCount colors L a s₀ + 1 ≤
      N / 2 ^ s₀ - (D - 1)
    have hbound := hinv s₀ hs₀_lt
    have hKge : D ≤ N / 2 ^ s₀ := by
      rcases Nat.eq_zero_or_pos s₀ with hzero | hpos
      · rw [hzero]
        simp only [pow_zero, Nat.div_one]
        dsimp [D]
        omega
      · have hs_prev_lt : s₀ - 1 < L := by omega
        have hprev_bound := hinv (s₀ - 1) hs_prev_lt
        have hnotmin := Nat.find_min hex (show s₀ - 1 < s₀ by omega)
        have hnotcount : ¬ h3DyadicCount colors L a (s₀ - 1) < D := by
          intro hc
          exact hnotmin ⟨hs_prev_lt, hc⟩
        have hDleCount : D ≤ h3DyadicCount colors L a (s₀ - 1) := by omega
        let K := N / 2 ^ (s₀ - 1)
        have hprevK : h3DyadicCount colors L a (s₀ - 1) ≤ K - D := hprev_bound
        have hKD : D ≤ K - D := le_trans hDleCount hprevK
        have hDleK : D ≤ K := le_trans hKD (Nat.sub_le K D)
        have hsumK : K - D + D = K := Nat.sub_add_cancel hDleK
        have h2D : 2 * D ≤ K := by
          have := Nat.add_le_add_right hKD D
          omega
        have hpow : N / 2 ^ s₀ = K / 2 := by
          dsimp [K]
          rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hpos]
        rw [hpow]
        exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
    omega
  · have hp_false : ¬ (h3Dist x y % (4 * L) = 2 * (a + s)) := by
      intro heq
      apply hss
      omega
    rw [if_neg hp_false]
    change h3DyadicCount colors L a s ≤ N / 2 ^ s - (D - 1)
    exact le_trans (hinv s hs_lt)
      (Nat.sub_le_sub_left (by omega : D - 1 ≤ D) (N / 2 ^ s))



/-  5. Residue arithmetic -/

/-- Candidate interval for a `V0` position: `3q0` numbers of parity opposite to `x`
inside `[90 q0, 97 q0)`. -/
def v0Cand (q0 x : ℕ) : Finset ℕ :=
  let p := (x + 1) % 2
  let start := if (90 * q0) % 2 = p then 90 * q0 else 90 * q0 + 1
  (Finset.range (3 * q0)).image (fun t => start + 2 * t)

lemma v0Cand_card (q0 x : ℕ) : (v0Cand q0 x).card = 3 * q0 := by
  classical
  unfold v0Cand
  dsimp only
  have hinj : Function.Injective (fun t : ℕ => (let p := (x + 1) % 2
      let start := if (90 * q0) % 2 = p then 90 * q0 else 90 * q0 + 1
      start + 2 * t)) := by
    intro a b hab
    dsimp at hab
    omega
  rw [Finset.card_image_of_injective _ hinj]
  simp

lemma v0Cand_bounds {q0 x y : ℕ} (hq : 1 ≤ q0) (hy : y ∈ v0Cand q0 x) :
    90 * q0 ≤ y ∧ y < 97 * q0 := by
  classical
  unfold v0Cand at hy
  dsimp only at hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at ht
  split_ifs at * <;> constructor <;> omega

lemma v0Cand_parity {q0 x y : ℕ} (hy : y ∈ v0Cand q0 x) :
    y % 2 = (x + 1) % 2 := by
  classical
  unfold v0Cand at hy
  dsimp only at hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  split_ifs at * <;> omega

lemma odd_dist_of_parity_ne {x y : ℕ} (h : x % 2 ≠ y % 2) :
    h3Dist x y % 2 = 1 := by
  unfold h3Dist
  have hx := Nat.mod_lt x (by norm_num : 0 < 2)
  have hy := Nat.mod_lt y (by norm_num : 0 < 2)
  omega

lemma odd_mod_four_mul {d L : ℕ} (hodd : d % 2 = 1) :
    (d % (4 * L)) % 2 = 1 := by
  have hrew : 4 * L = 2 * (2 * L) := by ring
  rw [hrew, Nat.mod_mul_right_mod, hodd]

lemma even_residue_not_odd {d L a s : ℕ} (hodd : d % 2 = 1) :
    d % (4 * L) ≠ 2 * (a + s) := by
  intro heq
  have h2 := congrArg (fun z => z % 2) heq
  rw [odd_mod_four_mul hodd] at h2
  have heven : (2 * (a + s)) % 2 = 0 := by omega
  rw [heven] at h2
  exact absurd h2 (by norm_num)

lemma mod_residue_cases_lt {L s₀ s : ℕ} (hs₀ : s₀ < L) (hs : s < L) :
    2 * s₀ ≠ 2 * (L + s) := by omega

lemma mod_residue_cases_lt' {L s₀ s : ℕ} (hs₀ : s₀ < L) (hs : s < L) :
    2 * (L + s₀) ≠ 2 * s := by omega

/-- `h3Dist` equals the cyclic near-distance on `Fin N` when both coordinates lie in
`[base, base + N)` and their difference is less than `N/2`.  We only use the easy
form needed for positions in `[77q0, 99q0)`. -/
def hdColour {N : ℕ} (x y : Fin N) : ℕ := min (x - y).val (y - x).val

private lemma fin_sub_val_of_le' {N : ℕ} {x y : Fin N} (h : y.val ≤ x.val) :
    (x - y).val = x.val - y.val := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.val_sub]
  have hN : N - y.val + x.val = N + (x.val - y.val) := by omega
  rw [hN, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_val_of_lt' {N : ℕ} {x y : Fin N} (h : x.val < y.val) :
    (x - y).val = N - (y.val - x.val) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.val_sub]
  have hN : N - y.val + x.val = N - (y.val - x.val) := by omega
  rw [hN, Nat.mod_eq_of_lt (by omega)]

lemma hdColour_eq_h3Dist {N x y : Fin N} (hdiff : (x.val - y.val) + (y.val - x.val) < N / 2) :
    hdColour x y = h3Dist x.val y.val := by
  unfold hdColour h3Dist
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · have hsub1 : (x - y).val = N - (y.val - x.val) := fin_sub_val_of_lt' hlt
    have hsub2 : (y - x).val = y.val - x.val := fin_sub_val_of_le' (le_of_lt hlt)
    rw [hsub1, hsub2]
    have h0 : x.val - y.val = 0 := by omega
    have hdlt : y.val - x.val < N - (y.val - x.val) := by omega
    rw [Nat.min_eq_right (le_of_lt hdlt), h0, zero_add]
  · have hxy : x = y := Fin.ext heq
    subst hxy
    have hself : (x - x).val = 0 := by
      rw [Fin.val_sub]
      have hx' := x.isLt
      have h : N - x.val + x.val = N := by omega
      rw [h, Nat.mod_self]
    simp [hdColour, h3Dist, hself]
  · have hsub1 : (x - y).val = x.val - y.val := fin_sub_val_of_le' (le_of_lt hgt)
    have hsub2 : (y - x).val = N - (x.val - y.val) := fin_sub_val_of_lt' hgt
    rw [hsub1, hsub2]
    have h0 : y.val - x.val = 0 := by omega
    have hdlt : x.val - y.val < N - (x.val - y.val) := by omega
    rw [Nat.min_eq_left (le_of_lt hdlt), h0, add_zero]

/-  6. Rooted ordering and prefix state -/

/-- A rooted ordering of `core`: a bijective enumeration whose non-root vertices have
an adjacent parent of strictly smaller index, covering every edge of the core. -/
structure CoreOrder {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (core : Finset (Fin (n + 1))) where
  card_pos : 0 < core.card
  rank : Fin core.card ≃ ↥core
  prev : (i : Fin core.card) → 0 < i.val → Fin core.card
  prev_lt : ∀ (i : Fin core.card) (hi : 0 < i.val), (prev i hi).val < i.val
  prev_adj : ∀ (i : Fin core.card) (hi : 0 < i.val),
    T.Adj (rank (prev i hi)).val (rank i).val
  edge_cover : ∀ x y : ↥core, T.Adj x.val y.val →
    ∃ (i : Fin core.card) (hi : 0 < i.val),
      (rank i = x ∧ rank (prev i hi) = y) ∨
      (rank i = y ∧ rank (prev i hi) = x)

namespace CoreOrder

variable {n : ℕ} {T : SimpleGraph (Fin (n + 1))} {core : Finset (Fin (n + 1))}

def node (W : CoreOrder (T := T) core) (i : ℕ) (hi : i < core.card) : Fin (n + 1) :=
  (W.rank ⟨i, hi⟩).val

def nodeSub (W : CoreOrder (T := T) core) (i : ℕ) (hi : i < core.card) : ↥core :=
  W.rank ⟨i, hi⟩

def parentIdx (W : CoreOrder (T := T) core) (i : ℕ) (hi : i < core.card) (hi0 : 0 < i) : ℕ :=
  (W.prev ⟨i, hi⟩ hi0).val

def edgeCol (W : CoreOrder (T := T) core) (p : ℕ → ℕ) (i : ℕ) (hi : i < core.card)
    (hi0 : 0 < i) : ℕ :=
  h3Dist (p (W.parentIdx i hi hi0)) (p i)

lemma parentIdx_lt (W : CoreOrder (T := T) core) (i : ℕ) (hi : i < core.card) (hi0 : 0 < i) :
    W.parentIdx i hi hi0 < i :=
  W.prev_lt ⟨i, hi⟩ hi0

lemma node_inj (W : CoreOrder (T := T) core) {i j : ℕ} (hi : i < core.card) (hj : j < core.card)
    (h : W.node i hi = W.node j hj) : i = j := by
  have hsub : W.nodeSub i hi = W.nodeSub j hj := by
    apply Subtype.ext
    exact h
  have hfin := W.rank.injective hsub
  exact congrArg Fin.val hfin

lemma edgeCol_eq_edgeCol_parent
    (W : CoreOrder (T := T) core) (p : ℕ → ℕ) (i : ℕ)
    (hi : i < core.card) (hi0 : 0 < i) :
    W.edgeCol p i hi hi0 =
      h3Dist (p (W.parentIdx i hi hi0)) (p i) := rfl

/-- The absolute distance of the tree edge entering the `(t.val + 1)`-th vertex. -/
noncomputable def edgeDist (W : CoreOrder (T := T) core)
    (posCore : ↥core → ℕ) (t : Fin (core.card - 1)) : ℕ :=
  let i : Fin core.card :=
    ⟨t.val + 1, by have := t.isLt; have := W.card_pos; omega⟩
  h3Dist (posCore (W.rank (W.prev i (by simp [i])))) (posCore (W.rank i))

end CoreOrder

/-- Number of already placed vertices in a set `S` among the first `k` positions of `W`. -/
noncomputable def prefCount {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) (k : ℕ) : ℕ :=
  ((Finset.range k).filter
    (fun i => ∃ h : i < core.card, (W.rank ⟨i, h⟩).val ∈ S)).card

lemma prefCount_le_card {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    {S : Finset (Fin (n + 1))} (hSsub : S ⊆ core) (k : ℕ) :
    prefCount W S k ≤ S.card := by
  classical
  unfold prefCount
  let F := (Finset.range k).filter
    (fun i => ∃ h : i < core.card, (W.rank ⟨i, h⟩).val ∈ S)
  let f : ℕ → Fin (n + 1) := fun i =>
    if h : i < core.card then (W.rank ⟨i, h⟩).val else 0
  have hmaps : Set.MapsTo f ↑F ↑S := by
    intro i hiF
    have hi := (Finset.mem_filter.mp hiF).2
    obtain ⟨h, hm⟩ := hi
    simp [f, h, hm]
  have hinj : Set.InjOn f ↑F := by
    intro i hiF j hjF heq
    have hi := (Finset.mem_filter.mp hiF).2
    have hj := (Finset.mem_filter.mp hjF).2
    obtain ⟨hi_card, -⟩ := hi
    obtain ⟨hj_card, -⟩ := hj
    simp only [f, hi_card, hj_card, dif_pos] at heq
    exact W.node_inj hi_card hj_card heq
  exact Finset.card_le_card_of_injOn f hmaps hinj

lemma prefCount_succ {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) {k : ℕ} (hk : k < core.card) :
    prefCount W S (k + 1) =
      prefCount W S k + if W.node k hk ∈ S then 1 else 0 := by
  classical
  unfold prefCount
  have hrange : Finset.range (k + 1) = insert k (Finset.range k) := by
    rw [Finset.range_add_one]
  rw [hrange, Finset.filter_insert]
  have hnotmem : k ∉ (Finset.range k).filter
      (fun i => ∃ h : i < core.card, (W.rank ⟨i, h⟩).val ∈ S) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hpred : (∃ h : k < core.card, (W.rank ⟨k, h⟩).val ∈ S) ↔ W.node k hk ∈ S := by
    constructor
    · rintro ⟨h, hm⟩
      have : (⟨k, h⟩ : Fin core.card) = ⟨k, hk⟩ := rfl
      simpa [CoreOrder.node, this] using hm
    · intro hm
      exact ⟨hk, by simpa [CoreOrder.node] using hm⟩
  by_cases hmem : W.node k hk ∈ S
  · rw [if_pos (hpred.mpr hmem), Finset.card_insert_of_notMem hnotmem, if_pos hmem]
  · have hfalse : ¬ (∃ h : k < core.card, (W.rank ⟨k, h⟩).val ∈ S) :=
      fun h => hmem (hpred.mp h)
    rw [if_neg hfalse, if_neg hmem]
    exact (Nat.add_zero _).symm

lemma prefCount_succ_of_mem {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) {k : ℕ} (hk : k < core.card)
    (hmem : W.node k hk ∈ S) :
    prefCount W S (k + 1) = prefCount W S k + 1 := by
  rw [prefCount_succ W S hk, if_pos hmem]

lemma prefCount_succ_of_not_mem {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) {k : ℕ} (hk : k < core.card)
    (hmem : W.node k hk ∉ S) :
    prefCount W S (k + 1) = prefCount W S k := by
  rw [prefCount_succ W S hk, if_neg hmem, Nat.add_zero]

/-- Prefix state for the slot induction.  All positions of the first `k` enumerated
core vertices satisfy their destination-region constraints; `K` is the set of already
used core-edge colours; `U1`, `U2` are the used slots for `V1`, `V2`. -/
structure PartialState {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (V0 V1 V2 : Finset (Fin (n + 1))) (L q0 k : ℕ) where
  p : ℕ → ℕ
  K : Finset ℕ
  U1 : Finset (Fin V1.card)
  U2 : Finset (Fin V2.card)
  pos_inj : ∀ a b, a < k → b < k → p a = p b → a = b
  reg0 : ∀ i (hi : i < core.card), i < k → W.node i hi ∈ V0 →
    p i ∈ Finset.Ico (90 * q0) (97 * q0)
  reg1 : ∀ i (hi : i < core.card), i < k → W.node i hi ∈ V1 →
    ∃ j ∈ U1, p i ∈ slotIco (77 * q0) L j
  reg2 : ∀ i (hi : i < core.card), i < k → W.node i hi ∈ V2 →
    ∃ j ∈ U2, p i ∈ slotIco (98 * q0) L j
  slot1_wit : ∀ j ∈ U1, ∃ (i : ℕ) (hi : i < core.card), i < k ∧
    W.node i hi ∈ V1 ∧ p i ∈ slotIco (77 * q0) L j
  slot2_wit : ∀ j ∈ U2, ∃ (i : ℕ) (hi : i < core.card), i < k ∧
    W.node i hi ∈ V2 ∧ p i ∈ slotIco (98 * q0) L j
  slot1_unique : ∀ (i j : ℕ) (hi : i < core.card) (hj : j < core.card)
    (ji jj : Fin V1.card), i < k → j < k → W.node i hi ∈ V1 → W.node j hj ∈ V1 →
    ji ∈ U1 → jj ∈ U1 → p i ∈ slotIco (77 * q0) L ji →
    p j ∈ slotIco (77 * q0) L jj → ji = jj → i = j
  slot2_unique : ∀ (i j : ℕ) (hi : i < core.card) (hj : j < core.card)
    (ji jj : Fin V2.card), i < k → j < k → W.node i hi ∈ V2 → W.node j hj ∈ V2 →
    ji ∈ U2 → jj ∈ U2 → p i ∈ slotIco (98 * q0) L ji →
    p j ∈ slotIco (98 * q0) L jj → ji = jj → i = j
  u1_card : U1.card = prefCount W V1 k
  u2_card : U2.card = prefCount W V2 k
  K_card : K.card = k - 1
  edge_mem : ∀ (i : ℕ) (hi : i < core.card) (hi0 : 0 < i), i < k →
    W.edgeCol p i hi hi0 ∈ K
  edge_uniq : ∀ i j (hi : i < core.card) (hj : j < core.card)
    (hi0 : 0 < i) (hj0 : 0 < j), i < k → j < k →
    W.edgeCol p i hi hi0 = W.edgeCol p j hj hj0 → i = j
  inv1 : ∀ s < L,
    (K.filter (fun c => c % (4 * L) = 2 * (0 + s))).card ≤
      V1.card / 2 ^ s - (V1.card - U1.card)
  inv2 : ∀ s < L,
    (K.filter (fun c => c % (4 * L) = 2 * (L + s))).card ≤
      V2.card / 2 ^ s - (V2.card - U2.card)

@[simp] lemma prefCount_zero {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) : prefCount W S 0 = 0 := by
  simp [prefCount]

lemma prefCount_one_of_mem {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) (hmem : W.node 0 W.card_pos ∈ S) :
    prefCount W S 1 = 1 := by
  have := prefCount_succ_of_mem W S W.card_pos hmem
  simpa using this

lemma prefCount_one_of_not_mem {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (S : Finset (Fin (n + 1))) (hmem : W.node 0 W.card_pos ∉ S) :
    prefCount W S 1 = 0 := by
  have := prefCount_succ_of_not_mem W S W.card_pos hmem
  simpa using this

lemma state_one {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) (L q0 : ℕ)
    (hLpos : 0 < L) (hqpos : 0 < q0)
    (h01 : ∀ x, x ∈ V0 → x ∈ V1 → False)
    (h02 : ∀ x, x ∈ V0 → x ∈ V2 → False)
    (h12 : ∀ x, x ∈ V1 → x ∈ V2 → False)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2) :
    Nonempty (PartialState W V0 V1 V2 L q0 1) := by
  classical
  let root : Fin (n + 1) := W.node 0 W.card_pos
  have hroot_core : root ∈ core := (W.nodeSub 0 W.card_pos).2
  rcases hcover root hroot_core with h0 | h1 | h2
  · -- root in V0
    have hnot1 : root ∉ V1 := fun hm => h01 root h0 hm
    have hnot2 : root ∉ V2 := fun hm => h02 root h0 hm
    let p : ℕ → ℕ := fun _ => 90 * q0
    let K : Finset ℕ := ∅
    let U1 : Finset (Fin V1.card) := ∅
    let U2 : Finset (Fin V2.card) := ∅
    refine ⟨{
      p := p
      K := K
      U1 := U1
      U2 := U2
      pos_inj := by
        intro a b ha hb hab
        omega
      reg0 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        simp [p, Finset.mem_Ico]
        omega
      reg1 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V1 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot1
      reg2 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V2 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot2
      slot1_wit := by
        intro j hj
        simp [U1] at hj
      slot2_wit := by
        intro j hj
        simp [U2] at hj
      slot1_unique := by
        intro i j hi hj ji jj hik hjk _ _ hji
        exact absurd hji (by simp [U1])
      slot2_unique := by
        intro i j hi hj ji jj hik hjk _ _ hji
        exact absurd hji (by simp [U2])
      u1_card := by
        have hpc : prefCount W V1 1 = 0 := by
          apply prefCount_one_of_not_mem
          simpa [CoreOrder.node, root] using hnot1
        simp [U1, hpc]
      u2_card := by
        have hpc : prefCount W V2 1 = 0 := by
          apply prefCount_one_of_not_mem
          simpa [CoreOrder.node, root] using hnot2
        simp [U2, hpc]
      K_card := by simp [K]
      edge_mem := by
        intro i hi hi0 hik
        omega
      edge_uniq := by
        intro i j hi hj hi0 hj0 hik hjk _
        omega
      inv1 := by
        intro s hs
        simp [K]
      inv2 := by
        intro s hs
        simp [K]
    }⟩
  · -- root in V1
    have hnot0 : root ∉ V0 := fun hm => h01 root hm h1
    have hnot2 : root ∉ V2 := fun hm => h12 root h1 hm
    have hN1pos : 0 < V1.card := Finset.card_pos.mpr ⟨root, h1⟩
    let j0 : Fin V1.card := ⟨0, hN1pos⟩
    let p : ℕ → ℕ := fun _ => 77 * q0
    let K : Finset ℕ := ∅
    let U1 : Finset (Fin V1.card) := {j0}
    let U2 : Finset (Fin V2.card) := ∅
    refine ⟨{
      p := p
      K := K
      U1 := U1
      U2 := U2
      pos_inj := by
        intro a b ha hb hab
        omega
      reg0 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V0 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot0
      reg1 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨j0, by simp [U1], ?_⟩
        simp [p, slotIco, j0, Finset.mem_Ico]
        omega
      reg2 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V2 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot2
      slot1_wit := by
        intro j hj
        have hj0 : j = j0 := by simpa [U1] using hj
        subst hj0
        refine ⟨0, W.card_pos, by omega, ?_, ?_⟩
        · simpa [j0, root] using h1
        · simp [p, slotIco, j0, Finset.mem_Ico]
          omega
      slot2_wit := by
        intro j hj
        simp [U2] at hj
      slot1_unique := by
        intro i j hi hj ji jj hik hjk
        intros
        omega
      slot2_unique := by
        intro i j hi hj ji jj hik hjk _ _ hji
        exact absurd hji (by simp [U2])
      u1_card := by
        have hpc : prefCount W V1 1 = 1 := by
          apply prefCount_one_of_mem
          simpa [CoreOrder.node, root] using h1
        simp [U1, hpc, j0]
      u2_card := by
        have hpc : prefCount W V2 1 = 0 := by
          apply prefCount_one_of_not_mem
          simpa [CoreOrder.node, root] using hnot2
        simp [U2, hpc]
      K_card := by simp [K]
      edge_mem := by
        intro i hi hi0 hik
        omega
      edge_uniq := by
        intro i j hi hj hi0 hj0 hik hjk _
        omega
      inv1 := by
        intro s hs
        simp [K]
      inv2 := by
        intro s hs
        simp [K]
    }⟩
  · -- root in V2
    have hnot0 : root ∉ V0 := fun hm => h02 root hm h2
    have hnot1 : root ∉ V1 := fun hm => h12 root hm h2
    have hN2pos : 0 < V2.card := Finset.card_pos.mpr ⟨root, h2⟩
    let j0 : Fin V2.card := ⟨0, hN2pos⟩
    let p : ℕ → ℕ := fun _ => 98 * q0
    let K : Finset ℕ := ∅
    let U1 : Finset (Fin V1.card) := ∅
    let U2 : Finset (Fin V2.card) := {j0}
    refine ⟨{
      p := p
      K := K
      U1 := U1
      U2 := U2
      pos_inj := by
        intro a b ha hb hab
        omega
      reg0 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V0 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot0
      reg1 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        have hroot : W.node 0 hi ∈ V1 := by simpa [CoreOrder.node] using hmem
        exact absurd hroot hnot1
      reg2 := by
        intro i hi hik hmem
        have hi0 : i = 0 := by omega
        subst hi0
        refine ⟨j0, by simp [U2], ?_⟩
        simp [p, slotIco, j0, Finset.mem_Ico]
        omega
      slot1_wit := by
        intro j hj
        simp [U1] at hj
      slot2_wit := by
        intro j hj
        have hj0 : j = j0 := by simpa [U2] using hj
        subst hj0
        refine ⟨0, W.card_pos, by omega, ?_, ?_⟩
        · simpa [j0, root] using h2
        · simp [p, slotIco, j0, Finset.mem_Ico]
          omega
      slot1_unique := by
        intro i j hi hj ji jj hik hjk _ _ hji
        exact absurd hji (by simp [U1])
      slot2_unique := by
        intro i j hi hj ji jj hik hjk
        intros
        omega
      u1_card := by
        have hpc : prefCount W V1 1 = 0 := by
          apply prefCount_one_of_not_mem
          simpa [CoreOrder.node, root] using hnot1
        simp [U1, hpc]
      u2_card := by
        have hpc : prefCount W V2 1 = 1 := by
          apply prefCount_one_of_mem
          simpa [CoreOrder.node, root] using h2
        simp [U2, hpc]
      K_card := by simp [K]
      edge_mem := by
        intro i hi hi0 hik
        omega
      edge_uniq := by
        intro i j hi hj hi0 hj0 hik hjk _
        omega
      inv1 := by
        intro s hs
        simp [K]
      inv2 := by
        intro s hs
        simp [K]
    }⟩

lemma slotIco_region_bounds {base L q0 N : ℕ} {j : Fin N} {y : ℕ}
    (hN : N * (8 * L) ≤ q0) (hy : y ∈ slotIco base L j) :
    base ≤ y ∧ y < base + q0 := by
  have hb := slotIco_bounds_lt hy
  constructor
  · exact hb.1
  · omega

lemma update_of_lt {p : ℕ → ℕ} {k y i : ℕ} (hik : i < k) :
    Function.update p k y i = p i := by
  apply Function.update_of_ne
  omega

lemma step_v1 {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 k : ℕ}
    (S : PartialState W V0 V1 V2 L q0 k)
    (hL : 16384 ≤ L) (hqpos : 0 < q0)
    (hk : k < core.card) (hkpos : 1 ≤ k)
    (hpow1 : V1.card < 2 ^ (L - 2))
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hV1sub : V1 ⊆ core)
    (h01 : ∀ x, x ∈ V0 → x ∈ V1 → False)
    (h12 : ∀ x, x ∈ V1 → x ∈ V2 → False)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2)
    (hmem : W.node k hk ∈ V1) :
    Nonempty (PartialState W V0 V1 V2 L q0 (k + 1)) := by
  classical
  let x : ℕ := S.p (W.parentIdx k hk (by omega))
  let pidx : ℕ := W.parentIdx k hk (by omega)
  have hpidx_lt_card : pidx < core.card := by
    have h := W.parentIdx_lt k hk (by omega)
    omega
  have hpidx_lt_k : pidx < k := W.parentIdx_lt k hk (by omega)
  have hx_def : x = S.p pidx := rfl
  have hnot12 : W.node k hk ∉ V2 := fun hm => h12 _ hmem hm
  -- parent position avoids unused V1 slots
  have hx_out : ∀ j ∉ S.U1, x ∉ slotIco (77 * q0) L j := by
    intro j hjnotU hxin
    have hjmem : x ∈ slotIco (77 * q0) L j := hxin
    have hpclass := hcover (W.node pidx hpidx_lt_card) (W.nodeSub pidx hpidx_lt_card).2
    rcases hpclass with hp0 | hp1 | hp2
    · have hx0 := S.reg0 pidx hpidx_lt_card (by omega) hp0
      have hx0b : 90 * q0 ≤ x := (Finset.mem_Ico.mp hx0).1
      have hyb := slotIco_region_bounds (base := 77 * q0) (L := L) (q0 := q0)
        (N := V1.card) (j := j) hwidth1 hjmem
      have : 77 * q0 + q0 = 78 * q0 := by ring
      omega
    · obtain ⟨jp, hjpU, hxslot⟩ := S.reg1 pidx hpidx_lt_card (by omega) hp1
      have hjpj : jp = j := slotIco_disjoint hxslot hjmem
      apply hjnotU
      rw [← hjpj]
      exact hjpU
    · obtain ⟨j2, hj2U, hxslot2⟩ := S.reg2 pidx hpidx_lt_card (by omega) hp2
      have hx2b : 98 * q0 ≤ x := (slotIco_bounds_lt hxslot2).1
      have hyb := slotIco_region_bounds (base := 77 * q0) (L := L) (q0 := q0)
        (N := V1.card) (j := j) hwidth1 hjmem
      have : 77 * q0 + q0 = 78 * q0 := by ring
      omega
  have hUcard_lt : S.U1.card < V1.card := by
    rw [S.u1_card]
    have hle : prefCount W V1 (k + 1) ≤ V1.card := prefCount_le_card W hV1sub (k + 1)
    have hsucc := prefCount_succ_of_mem W V1 hk hmem
    omega
  obtain ⟨j0, hj0notU, y, hyBlock, hdnotK, ⟨s0, hs0lt, hdmod⟩, hinv_new⟩ :=
    h3_dyadicSlot (L := L) (b := 77 * q0) (a := 0) (N := V1.card) (x := x)
      hL S.K S.U1 hUcard_lt hpow1 (by omega) hx_out S.inv1
  let d : ℕ := h3Dist x y
  have hd_eq : d = h3Dist x y := rfl
  have hyU_not : y ∈ slotIco (77 * q0) L j0 := hyBlock
  have hy_upper : y < 78 * q0 := by
    have hb := slotIco_region_bounds (base := 77 * q0) (L := L) (q0 := q0)
      (N := V1.card) (j := j0) hwidth1 hyU_not
    have : 77 * q0 + q0 = 78 * q0 := by ring
    omega
  have hy_lower : 77 * q0 ≤ y := (slotIco_bounds_lt hyU_not).1
  let p' : ℕ → ℕ := Function.update S.p k y
  let K' : Finset ℕ := insert d S.K
  let U1' : Finset (Fin V1.card) := insert j0 S.U1
  let U2' : Finset (Fin V2.card) := S.U2
  have hp'_k : p' k = y := by simp [p']
  have hp'_old : ∀ i, i < k → p' i = S.p i := by
    intro i hi
    exact update_of_lt hi
  have hnew_not_old : ∀ i < k, S.p i ≠ y := by
    intro i hik hpiy
    have hi_card : i < core.card := by omega
    have hclass := hcover (W.node i hi_card) (W.nodeSub i hi_card).2
    rcases hclass with hi0 | hi1 | hi2
    · have hpi := S.reg0 i hi_card hik hi0
      have hlow : 90 * q0 ≤ S.p i := (Finset.mem_Ico.mp hpi).1
      omega
    · obtain ⟨ji, hjiU, hpis⟩ := S.reg1 i hi_card hik hi1
      have hji : ji = j0 := by
        apply slotIco_disjoint hpis
        simpa [hpiy] using hyU_not
      apply hj0notU
      rw [← hji]
      exact hjiU
    · obtain ⟨j2, hj2U, hpis2⟩ := S.reg2 i hi_card hik hi2
      have hlow : 98 * q0 ≤ S.p i := (slotIco_bounds_lt hpis2).1
      omega
  have hcol_old : ∀ (i : ℕ) (hi : i < core.card) (hi0 : 0 < i), i < k →
      W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := by
    intro i hi hi0 hik
    unfold CoreOrder.edgeCol
    have hp1 : W.parentIdx i hi hi0 < k := by
      have := W.parentIdx_lt i hi hi0; omega
    rw [hp'_old _ hp1, hp'_old i hik]
  have hcol_new : W.edgeCol p' k hk (by omega) = d := by
    unfold CoreOrder.edgeCol
    have hp1 : pidx < k := hpidx_lt_k
    have hpk : p' (W.parentIdx k hk (by omega)) = S.p pidx := hp'_old pidx hp1
    rw [hpk, hp'_k]
  have hd_filter_v2 : ∀ s < L,
      ((insert d S.K).filter (fun c => c % (4 * L) = 2 * (L + s))).card =
      (S.K.filter (fun c => c % (4 * L) = 2 * (L + s))).card := by
    intro s hs
    have hneq : d % (4 * L) ≠ 2 * (L + s) := by
      rw [hd_eq, hdmod]
      intro heq
      have h := mod_residue_cases_lt' (L := L) (s₀ := s0) (s := s) hs0lt hs
      omega
    rw [Finset.filter_insert, if_neg hneq]
  refine ⟨{
    p := p'
    K := K'
    U1 := U1'
    U2 := U2'
    pos_inj := by
      intro a b ha hb hab
      by_cases hak : a = k
      · subst a
        have hbk : b = k := by
          by_contra hbnk
          have hblt : b < k := by omega
          apply hnew_not_old b hblt
          have hab' : y = S.p b := by
            rw [← hp'_k, ← hp'_old b hblt]
            exact hab
          exact hab'.symm
        exact hbk.symm
      · have halt : a < k := by omega
        by_cases hbk : b = k
        · subst b
          have hab' : S.p a = y := by
            rw [← hp'_old a halt, ← hp'_k]
            exact hab
          exact absurd hab' (hnew_not_old a halt)
        · have hblt : b < k := by omega
          rw [hp'_old a halt, hp'_old b hblt] at hab
          exact S.pos_inj a b halt hblt hab
    reg0 := by
      intro i hi hik hmem0
      by_cases hik_eq : i = k
      · subst i
        exact absurd (by simpa [CoreOrder.node] using hmem0) (fun hm => h01 _ hm hmem)
      · have hilt : i < k := by omega
        rw [hp'_old i hilt]
        exact S.reg0 i hi hilt hmem0
    reg1 := by
      intro i hi hik hmem1
      by_cases hik_eq : i = k
      · subst i
        refine ⟨j0, by simp [U1'], ?_⟩
        simpa [p', hp'_k] using hyU_not
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg1 i hi hilt hmem1
        refine ⟨j, by simp [U1', hjU], ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    reg2 := by
      intro i hi hik hmem2
      by_cases hik_eq : i = k
      · subst i
        have hnode : W.node k hi ∈ V2 := by simpa [CoreOrder.node] using hmem2
        exact absurd hnode (by simpa using hnot12)
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg2 i hi hilt hmem2
        refine ⟨j, by simp [U2', hjU], ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    slot1_wit := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjU
      · refine ⟨k, hk, by omega, ?_, ?_⟩
        · simpa [CoreOrder.node] using hmem
        · simpa [p', hp'_k] using hyU_not
      · obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot1_wit j hjU
        refine ⟨i, hi, by omega, hmemi, ?_⟩
        rw [hp'_old i hik]
        exact hpi
    slot2_wit := by
      intro j hj
      obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot2_wit j hj
      refine ⟨i, hi, by omega, hmemi, ?_⟩
      rw [hp'_old i hik]
      exact hpi
    slot1_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      have hji_notnew : i < k → ji ≠ j0 := by
        intro hi_lt hji0
        obtain ⟨jold, hjoldU, hpold⟩ := S.reg1 i hi hi_lt hmi
        have hpi_old : S.p i ∈ slotIco (77 * q0) L ji := by
          simpa [p', hp'_old i hi_lt] using hpi
        have hpi_j0 : S.p i ∈ slotIco (77 * q0) L j0 := by
          simpa [hji0] using hpi_old
        have hjeq : jold = j0 := slotIco_disjoint hpold hpi_j0
        apply hj0notU
        rw [← hjeq]
        exact hjoldU
      have hjj_notnew : j < k → jj ≠ j0 := by
        intro hj_lt hjj0
        obtain ⟨jold, hjoldU, hpold⟩ := S.reg1 j hj hj_lt hmj
        have hpj_old : S.p j ∈ slotIco (77 * q0) L jj := by
          simpa [p', hp'_old j hj_lt] using hpj
        have hpj_j0 : S.p j ∈ slotIco (77 * q0) L j0 := by
          simpa [hjj0] using hpj_old
        have hjeq : jold = j0 := slotIco_disjoint hpold hpj_j0
        apply hj0notU
        rw [← hjeq]
        exact hjoldU
      by_cases hik_eq : i = k
      · subst i
        have hji0 : ji = j0 := by
          exact (slotIco_disjoint (by simpa [p', hp'_k] using hyU_not) hpi).symm
        have hjj0 : jj = j0 := by omega
        by_cases hjk_eq : j = k
        · exact hjk_eq.symm
        · have hjlt : j < k := by omega
          exact absurd hjj0 (hjj_notnew hjlt)
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hjj0 : jj = j0 := by
            exact (slotIco_disjoint (by simpa [p', hp'_k] using hyU_not) hpj).symm
          have hji0 : ji = j0 := by omega
          exact absurd hji0 (hji_notnew hilt)
        · have hjlt : j < k := by omega
          have hpi_old : S.p i ∈ slotIco (77 * q0) L ji := by
            simpa [p', hp'_old i hilt] using hpi
          have hpj_old : S.p j ∈ slotIco (77 * q0) L jj := by
            simpa [p', hp'_old j hjlt] using hpj
          have hjiU_old : ji ∈ S.U1 := by
            rcases Finset.mem_insert.mp hjiU with h | h
            · exact absurd h (hji_notnew hilt)
            · exact h
          have hjjU_old : jj ∈ S.U1 := by
            rcases Finset.mem_insert.mp hjjU with h | h
            · exact absurd h (hjj_notnew hjlt)
            · exact h
          exact S.slot1_unique i j hi hj ji jj hilt hjlt hmi hmj
            hjiU_old hjjU_old hpi_old hpj_old hji_eq
    slot2_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      by_cases hik_eq : i = k
      · subst i
        have hmi2 : W.node k hi ∈ V2 := by simpa [CoreOrder.node] using hmi
        exact absurd hmi2 (by simpa using hnot12)
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hmj2 : W.node k hj ∈ V2 := by simpa [CoreOrder.node] using hmj
          exact absurd hmj2 (by simpa using hnot12)
        · have hjlt : j < k := by omega
          apply S.slot2_unique i j hi hj ji jj hilt hjlt hmi hmj
            hjiU hjjU
          · simpa [p', hp'_old i hilt] using hpi
          · simpa [p', hp'_old j hjlt] using hpj
          · exact hji_eq
    u1_card := by
      have hsucc := prefCount_succ_of_mem W V1 hk hmem
      have hins : U1'.card = S.U1.card + 1 := by
        simp [U1', Finset.card_insert_of_notMem hj0notU]
      rw [hins, S.u1_card, hsucc]
    u2_card := by
      have hsucc := prefCount_succ_of_not_mem W V2 hk hnot12
      rw [show U2' = S.U2 from rfl, S.u2_card, hsucc]
    K_card := by
      have hcard : K'.card = S.K.card + 1 := by
        change (insert (h3Dist x y) S.K).card = S.K.card + 1
        rw [Finset.card_insert_of_notMem hdnotK]
      rw [hcard, S.K_card]
      omega
    edge_mem := by
      intro i hi hi0 hik
      by_cases hik_eq : i = k
      · subst i
        have hcol := hcol_new
        simp [K', hcol]
      · have hilt : i < k := by omega
        have hcol := hcol_old i hi hi0 hilt
        have hm := S.edge_mem i hi hi0 hilt
        simp [K', hcol, hm]
    edge_uniq := by
      intro i j hi hj hi0 hj0 hik hjk hcol_eq
      by_cases hik_eq : i = k
      · subst i
        by_cases hjk_eq : j = k
        · exact hjk_eq.symm
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          have h2 : W.edgeCol p' k hi hi0 = d := hcol_new
          rw [h2] at hcol_eq
          rw [h1] at hcol_eq
          have hm := S.edge_mem j hj hj0 hjlt
          exact absurd hcol_eq (fun heq => hdnotK (by rwa [← heq] at hm))
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' k hj hj0 = d := hcol_new
          rw [h1, h2] at hcol_eq
          have hm := S.edge_mem i hi hi0 hilt
          exact absurd hcol_eq.symm (fun heq => hdnotK (by rwa [← heq] at hm))
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          rw [h1, h2] at hcol_eq
          exact S.edge_uniq i j hi hj hi0 hj0 hilt hjlt hcol_eq
    inv1 := by
      intro s hs
      have hins : U1'.card = S.U1.card + 1 := by
        simp [U1', Finset.card_insert_of_notMem hj0notU]
      have hnew := hinv_new s hs
      rw [hins]
      simpa [K', d, h3DyadicCount, h3ResidueCount, h3ResidueCols] using hnew
    inv2 := by
      intro s hs
      rw [show U2' = S.U2 from rfl]
      have hf := hd_filter_v2 s hs
      rw [show K' = insert d S.K from rfl, hf]
      exact S.inv2 s hs
  }⟩

lemma step_v0 {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 k : ℕ}
    (S : PartialState W V0 V1 V2 L q0 k)
    (hqpos : 0 < q0) (hcore_le : core.card ≤ q0)
    (hk : k < core.card) (hkpos : 1 ≤ k)
    (h01 : ∀ x, x ∈ V0 → x ∈ V1 → False)
    (h02 : ∀ x, x ∈ V0 → x ∈ V2 → False)
    (hmem : W.node k hk ∈ V0) :
    Nonempty (PartialState W V0 V1 V2 L q0 (k + 1)) := by
  classical
  let x : ℕ := S.p (W.parentIdx k hk hkpos)
  let UsedPos : Finset ℕ := (Finset.range k).image S.p
  have hUsedCard : UsedPos.card = k := by
    have hinjOn : Set.InjOn S.p (Finset.range k : Set ℕ) := by
      intro a ha b hb hab
      exact S.pos_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    simp [UsedPos, Finset.card_image_of_injOn hinjOn]
  let EdgeBad : Finset ℕ := (S.K.image (fun c => x + c)) ∪ (S.K.image (fun c => x - c))
  have hEdgeBadCard : EdgeBad.card ≤ 2 * S.K.card := by
    have h1 := Finset.card_union_le (S.K.image (fun c => x + c))
      (S.K.image (fun c => x - c))
    have h2 := Finset.card_image_le (s := S.K) (f := fun c => x + c)
    have h3 := Finset.card_image_le (s := S.K) (f := fun c => x - c)
    change ((S.K.image (fun c => x + c)) ∪ (S.K.image (fun c => x - c))).card ≤
      2 * S.K.card
    omega
  have hBadCard : (UsedPos ∪ EdgeBad).card < (v0Cand q0 x).card := by
    have h1 := Finset.card_union_le UsedPos EdgeBad
    rw [v0Cand_card]
    rw [S.K_card] at hEdgeBadCard
    omega
  obtain ⟨y, hyCand, hyNotBad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hBadCard
  have hy_notUsed : y ∉ UsedPos := fun h => hyNotBad (Finset.mem_union_left _ h)
  have hy_notEdge : y ∉ EdgeBad := fun h => hyNotBad (Finset.mem_union_right _ h)
  have hy_bounds : 90 * q0 ≤ y ∧ y < 97 * q0 := v0Cand_bounds (by omega) hyCand
  have hpar : x % 2 ≠ y % 2 := by
    have hypar := v0Cand_parity (q0 := q0) (x := x) hyCand
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with h0 | h1
    · have hx1 : (x + 1) % 2 = 1 := by omega
      omega
    · have hx1 : (x + 1) % 2 = 0 := by omega
      omega
  let d : ℕ := h3Dist x y
  have hodd : d % 2 = 1 := by
    rw [show d = h3Dist x y from rfl]
    exact odd_dist_of_parity_ne hpar
  have hd_notK : d ∉ S.K := by
    intro hdK
    apply hy_notEdge
    have hs := h3Dist_solutions (x := x) (y := y) (c := d) rfl
    rcases hs with hplus | hminus
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨d, hdK, hplus.symm⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨d, hdK, hminus.symm⟩
  let p' : ℕ → ℕ := Function.update S.p k y
  let K' : Finset ℕ := insert d S.K
  have hp'_k : p' k = y := by simp [p']
  have hp'_old : ∀ i, i < k → p' i = S.p i := by
    intro i hi
    exact update_of_lt hi
  have hnew_not_old : ∀ i < k, S.p i ≠ y := by
    intro i hik hpiy
    apply hy_notUsed
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_range.mpr hik, hpiy⟩
  have hnot1 : W.node k hk ∉ V1 := fun hm => h01 _ hmem hm
  have hnot2 : W.node k hk ∉ V2 := fun hm => h02 _ hmem hm
  have hcol_old : ∀ (i : ℕ) (hi : i < core.card) (hi0 : 0 < i), i < k →
      W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := by
    intro i hi hi0 hik
    unfold CoreOrder.edgeCol
    have hp1 : W.parentIdx i hi hi0 < k := by
      have := W.parentIdx_lt i hi hi0; omega
    rw [hp'_old _ hp1, hp'_old i hik]
  have hcol_new : W.edgeCol p' k hk hkpos = d := by
    unfold CoreOrder.edgeCol
    have hp1 : W.parentIdx k hk hkpos < k := W.parentIdx_lt k hk hkpos
    rw [hp'_old _ hp1, hp'_k]
  have hfilter1 : ∀ s < L,
      ((insert d S.K).filter (fun c => c % (4 * L) = 2 * (0 + s))).card =
      (S.K.filter (fun c => c % (4 * L) = 2 * (0 + s))).card := by
    intro s hs
    have hneq : d % (4 * L) ≠ 2 * (0 + s) :=
      even_residue_not_odd (d := d) (L := L) (a := 0) (s := s) hodd
    rw [Finset.filter_insert, if_neg hneq]
  have hfilter2 : ∀ s < L,
      ((insert d S.K).filter (fun c => c % (4 * L) = 2 * (L + s))).card =
      (S.K.filter (fun c => c % (4 * L) = 2 * (L + s))).card := by
    intro s hs
    have hneq : d % (4 * L) ≠ 2 * (L + s) :=
      even_residue_not_odd (d := d) (L := L) (a := L) (s := s) hodd
    rw [Finset.filter_insert, if_neg hneq]
  refine ⟨{
    p := p'
    K := K'
    U1 := S.U1
    U2 := S.U2
    pos_inj := by
      intro a b ha hb hab
      by_cases hak : a = k
      · subst a
        have hbk : b = k := by
          by_contra hbnk
          have hblt : b < k := by omega
          apply hnew_not_old b hblt
          have hab' : y = S.p b := by
            rw [← hp'_k, ← hp'_old b hblt]
            exact hab
          exact hab'.symm
        exact hbk.symm
      · have halt : a < k := by omega
        by_cases hbk : b = k
        · subst b
          have hab' : S.p a = y := by
            rw [← hp'_old a halt, ← hp'_k]
            exact hab
          exact absurd hab' (hnew_not_old a halt)
        · have hblt : b < k := by omega
          rw [hp'_old a halt, hp'_old b hblt] at hab
          exact S.pos_inj a b halt hblt hab
    reg0 := by
      intro i hi hik hmem0
      by_cases hik_eq : i = k
      · subst i
        change p' k ∈ Finset.Ico (90 * q0) (97 * q0)
        rw [hp'_k]
        exact Finset.mem_Ico.mpr hy_bounds
      · have hilt : i < k := by omega
        rw [hp'_old i hilt]
        exact S.reg0 i hi hilt hmem0
    reg1 := by
      intro i hi hik hmem1
      by_cases hik_eq : i = k
      · subst i
        have hnode : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmem1
        exact absurd hnode hnot1
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg1 i hi hilt hmem1
        refine ⟨j, hjU, ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    reg2 := by
      intro i hi hik hmem2
      by_cases hik_eq : i = k
      · subst i
        have hnode : W.node k hk ∈ V2 := by simpa [CoreOrder.node] using hmem2
        exact absurd hnode hnot2
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg2 i hi hilt hmem2
        refine ⟨j, hjU, ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    slot1_wit := by
      intro j hj
      obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot1_wit j hj
      refine ⟨i, hi, by omega, hmemi, ?_⟩
      rw [hp'_old i hik]
      exact hpi
    slot2_wit := by
      intro j hj
      obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot2_wit j hj
      refine ⟨i, hi, by omega, hmemi, ?_⟩
      rw [hp'_old i hik]
      exact hpi
    slot1_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      by_cases hik_eq : i = k
      · subst i
        have hmi1 : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmi
        exact absurd hmi1 hnot1
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hmj1 : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmj
          exact absurd hmj1 hnot1
        · have hjlt : j < k := by omega
          apply S.slot1_unique i j hi hj ji jj hilt hjlt hmi hmj
            hjiU hjjU
          · simpa [p', hp'_old i hilt] using hpi
          · simpa [p', hp'_old j hjlt] using hpj
          · exact hji_eq
    slot2_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      by_cases hik_eq : i = k
      · subst i
        have hmi2 : W.node k hk ∈ V2 := by simpa [CoreOrder.node] using hmi
        exact absurd hmi2 hnot2
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hmj2 : W.node k hk ∈ V2 := by simpa [CoreOrder.node] using hmj
          exact absurd hmj2 hnot2
        · have hjlt : j < k := by omega
          apply S.slot2_unique i j hi hj ji jj hilt hjlt hmi hmj
            hjiU hjjU
          · simpa [p', hp'_old i hilt] using hpi
          · simpa [p', hp'_old j hjlt] using hpj
          · exact hji_eq
    u1_card := by
      have hsucc := prefCount_succ_of_not_mem W V1 hk hnot1
      rw [S.u1_card, hsucc]
    u2_card := by
      have hsucc := prefCount_succ_of_not_mem W V2 hk hnot2
      rw [S.u2_card, hsucc]
    K_card := by
      have hcard : K'.card = S.K.card + 1 := by
        change (insert d S.K).card = S.K.card + 1
        rw [Finset.card_insert_of_notMem hd_notK]
      rw [hcard, S.K_card]
      omega
    edge_mem := by
      intro i hi hi0 hik
      by_cases hik_eq : i = k
      · subst i
        rw [hcol_new]
        simp [K']
      · have hilt : i < k := by omega
        rw [hcol_old i hi hi0 hilt]
        simp [K', S.edge_mem i hi hi0 hilt]
    edge_uniq := by
      intro i j hi hj hi0 hj0 hik hjk hcol_eq
      by_cases hik_eq : i = k
      · subst i
        by_cases hjk_eq : j = k
        · exact hjk_eq.symm
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' k hi hi0 = d := hcol_new
          have h2 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          rw [h1, h2] at hcol_eq
          have hm := S.edge_mem j hj hj0 hjlt
          exact absurd hcol_eq (fun heq => hd_notK (by rwa [← heq] at hm))
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' k hj hj0 = d := hcol_new
          rw [h1, h2] at hcol_eq
          have hm := S.edge_mem i hi hi0 hilt
          exact absurd hcol_eq.symm (fun heq => hd_notK (by rwa [← heq] at hm))
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          rw [h1, h2] at hcol_eq
          exact S.edge_uniq i j hi hj hi0 hj0 hilt hjlt hcol_eq
    inv1 := by
      intro s hs
      have hf := hfilter1 s hs
      rw [show K' = insert d S.K from rfl, hf]
      exact S.inv1 s hs
    inv2 := by
      intro s hs
      have hf := hfilter2 s hs
      rw [show K' = insert d S.K from rfl, hf]
      exact S.inv2 s hs
  }⟩

lemma step_v2 {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 k : ℕ}
    (S : PartialState W V0 V1 V2 L q0 k)
    (hL : 16384 ≤ L) (hqpos : 0 < q0)
    (hk : k < core.card) (hkpos : 1 ≤ k)
    (hpow2 : V2.card < 2 ^ (L - 2))
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hwidth2 : V2.card * (8 * L) ≤ q0)
    (hV2sub : V2 ⊆ core)
    (h02 : ∀ x, x ∈ V0 → x ∈ V2 → False)
    (h12 : ∀ x, x ∈ V1 → x ∈ V2 → False)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2)
    (hmem : W.node k hk ∈ V2) :
    Nonempty (PartialState W V0 V1 V2 L q0 (k + 1)) := by
  classical
  let x : ℕ := S.p (W.parentIdx k hk hkpos)
  let pidx : ℕ := W.parentIdx k hk hkpos
  have hpidx_lt_card : pidx < core.card := by
    have h := W.parentIdx_lt k hk hkpos
    omega
  have hpidx_lt_k : pidx < k := W.parentIdx_lt k hk hkpos
  have hnot02 : W.node k hk ∉ V0 := fun hm => h02 _ hm hmem
  have hnot12 : W.node k hk ∉ V1 := fun hm => h12 _ hm hmem
  -- parent position avoids unused V2 slots
  have hx_out : ∀ j ∉ S.U2, x ∉ slotIco (98 * q0) L j := by
    intro j hjnotU hxin
    have hjmem : x ∈ slotIco (98 * q0) L j := hxin
    have hpclass := hcover (W.node pidx hpidx_lt_card) (W.nodeSub pidx hpidx_lt_card).2
    rcases hpclass with hp0 | hp1 | hp2
    · have hx0 := S.reg0 pidx hpidx_lt_card (by omega) hp0
      have hx0hi : x < 97 * q0 := (Finset.mem_Ico.mp hx0).2
      have hylow : 98 * q0 ≤ x := (slotIco_bounds_lt hjmem).1
      omega
    · obtain ⟨j1, hj1U, hxslot1⟩ := S.reg1 pidx hpidx_lt_card (by omega) hp1
      have hxhi := (slotIco_region_bounds (base := 77 * q0) (L := L) (q0 := q0)
        (N := V1.card) (j := j1) hwidth1 hxslot1).2
      have hylow : 98 * q0 ≤ x := (slotIco_bounds_lt hjmem).1
      have h78 : 77 * q0 + q0 = 78 * q0 := by ring
      rw [h78] at hxhi
      nlinarith [hqpos, hxhi, hylow]
    · obtain ⟨j2, hj2U, hxslot2⟩ := S.reg2 pidx hpidx_lt_card (by omega) hp2
      have hjeq : j2 = j := slotIco_disjoint hxslot2 hjmem
      apply hjnotU
      rw [← hjeq]
      exact hj2U
  have hUcard_lt : S.U2.card < V2.card := by
    rw [S.u2_card]
    have hle : prefCount W V2 (k + 1) ≤ V2.card := prefCount_le_card W hV2sub (k + 1)
    have hsucc := prefCount_succ_of_mem W V2 hk hmem
    omega
  obtain ⟨j0, hj0notU, y, hyBlock, hdnotK, ⟨s0, hs0lt, hdmod⟩, hinv_new⟩ :=
    h3_dyadicSlot (L := L) (b := 98 * q0) (a := L) (N := V2.card) (x := x)
      hL S.K S.U2 hUcard_lt hpow2 (by omega) hx_out S.inv2
  let d : ℕ := h3Dist x y
  have hd_eq : d = h3Dist x y := rfl
  have hyU_not : y ∈ slotIco (98 * q0) L j0 := hyBlock
  have hy_lower : 98 * q0 ≤ y := (slotIco_bounds_lt hyU_not).1
  have hy_upper : y < 99 * q0 := by
    have hb := slotIco_region_bounds (base := 98 * q0) (L := L) (q0 := q0)
      (N := V2.card) (j := j0) hwidth2 hyU_not
    have : 98 * q0 + q0 = 99 * q0 := by ring
    omega
  let p' : ℕ → ℕ := Function.update S.p k y
  let K' : Finset ℕ := insert d S.K
  let U1' : Finset (Fin V1.card) := S.U1
  let U2' : Finset (Fin V2.card) := insert j0 S.U2
  have hp'_k : p' k = y := by simp [p']
  have hp'_old : ∀ i, i < k → p' i = S.p i := by
    intro i hi
    exact update_of_lt hi
  have hnew_not_old : ∀ i < k, S.p i ≠ y := by
    intro i hik hpiy
    have hi_card : i < core.card := by omega
    have hclass := hcover (W.node i hi_card) (W.nodeSub i hi_card).2
    rcases hclass with hi0 | hi1 | hi2
    · have hpi := S.reg0 i hi_card hik hi0
      have hhi : S.p i < 97 * q0 := (Finset.mem_Ico.mp hpi).2
      omega
    · obtain ⟨j1, hj1U, hpis1⟩ := S.reg1 i hi_card hik hi1
      have hhi := (slotIco_region_bounds (base := 77 * q0) (L := L) (q0 := q0)
        (N := V1.card) (j := j1) hwidth1 hpis1).2
      have h78 : 77 * q0 + q0 = 78 * q0 := by ring
      rw [h78] at hhi
      nlinarith [hqpos, hhi, hpiy]
    · obtain ⟨j2, hj2U, hpis2⟩ := S.reg2 i hi_card hik hi2
      have hyj2 : y ∈ slotIco (98 * q0) L j2 := by
        simpa [hpiy] using hpis2
      have hjeq : j2 = j0 := slotIco_disjoint hyj2 hyU_not
      apply hj0notU
      rw [← hjeq]
      exact hj2U
  have hcol_old : ∀ (i : ℕ) (hi : i < core.card) (hi0 : 0 < i), i < k →
      W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := by
    intro i hi hi0 hik
    unfold CoreOrder.edgeCol
    have hp1 : W.parentIdx i hi hi0 < k := by
      have := W.parentIdx_lt i hi hi0; omega
    rw [hp'_old _ hp1, hp'_old i hik]
  have hcol_new : W.edgeCol p' k hk hkpos = d := by
    unfold CoreOrder.edgeCol
    have hp1 : pidx < k := hpidx_lt_k
    have hpk : p' (W.parentIdx k hk hkpos) = S.p pidx := hp'_old pidx hp1
    rw [hpk, hp'_k]
  have hd_filter_v1 : ∀ s < L,
      ((insert d S.K).filter (fun c => c % (4 * L) = 2 * (0 + s))).card =
      (S.K.filter (fun c => c % (4 * L) = 2 * (0 + s))).card := by
    intro s hs
    have hneq : d % (4 * L) ≠ 2 * (0 + s) := by
      rw [hd_eq, hdmod]
      intro heq
      have hs0 := hs0lt
      have hss := hs
      omega
    rw [Finset.filter_insert, if_neg hneq]
  refine ⟨{
    p := p'
    K := K'
    U1 := U1'
    U2 := U2'
    pos_inj := by
      intro a b ha hb hab
      by_cases hak : a = k
      · subst a
        have hbk : b = k := by
          by_contra hbnk
          have hblt : b < k := by omega
          apply hnew_not_old b hblt
          have hab' : y = S.p b := by
            rw [← hp'_k, ← hp'_old b hblt]
            exact hab
          exact hab'.symm
        exact hbk.symm
      · have halt : a < k := by omega
        by_cases hbk : b = k
        · subst b
          have hab' : S.p a = y := by
            rw [← hp'_old a halt, ← hp'_k]
            exact hab
          exact absurd hab' (hnew_not_old a halt)
        · have hblt : b < k := by omega
          rw [hp'_old a halt, hp'_old b hblt] at hab
          exact S.pos_inj a b halt hblt hab
    reg0 := by
      intro i hi hik hmem0
      by_cases hik_eq : i = k
      · subst i
        have hnode : W.node k hk ∈ V0 := by simpa [CoreOrder.node] using hmem0
        exact absurd hnode hnot02
      · have hilt : i < k := by omega
        rw [hp'_old i hilt]
        exact S.reg0 i hi hilt hmem0
    reg1 := by
      intro i hi hik hmem1
      by_cases hik_eq : i = k
      · subst i
        have hnode : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmem1
        exact absurd hnode hnot12
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg1 i hi hilt hmem1
        refine ⟨j, by simp [U1', hjU], ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    reg2 := by
      intro i hi hik hmem2
      by_cases hik_eq : i = k
      · subst i
        refine ⟨j0, by simp [U2'], ?_⟩
        simpa [p', hp'_k] using hyU_not
      · have hilt : i < k := by omega
        obtain ⟨j, hjU, hpj⟩ := S.reg2 i hi hilt hmem2
        refine ⟨j, by simp [U2', hjU], ?_⟩
        simpa [p', hp'_old i hilt] using hpj
    slot1_wit := by
      intro j hj
      have hjU : j ∈ S.U1 := by simpa [U1'] using hj
      obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot1_wit j hjU
      refine ⟨i, hi, by omega, hmemi, ?_⟩
      rw [hp'_old i hik]
      exact hpi
    slot2_wit := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjU
      · refine ⟨k, hk, by omega, ?_, ?_⟩
        · simpa [CoreOrder.node] using hmem
        · simpa [p', hp'_k] using hyU_not
      · obtain ⟨i, hi, hik, hmemi, hpi⟩ := S.slot2_wit j hjU
        refine ⟨i, hi, by omega, hmemi, ?_⟩
        rw [hp'_old i hik]
        exact hpi
    slot1_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      by_cases hik_eq : i = k
      · subst i
        have hmi1 : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmi
        exact absurd hmi1 hnot12
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hmj1 : W.node k hk ∈ V1 := by simpa [CoreOrder.node] using hmj
          exact absurd hmj1 hnot12
        · have hjlt : j < k := by omega
          have hpi_old : S.p i ∈ slotIco (77 * q0) L ji := by
            simpa [p', hp'_old i hilt] using hpi
          have hpj_old : S.p j ∈ slotIco (77 * q0) L jj := by
            simpa [p', hp'_old j hjlt] using hpj
          exact S.slot1_unique i j hi hj ji jj hilt hjlt hmi hmj
            (by simpa [U1'] using hjiU) (by simpa [U1'] using hjjU)
            hpi_old hpj_old hji_eq
    slot2_unique := by
      intro i j hi hj ji jj hik hjk hmi hmj hjiU hjjU hpi hpj hji_eq
      have hji_notnew : i < k → ji ≠ j0 := by
        intro hi_lt hji0
        obtain ⟨jold, hjoldU, hpold⟩ := S.reg2 i hi hi_lt hmi
        have hpi_old : S.p i ∈ slotIco (98 * q0) L ji := by
          simpa [p', hp'_old i hi_lt] using hpi
        have hpi_j0 : S.p i ∈ slotIco (98 * q0) L j0 := by
          simpa [hji0] using hpi_old
        have hjeq : jold = j0 := slotIco_disjoint hpold hpi_j0
        apply hj0notU
        rw [← hjeq]
        exact hjoldU
      have hjj_notnew : j < k → jj ≠ j0 := by
        intro hj_lt hjj0
        obtain ⟨jold, hjoldU, hpold⟩ := S.reg2 j hj hj_lt hmj
        have hpj_old : S.p j ∈ slotIco (98 * q0) L jj := by
          simpa [p', hp'_old j hj_lt] using hpj
        have hpj_j0 : S.p j ∈ slotIco (98 * q0) L j0 := by
          simpa [hjj0] using hpj_old
        have hjeq : jold = j0 := slotIco_disjoint hpold hpj_j0
        apply hj0notU
        rw [← hjeq]
        exact hjoldU
      by_cases hik_eq : i = k
      · subst i
        have hji0 : ji = j0 := by
          exact (slotIco_disjoint (by simpa [p', hp'_k] using hyU_not) hpi).symm
        have hjj0 : jj = j0 := by omega
        by_cases hjk_eq : j = k
        · exact hjk_eq.symm
        · have hjlt : j < k := by omega
          exact absurd hjj0 (hjj_notnew hjlt)
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have hjj0 : jj = j0 := by
            exact (slotIco_disjoint (by simpa [p', hp'_k] using hyU_not) hpj).symm
          have hji0 : ji = j0 := by omega
          exact absurd hji0 (hji_notnew hilt)
        · have hjlt : j < k := by omega
          have hpi_old : S.p i ∈ slotIco (98 * q0) L ji := by
            simpa [p', hp'_old i hilt] using hpi
          have hpj_old : S.p j ∈ slotIco (98 * q0) L jj := by
            simpa [p', hp'_old j hjlt] using hpj
          have hjiU_old : ji ∈ S.U2 := by
            rcases Finset.mem_insert.mp hjiU with h | h
            · exact absurd h (hji_notnew hilt)
            · exact h
          have hjjU_old : jj ∈ S.U2 := by
            rcases Finset.mem_insert.mp hjjU with h | h
            · exact absurd h (hjj_notnew hjlt)
            · exact h
          exact S.slot2_unique i j hi hj ji jj hilt hjlt hmi hmj
            hjiU_old hjjU_old hpi_old hpj_old hji_eq
    u1_card := by
      have hsucc := prefCount_succ_of_not_mem W V1 hk hnot12
      rw [show U1' = S.U1 from rfl, S.u1_card, hsucc]
    u2_card := by
      have hsucc := prefCount_succ_of_mem W V2 hk hmem
      have hins : U2'.card = S.U2.card + 1 := by
        simp [U2', Finset.card_insert_of_notMem hj0notU]
      rw [hins, S.u2_card, hsucc]
    K_card := by
      have hcard : K'.card = S.K.card + 1 := by
        change (insert d S.K).card = S.K.card + 1
        rw [Finset.card_insert_of_notMem hdnotK]
      rw [hcard, S.K_card]
      omega
    edge_mem := by
      intro i hi hi0 hik
      by_cases hik_eq : i = k
      · subst i
        have hcol := hcol_new
        simp [K', hcol]
      · have hilt : i < k := by omega
        have hcol := hcol_old i hi hi0 hilt
        have hm := S.edge_mem i hi hi0 hilt
        simp [K', hcol, hm]
    edge_uniq := by
      intro i j hi hj hi0 hj0 hik hjk hcol_eq
      by_cases hik_eq : i = k
      · subst i
        by_cases hjk_eq : j = k
        · exact hjk_eq.symm
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          have h2 : W.edgeCol p' k hi hi0 = d := hcol_new
          rw [h2] at hcol_eq
          rw [h1] at hcol_eq
          have hm := S.edge_mem j hj hj0 hjlt
          exact absurd hcol_eq (fun heq => hdnotK (by rwa [← heq] at hm))
      · have hilt : i < k := by omega
        by_cases hjk_eq : j = k
        · subst j
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' k hj hj0 = d := hcol_new
          rw [h1, h2] at hcol_eq
          have hm := S.edge_mem i hi hi0 hilt
          exact absurd hcol_eq.symm (fun heq => hdnotK (by rwa [← heq] at hm))
        · have hjlt : j < k := by omega
          have h1 : W.edgeCol p' i hi hi0 = W.edgeCol S.p i hi hi0 := hcol_old i hi hi0 hilt
          have h2 : W.edgeCol p' j hj hj0 = W.edgeCol S.p j hj hj0 := hcol_old j hj hj0 hjlt
          rw [h1, h2] at hcol_eq
          exact S.edge_uniq i j hi hj hi0 hj0 hilt hjlt hcol_eq
    inv1 := by
      intro s hs
      have hf := hd_filter_v1 s hs
      rw [show K' = insert d S.K from rfl, hf]
      exact S.inv1 s hs
    inv2 := by
      intro s hs
      have hins : U2'.card = S.U2.card + 1 := by
        simp [U2', Finset.card_insert_of_notMem hj0notU]
      have hnew := hinv_new s hs
      rw [hins]
      simpa [K', d, h3DyadicCount, h3ResidueCount, h3ResidueCols] using hnew
  }⟩

lemma prefCount_eq_card_of_subset {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    {S : Finset (Fin (n + 1))} (hSsub : S ⊆ core) :
    prefCount W S core.card = S.card := by
  classical
  unfold prefCount
  let F := (Finset.range core.card).filter
    (fun i => ∃ h : i < core.card, (W.rank ⟨i, h⟩).val ∈ S)
  let f : ℕ → Fin (n + 1) := fun i =>
    if h : i < core.card then (W.rank ⟨i, h⟩).val else 0
  have hmaps : ∀ i ∈ F, f i ∈ S := by
    intro i hiF
    have hi := (Finset.mem_filter.mp hiF).2
    obtain ⟨h, hm⟩ := hi
    simp [f, h, hm]
  have hinj : ∀ i ∈ F, ∀ j ∈ F, f i = f j → i = j := by
    intro i hiF j hjF heq
    obtain ⟨hi_card, -⟩ := (Finset.mem_filter.mp hiF).2
    obtain ⟨hj_card, -⟩ := (Finset.mem_filter.mp hjF).2
    simp only [f, hi_card, hj_card, dif_pos] at heq
    exact W.node_inj hi_card hj_card heq
  have hsurj : ∀ x ∈ S, ∃ i, ∃ (_ : i ∈ F), f i = x := by
    intro x hxS
    have hxcore : x ∈ core := hSsub hxS
    let q : Fin core.card := W.rank.symm ⟨x, hxcore⟩
    have hqval : q.val < core.card := q.isLt
    have hval : (W.rank q).val = x := by
      have hrank : W.rank q = ⟨x, hxcore⟩ := W.rank.apply_symm_apply ⟨x, hxcore⟩
      rw [hrank]
    refine ⟨q.val, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hqval, ?_⟩
      refine ⟨q.isLt, ?_⟩
      simpa [hval] using hxS
    · simp only [f, hqval, dif_pos]
      exact hval
  exact Finset.card_bij (fun i _ => f i) hmaps hinj hsurj

lemma state_full {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 : ℕ}
    (hL : 16384 ≤ L) (hq : 4 ≤ q0)
    (hcore_le : core.card ≤ q0)
    (hV1sub : V1 ⊆ core) (hV2sub : V2 ⊆ core)
    (h01 : ∀ x, x ∈ V0 → x ∈ V1 → False)
    (h02 : ∀ x, x ∈ V0 → x ∈ V2 → False)
    (h12 : ∀ x, x ∈ V1 → x ∈ V2 → False)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2)
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hwidth2 : V2.card * (8 * L) ≤ q0)
    (hpow1 : V1.card < 2 ^ (L - 2))
    (hpow2 : V2.card < 2 ^ (L - 2)) :
    Nonempty (PartialState W V0 V1 V2 L q0 core.card) := by
  classical
  have hrebuild : ∀ k, 1 ≤ k → k ≤ core.card →
      Nonempty (PartialState W V0 V1 V2 L q0 k) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
        intro _
        exact state_one W L q0 (by omega) (by omega) h01 h02 h12 hcover
    | succ k hk1 ih =>
        intro hksucc
        have hklt : k < core.card := by omega
        obtain ⟨S⟩ := ih (by omega)
        have hclass := hcover (W.node k hklt) (W.nodeSub k hklt).2
        rcases hclass with h0 | h1 | h2
        · exact step_v0 W S (by omega) hcore_le hklt hk1 h01 h02 h0
        · exact step_v1 W S hL (by omega) hklt hk1 hpow1 hwidth1 hV1sub h01 h12 hcover h1
        · exact step_v2 W S hL (by omega) hklt hk1 hpow2 hwidth1 hwidth2 hV2sub h02 h12 hcover h2
  exact hrebuild core.card (by have := W.card_pos; omega) le_rfl

/-- Extracted core-slot embedding data.  `posCore` places every core vertex in its
required region/slot, `z`/`w` enumerate the vertices of `V1`/`V2` by their assigned
slots, and `coreCols := S.K` records the distinct absolute distances of core edges. -/
structure CoreSlotEmbedding {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))} (W : CoreOrder (T := T) core)
    (V0 V1 V2 : Finset (Fin (n + 1))) (L q0 : ℕ) where
  hV1sub : V1 ⊆ core
  hV2sub : V2 ⊆ core
  posCore : ↥core → ℕ
  posCore_injective : Function.Injective posCore
  posV0 : ∀ x : ↥core, x.val ∈ V0 → posCore x ∈ Finset.Ico (90 * q0) (97 * q0)
  posV1 : ∀ x : ↥core, x.val ∈ V1 → ∃ j : Fin V1.card, posCore x ∈ slotIco (77 * q0) L j
  posV2 : ∀ x : ↥core, x.val ∈ V2 → ∃ j : Fin V2.card, posCore x ∈ slotIco (98 * q0) L j
  z : Fin V1.card ≃ ↥V1
  pos_z : ∀ j : Fin V1.card, posCore ⟨(z j).val, hV1sub (z j).2⟩ ∈ slotIco (77 * q0) L j
  w : Fin V2.card ≃ ↥V2
  pos_w : ∀ j : Fin V2.card, posCore ⟨(w j).val, hV2sub (w j).2⟩ ∈ slotIco (98 * q0) L j
  edgeColor : Fin (core.card - 1) → ℕ
  edgeColor_injective : Function.Injective edgeColor
  edgeColor_spec : ∀ t, edgeColor t = W.edgeDist posCore t
  coreCols : Finset ℕ
  coreCols_card : coreCols.card = core.card - 1
  coreCols_eq_image : coreCols = Finset.univ.image edgeColor
  coreCols_edges : ∀ x y : ↥core, T.Adj x.val y.val →
    h3Dist (posCore x) (posCore y) ∈ coreCols
  coreCols_edge_unique : ∀ x y x' y' : ↥core,
    T.Adj x.val y.val → T.Adj x'.val y'.val →
    h3Dist (posCore x) (posCore y) = h3Dist (posCore x') (posCore y') →
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x')
  dyadic1 : ∀ s < L,
    (coreCols.filter (fun c => c % (4 * L) = 2 * (0 + s))).card ≤ V1.card / 2 ^ s
  dyadic2 : ∀ s < L,
    (coreCols.filter (fun c => c % (4 * L) = 2 * (L + s))).card ≤ V2.card / 2 ^ s

noncomputable def state_to_embedding {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 : ℕ}
    (S : PartialState W V0 V1 V2 L q0 core.card)
    (hV1sub : V1 ⊆ core) (hV2sub : V2 ⊆ core) :
    CoreSlotEmbedding W V0 V1 V2 L q0 := by
  classical
  let posCore : ↥core → ℕ := fun x => S.p (W.rank.symm x).val
  have hpos_rank : ∀ (i : ℕ) (hi : i < core.card),
      posCore (W.rank ⟨i, hi⟩) = S.p i := by
    intro i hi
    simp [posCore]
  have hpos_inj : Function.Injective posCore := by
    intro a b hab
    let ia : Fin core.card := W.rank.symm a
    let ib : Fin core.card := W.rank.symm b
    have hval : ia.val = ib.val :=
      S.pos_inj ia.val ib.val ia.isLt ib.isLt hab
    have hieq : ia = ib := Fin.ext hval
    have hrank : W.rank ia = W.rank ib := congrArg W.rank hieq
    simpa [ia, ib] using hrank
  have hposV0 : ∀ x : ↥core, x.val ∈ V0 →
      posCore x ∈ Finset.Ico (90 * q0) (97 * q0) := by
    intro x hx
    let q : Fin core.card := W.rank.symm x
    have hqx : (W.rank q).val = x.val := by rw [W.rank.apply_symm_apply]
    have hmem : W.node q.val q.isLt ∈ V0 := by
      simpa [CoreOrder.node, hqx] using hx
    have h := S.reg0 q.val q.isLt q.isLt hmem
    have hpos : posCore x = S.p q.val := by simp [posCore, q]
    rw [hpos]
    exact h
  have hposV1 : ∀ x : ↥core, x.val ∈ V1 →
      ∃ j : Fin V1.card, posCore x ∈ slotIco (77 * q0) L j := by
    intro x hx
    let q : Fin core.card := W.rank.symm x
    have hqx : (W.rank q).val = x.val := by rw [W.rank.apply_symm_apply]
    have hmem : W.node q.val q.isLt ∈ V1 := by
      simpa [CoreOrder.node, hqx] using hx
    obtain ⟨j, hjU, hpj⟩ := S.reg1 q.val q.isLt q.isLt hmem
    refine ⟨j, ?_⟩
    have hpos : posCore x = S.p q.val := by simp [posCore, q]
    rw [hpos]
    exact hpj
  have hposV2 : ∀ x : ↥core, x.val ∈ V2 →
      ∃ j : Fin V2.card, posCore x ∈ slotIco (98 * q0) L j := by
    intro x hx
    let q : Fin core.card := W.rank.symm x
    have hqx : (W.rank q).val = x.val := by rw [W.rank.apply_symm_apply]
    have hmem : W.node q.val q.isLt ∈ V2 := by
      simpa [CoreOrder.node, hqx] using hx
    obtain ⟨j, hjU, hpj⟩ := S.reg2 q.val q.isLt q.isLt hmem
    refine ⟨j, ?_⟩
    have hpos : posCore x = S.p q.val := by simp [posCore, q]
    rw [hpos]
    exact hpj
  -- V1 slot enumeration
  have hU1card : S.U1.card = V1.card := by
    rw [S.u1_card, prefCount_eq_card_of_subset W hV1sub]
  have hU1eq : S.U1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hU1card]
    simp
  have hwit1 : ∀ j : Fin V1.card, ∃ (i : ℕ) (hi : i < core.card),
      i < core.card ∧ W.node i hi ∈ V1 ∧ S.p i ∈ slotIco (77 * q0) L j := by
    intro j
    exact S.slot1_wit j (by rw [hU1eq]; exact Finset.mem_univ j)
  choose i1 hi1 hik1 hn1 hp1 using hwit1
  let zFun : Fin V1.card → ↥V1 := fun j => ⟨W.node (i1 j) (hi1 j), hn1 j⟩
  have hz_inj : Function.Injective zFun := by
    intro j1 j2 hEq
    have hnode_eq : W.node (i1 j1) (hi1 j1) = W.node (i1 j2) (hi1 j2) := by
      have := congrArg Subtype.val hEq
      simpa [zFun] using this
    have hidx : i1 j1 = i1 j2 := W.node_inj (hi1 j1) (hi1 j2) hnode_eq
    have hmem1 : S.p (i1 j1) ∈ slotIco (77 * q0) L j1 := hp1 j1
    have hmem2 : S.p (i1 j1) ∈ slotIco (77 * q0) L j2 := by
      rw [hidx]
      exact hp1 j2
    exact slotIco_disjoint hmem1 hmem2
  have hz_surj : Function.Surjective zFun := by
    intro x
    let q : Fin core.card := W.rank.symm ⟨x.val, hV1sub x.2⟩
    have hqx : (W.rank q).val = x.val := by rw [W.rank.apply_symm_apply]
    have hmemV1 : W.node q.val q.isLt ∈ V1 := by
      simpa [CoreOrder.node, hqx] using x.2
    obtain ⟨j, hjU, hpj⟩ := S.reg1 q.val q.isLt q.isLt hmemV1
    refine ⟨j, ?_⟩
    have hjU' : j ∈ S.U1 := by rw [hU1eq]; exact Finset.mem_univ j
    have hidx_eq : i1 j = q.val := S.slot1_unique (i1 j) q.val (hi1 j) q.isLt j j
        (hik1 j) q.isLt (hn1 j) hmemV1 hjU' hjU (hp1 j) hpj rfl
    apply Subtype.ext
    have hnode_eq : W.node (i1 j) (hi1 j) = W.node q.val q.isLt := by
      simp [CoreOrder.node, hidx_eq]
    have hzval : (zFun j).val = W.node (i1 j) (hi1 j) := rfl
    rw [hzval, hnode_eq]
    simpa [CoreOrder.node] using hqx
  let z : Fin V1.card ≃ ↥V1 := Equiv.ofBijective zFun ⟨hz_inj, hz_surj⟩
  have hpos_z : ∀ j : Fin V1.card,
      posCore ⟨(z j).val, hV1sub (z j).2⟩ ∈ slotIco (77 * q0) L j := by
    intro j
    have hzeq : (⟨(z j).val, hV1sub (z j).2⟩ : ↥core) = W.rank ⟨i1 j, hi1 j⟩ := by
      apply Subtype.ext
      simp [z, zFun, CoreOrder.node]
    rw [hzeq, hpos_rank]
    exact hp1 j
  -- V2 slot enumeration
  have hU2card : S.U2.card = V2.card := by
    rw [S.u2_card, prefCount_eq_card_of_subset W hV2sub]
  have hU2eq : S.U2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hU2card]
    simp
  have hwit2 : ∀ j : Fin V2.card, ∃ (i : ℕ) (hi : i < core.card),
      i < core.card ∧ W.node i hi ∈ V2 ∧ S.p i ∈ slotIco (98 * q0) L j := by
    intro j
    exact S.slot2_wit j (by rw [hU2eq]; exact Finset.mem_univ j)
  choose i2 hi2 hik2 hn2 hp2 using hwit2
  let wFun : Fin V2.card → ↥V2 := fun j => ⟨W.node (i2 j) (hi2 j), hn2 j⟩
  have hw_inj : Function.Injective wFun := by
    intro j1 j2 hEq
    have hnode_eq : W.node (i2 j1) (hi2 j1) = W.node (i2 j2) (hi2 j2) := by
      have := congrArg Subtype.val hEq
      simpa [wFun] using this
    have hidx : i2 j1 = i2 j2 := W.node_inj (hi2 j1) (hi2 j2) hnode_eq
    have hmem1 : S.p (i2 j1) ∈ slotIco (98 * q0) L j1 := hp2 j1
    have hmem2 : S.p (i2 j1) ∈ slotIco (98 * q0) L j2 := by
      rw [hidx]
      exact hp2 j2
    exact slotIco_disjoint hmem1 hmem2
  have hw_surj : Function.Surjective wFun := by
    intro x
    let q : Fin core.card := W.rank.symm ⟨x.val, hV2sub x.2⟩
    have hqx : (W.rank q).val = x.val := by rw [W.rank.apply_symm_apply]
    have hmemV2 : W.node q.val q.isLt ∈ V2 := by
      simpa [CoreOrder.node, hqx] using x.2
    obtain ⟨j, hjU, hpj⟩ := S.reg2 q.val q.isLt q.isLt hmemV2
    refine ⟨j, ?_⟩
    have hjU' : j ∈ S.U2 := by rw [hU2eq]; exact Finset.mem_univ j
    have hidx_eq : i2 j = q.val := S.slot2_unique (i2 j) q.val (hi2 j) q.isLt j j
        (hik2 j) q.isLt (hn2 j) hmemV2 hjU' hjU (hp2 j) hpj rfl
    apply Subtype.ext
    have hnode_eq : W.node (i2 j) (hi2 j) = W.node q.val q.isLt := by
      simp [CoreOrder.node, hidx_eq]
    have hwval : (wFun j).val = W.node (i2 j) (hi2 j) := rfl
    rw [hwval, hnode_eq]
    simpa [CoreOrder.node] using hqx
  let w : Fin V2.card ≃ ↥V2 := Equiv.ofBijective wFun ⟨hw_inj, hw_surj⟩
  have hpos_w : ∀ j : Fin V2.card,
      posCore ⟨(w j).val, hV2sub (w j).2⟩ ∈ slotIco (98 * q0) L j := by
    intro j
    have hweq : (⟨(w j).val, hV2sub (w j).2⟩ : ↥core) = W.rank ⟨i2 j, hi2 j⟩ := by
      apply Subtype.ext
      simp [w, wFun, CoreOrder.node]
    rw [hweq, hpos_rank]
    exact hp2 j
  -- Core edge colours
  have hK_edges : ∀ x y : ↥core, T.Adj x.val y.val →
      h3Dist (posCore x) (posCore y) ∈ S.K := by
    intro x y hadj
    obtain ⟨i, hi0, hcase⟩ := W.edge_cover x y hadj
    have hi : i.val < core.card := i.isLt
    have hmem := S.edge_mem i.val hi hi0 hi
    have hp_rank_i : posCore (W.rank i) = S.p i.val := by
      simpa using hpos_rank i.val i.isLt
    have hp_parent : posCore (W.rank (W.prev i hi0)) = S.p (W.parentIdx i.val hi hi0) := by
      have hlt_card : (W.prev i hi0).val < core.card := by
        have hlt := W.prev_lt i hi0
        have hilt := i.isLt
        omega
      have h := hpos_rank (W.prev i hi0).val hlt_card
      simpa [CoreOrder.parentIdx] using h
    have hcol_eq : W.edgeCol S.p i.val hi hi0 = h3Dist (posCore x) (posCore y) := by
      unfold CoreOrder.edgeCol
      rcases hcase with ⟨hix, hpy⟩ | ⟨hiy, hpx⟩
      · have hx' : x = W.rank i := hix.symm
        have hy' : y = W.rank (W.prev i hi0) := hpy.symm
        rw [hx', hy', hp_rank_i, hp_parent]
        exact h3Dist_comm _ _
      · have hx' : x = W.rank (W.prev i hi0) := hpx.symm
        have hy' : y = W.rank i := hiy.symm
        rw [hx', hy', hp_rank_i, hp_parent]
    rw [← hcol_eq]
    exact hmem
  let edgeIdx : Fin (core.card - 1) → Fin core.card := fun t =>
    ⟨t.val + 1, by have := t.isLt; have := W.card_pos; omega⟩
  have hedgeIdx_pos : ∀ t : Fin (core.card - 1), 0 < (edgeIdx t).val := by
    intro t
    simp [edgeIdx]
  let edgeColor : Fin (core.card - 1) → ℕ := fun t =>
    W.edgeCol S.p (edgeIdx t).val (edgeIdx t).isLt (hedgeIdx_pos t)
  have hedge_inj : Function.Injective edgeColor := by
    intro t1 t2 hEq
    have hEq' : W.edgeCol S.p (edgeIdx t1).val (edgeIdx t1).isLt (hedgeIdx_pos t1) =
        W.edgeCol S.p (edgeIdx t2).val (edgeIdx t2).isLt (hedgeIdx_pos t2) := by
      simpa [edgeColor] using hEq
    have hidx := S.edge_uniq (edgeIdx t1).val (edgeIdx t2).val
      (edgeIdx t1).isLt (edgeIdx t2).isLt (hedgeIdx_pos t1) (hedgeIdx_pos t2)
      (edgeIdx t1).isLt (edgeIdx t2).isLt hEq'
    apply Fin.ext
    have hv : (edgeIdx t1).val = (edgeIdx t2).val := hidx
    simp [edgeIdx] at hv
    omega
  have hedge_spec : ∀ t : Fin (core.card - 1), edgeColor t = W.edgeDist posCore t := by
    intro t
    have hcol : edgeColor t =
        W.edgeCol S.p (edgeIdx t).val (edgeIdx t).isLt (hedgeIdx_pos t) := rfl
    rw [hcol]
    unfold CoreOrder.edgeCol
    have hdist_unfold : W.edgeDist posCore t =
        h3Dist (posCore (W.rank (W.prev (edgeIdx t) (hedgeIdx_pos t))))
          (posCore (W.rank (edgeIdx t))) := rfl
    rw [hdist_unfold]
    have h1 : posCore (W.rank (edgeIdx t)) = S.p (edgeIdx t).val := by
      simpa using hpos_rank (edgeIdx t).val (edgeIdx t).isLt
    have h2 : posCore (W.rank (W.prev (edgeIdx t) (hedgeIdx_pos t))) =
        S.p (W.parentIdx (edgeIdx t).val (edgeIdx t).isLt (hedgeIdx_pos t)) := by
      have hlt_card : (W.prev (edgeIdx t) (hedgeIdx_pos t)).val < core.card := by
        have hlt := W.prev_lt (edgeIdx t) (hedgeIdx_pos t)
        have := (edgeIdx t).isLt
        omega
      have h := hpos_rank (W.prev (edgeIdx t) (hedgeIdx_pos t)).val hlt_card
      simpa [CoreOrder.parentIdx] using h
    rw [h1, h2]
  have hedge_cover : ∀ x y : ↥core, T.Adj x.val y.val →
      ∃ (t : Fin (core.card - 1)),
        edgeColor t = h3Dist (posCore x) (posCore y) ∧
        ((x = W.rank (edgeIdx t) ∧ y = W.rank (W.prev (edgeIdx t) (hedgeIdx_pos t))) ∨
         (y = W.rank (edgeIdx t) ∧ x = W.rank (W.prev (edgeIdx t) (hedgeIdx_pos t)))) := by
    intro x y hadj
    obtain ⟨i, hi0, hcase⟩ := W.edge_cover x y hadj
    let t : Fin (core.card - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hedgeIdx_t_val : (edgeIdx t).val = i.val := by
      simp [edgeIdx, t]
      omega
    have hfin : edgeIdx t = i := Fin.ext hedgeIdx_t_val
    refine ⟨t, ?_, ?_⟩
    · have hcol : edgeColor t = W.edgeCol S.p i.val i.isLt hi0 := by
        simp [edgeColor, hfin]
      have hp_rank_i : posCore (W.rank i) = S.p i.val := by
        simpa using hpos_rank i.val i.isLt
      have hp_parent : posCore (W.rank (W.prev i hi0)) = S.p (W.parentIdx i.val i.isLt hi0) := by
        have hlt_card : (W.prev i hi0).val < core.card := by
          have hlt := W.prev_lt i hi0
          have hilt := i.isLt
          omega
        have h := hpos_rank (W.prev i hi0).val hlt_card
        simpa [CoreOrder.parentIdx] using h
      have hdist : W.edgeCol S.p i.val i.isLt hi0 = h3Dist (posCore x) (posCore y) := by
        unfold CoreOrder.edgeCol
        rcases hcase with ⟨hix, hpy⟩ | ⟨hiy, hpx⟩
        · have hx' : x = W.rank i := hix.symm
          have hy' : y = W.rank (W.prev i hi0) := hpy.symm
          rw [hx', hy', hp_rank_i, hp_parent]
          exact h3Dist_comm _ _
        · have hx' : x = W.rank (W.prev i hi0) := hpx.symm
          have hy' : y = W.rank i := hiy.symm
          rw [hx', hy', hp_rank_i, hp_parent]
      rw [hcol, hdist]
    · have hprev_fin : W.prev (edgeIdx t) (hedgeIdx_pos t) = W.prev i hi0 := by
        simp [hfin]
      have hrank_edge : W.rank (edgeIdx t) = W.rank i := by rw [hfin]
      rcases hcase with ⟨hix, hpy⟩ | ⟨hiy, hpx⟩
      · left
        exact ⟨hix.symm.trans hrank_edge.symm,
          hpy.symm.trans (congrArg W.rank hprev_fin).symm⟩
      · right
        exact ⟨hiy.symm.trans hrank_edge.symm,
          hpx.symm.trans (congrArg W.rank hprev_fin).symm⟩
  have hedge_unique : ∀ x y x' y' : ↥core,
      T.Adj x.val y.val → T.Adj x'.val y'.val →
      h3Dist (posCore x) (posCore y) = h3Dist (posCore x') (posCore y') →
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
    intro x y x' y' hxy hxy' hdist
    obtain ⟨t, hte, hcanon⟩ := hedge_cover x y hxy
    obtain ⟨t', hte', hcanon'⟩ := hedge_cover x' y' hxy'
    have htt' : t = t' := hedge_inj (by rw [hte, hte', hdist])
    subst t'
    rcases hcanon with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases hcanon' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · left
      exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩
    · right
      exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩
    · right
      exact ⟨hy.trans hy'.symm, hx.trans hx'.symm⟩
    · left
      exact ⟨hy.trans hy'.symm, hx.trans hx'.symm⟩
  have himg_sub : Finset.univ.image edgeColor ⊆ S.K := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨t, -, rfl⟩ := hc
    exact S.edge_mem (edgeIdx t).val (edgeIdx t).isLt (hedgeIdx_pos t) (edgeIdx t).isLt
  have himg_card : (Finset.univ.image edgeColor).card = core.card - 1 := by
    rw [Finset.card_image_of_injective _ hedge_inj]
    simp
  have hK_eq : S.K = Finset.univ.image edgeColor := by
    refine (Finset.eq_of_subset_of_card_le himg_sub ?_).symm
    rw [S.K_card, himg_card]
  have hdy1 : ∀ s < L,
      (S.K.filter (fun c => c % (4 * L) = 2 * (0 + s))).card ≤ V1.card / 2 ^ s := by
    intro s hs
    simpa [hU1card] using S.inv1 s hs
  have hdy2 : ∀ s < L,
      (S.K.filter (fun c => c % (4 * L) = 2 * (L + s))).card ≤ V2.card / 2 ^ s := by
    intro s hs
    simpa [hU2card] using S.inv2 s hs
  exact {
    hV1sub := hV1sub
    hV2sub := hV2sub
    posCore := posCore
    posCore_injective := hpos_inj
    posV0 := hposV0
    posV1 := hposV1
    posV2 := hposV2
    z := z
    pos_z := hpos_z
    w := w
    pos_w := hpos_w
    edgeColor := edgeColor
    edgeColor_injective := hedge_inj
    edgeColor_spec := hedge_spec
    coreCols := S.K
    coreCols_card := S.K_card
    coreCols_eq_image := hK_eq
    coreCols_edges := hK_edges
    coreCols_edge_unique := hedge_unique
    dyadic1 := hdy1
    dyadic2 := hdy2
  }

/-- MPS Lemma 7.1 (small core tree slot embedding): given a rooted ordering of the
core tree and a partition of its vertices into `V0`, `V1`, `V2` satisfying the size
bounds, construct a `CoreSlotEmbedding` with injective core positions in the three
destination regions and distinct core-edge colours obeying the dyadic residue bounds. -/
theorem small_core_slot_embedding {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    (W : CoreOrder (T := T) core) {L q0 : ℕ}
    (hL : 16384 ≤ L) (hq : 4 ≤ q0)
    (hcore_le : core.card ≤ q0)
    (hV1sub : V1 ⊆ core) (hV2sub : V2 ⊆ core)
    (h01 : ∀ x, x ∈ V0 → x ∈ V1 → False)
    (h02 : ∀ x, x ∈ V0 → x ∈ V2 → False)
    (h12 : ∀ x, x ∈ V1 → x ∈ V2 → False)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2)
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hwidth2 : V2.card * (8 * L) ≤ q0)
    (hpow1 : V1.card < 2 ^ (L - 2))
    (hpow2 : V2.card < 2 ^ (L - 2)) :
    Nonempty (CoreSlotEmbedding W V0 V1 V2 L q0) := by
  obtain ⟨S⟩ := state_full W hL hq hcore_le hV1sub hV2sub h01 h02 h12 hcover
    hwidth1 hwidth2 hpow1 hpow2
  exact ⟨state_to_embedding W S hV1sub hV2sub⟩

lemma CoreSlotEmbedding.posCore_bounds {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    {W : CoreOrder (T := T) core} {L q0 : ℕ}
    (E : CoreSlotEmbedding W V0 V1 V2 L q0)
    (hqpos : 1 ≤ q0)
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hwidth2 : V2.card * (8 * L) ≤ q0)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2) :
    ∀ x : ↥core, 77 * q0 ≤ E.posCore x ∧ E.posCore x < 99 * q0 := by
  intro x
  rcases hcover x.val x.2 with h0 | h1 | h2
  · have hb := Finset.mem_Ico.mp (E.posV0 x h0)
    have hlo : 77 * q0 ≤ E.posCore x := by
      have h77 : 77 * q0 ≤ 90 * q0 := by nlinarith [hqpos]
      exact le_trans h77 hb.1
    have hhi : E.posCore x < 99 * q0 := by
      have h97 : 97 * q0 < 99 * q0 := by nlinarith [hqpos]
      exact lt_trans hb.2 h97
    exact ⟨hlo, hhi⟩
  · obtain ⟨j, hj⟩ := E.posV1 x h1
    have hb := slotIco_mem.mp hj
    have hlo : 77 * q0 ≤ E.posCore x := le_trans (Nat.le_add_right _ _) hb.1
    have hle : (j.val + 1) * (8 * L) ≤ V1.card * (8 * L) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
    have hstep : E.posCore x < 77 * q0 + (j.val + 1) * (8 * L) := by
      calc E.posCore x < 77 * q0 + j.val * (8 * L) + 8 * L := hb.2
        _ = 77 * q0 + (j.val + 1) * (8 * L) := by ring
    have hlt78 : E.posCore x < 78 * q0 := by
      calc E.posCore x < 77 * q0 + (j.val + 1) * (8 * L) := hstep
        _ ≤ 77 * q0 + V1.card * (8 * L) := Nat.add_le_add_left hle _
        _ ≤ 77 * q0 + q0 := Nat.add_le_add_left hwidth1 _
        _ = 78 * q0 := by ring
    have hhi : E.posCore x < 99 * q0 := by
      have h7899 : 78 * q0 < 99 * q0 := by nlinarith [hqpos]
      exact lt_trans hlt78 h7899
    exact ⟨hlo, hhi⟩
  · obtain ⟨j, hj⟩ := E.posV2 x h2
    have hb := slotIco_mem.mp hj
    have hlo : 77 * q0 ≤ E.posCore x := by
      have h7798 : 77 * q0 ≤ 98 * q0 := by nlinarith [hqpos]
      exact le_trans h7798 (le_trans (Nat.le_add_right _ _) hb.1)
    have hle : (j.val + 1) * (8 * L) ≤ V2.card * (8 * L) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
    have hhi : E.posCore x < 99 * q0 := by
      calc E.posCore x < 98 * q0 + j.val * (8 * L) + 8 * L := hb.2
        _ = 98 * q0 + (j.val + 1) * (8 * L) := by ring
        _ ≤ 98 * q0 + V2.card * (8 * L) := Nat.add_le_add_left hle _
        _ ≤ 98 * q0 + q0 := Nat.add_le_add_left hwidth2 _
        _ = 99 * q0 := by ring
    exact ⟨hlo, hhi⟩

lemma CoreSlotEmbedding.coreCols_sub_Icc {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core V0 V1 V2 : Finset (Fin (n + 1))}
    {W : CoreOrder (T := T) core} {L q0 : ℕ}
    (E : CoreSlotEmbedding W V0 V1 V2 L q0)
    (hqpos : 1 ≤ q0)
    (hwidth1 : V1.card * (8 * L) ≤ q0)
    (hwidth2 : V2.card * (8 * L) ≤ q0)
    (hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2) :
    E.coreCols ⊆ Finset.Icc 1 (22 * q0) := by
  classical
  have hbounds := E.posCore_bounds hqpos hwidth1 hwidth2 hcover
  intro c hc
  rw [E.coreCols_eq_image, Finset.mem_image] at hc
  obtain ⟨t, -, rfl⟩ := hc
  rw [Finset.mem_Icc]
  let i : Fin core.card :=
    ⟨t.val + 1, by have := t.isLt; have := W.card_pos; omega⟩
  have hi0 : 0 < i.val := by simp [i]
  have hdist : W.edgeDist E.posCore t =
      h3Dist (E.posCore (W.rank (W.prev i hi0))) (E.posCore (W.rank i)) := by
    unfold CoreOrder.edgeDist
    rfl
  have hspec := E.edgeColor_spec t
  constructor
  · rw [hspec, hdist, Nat.one_le_iff_ne_zero]
    intro hzero
    have hne : E.posCore (W.rank (W.prev i hi0)) ≠ E.posCore (W.rank i) := by
      intro heq
      have hrank_eq : W.rank (W.prev i hi0) = W.rank i := E.posCore_injective heq
      have hidx_eq : W.prev i hi0 = i := W.rank.injective hrank_eq
      have hlt := W.prev_lt i hi0
      have hval := congrArg Fin.val hidx_eq
      omega
    exact hne ((h3Dist_eq_zero_iff _ _).mp hzero)
  · rw [hspec, hdist]
    have hb1 := hbounds (W.rank (W.prev i hi0))
    have hb2 := hbounds (W.rank i)
    unfold h3Dist
    omega

-- ===== END H3_core_slot_wrapper.lean =====

end H3CoreSlotWrapper


-- ===== BEGIN H3_attach_leaves.lean =====


/-!
 MPS Section 7, bounded-hubs leaf attachment for Ringel `R2.H3`

This file isolates the deterministic leaf-attachment phase of the small-core
(`CaseC`) argument for `Arxiv.2001.02665.ringel_conjecture_large.R2.H3`.

 What is proved

The central object is a `HubSlotData`: an embedding of the pruned core into
`Fin (2n+1)` whose hub vertices sit in two reserved blocks of slots (type A in
`[77q, 78q)`, type B in `[98q, 99q)`, with `q = n/100`), whose non-hub core
vertices stay in `[90q, 99q)`, whose core edge colours are distinct and avoid
the leaf colours, and which satisfies the bounded-hub hypotheses (each hub has
`< 75q` leaf-neighbours, the type-A total is small, and every hub has at least
`L^4` leaves).

* `attach_leaves_to_hub` is the local attachment primitive: given a hub
  position `p`, a leaf colour `c ≤ n` and a sign choice such that the resulting
  position `p ± c` is in `Fin (2n+1)` and away from the occupied/core set, the
  leaf is placed at `p ± c`; its unique near-distance colour to `p` is `c`.
* `zigzag` is the zig-zag ordering of type-A slots. It is a bijection and gives
  the residue/slot invariant: consecutive same-parity hubs are separated by
  `L^4` in accumulated leaf count but by less than `16 L` in slot position.
* `bounded_hubs_leaf_attachment` attaches every leaf outside the core to its
  unique hub in an injective way, using all colours in `{1,...,n}` not already
  used by core edges, with pairwise distinct edge colours, avoiding all core
  vertices and core edge colours, and with the core embedding extended to a
  rainbow embedding of the whole tree (in the signed-difference sense used by
  the target reduction).

 Residual interface requirement

The hypothesis `D : HubSlotData n T` is precisely the output expected from the
core-slot embedding phase (MPS Lemma 7.1 / `small_core_slot_embedding`): it
contains the core positions, the hub slot intervals, distinct core edge colours
and the bounded-hub leaf partition. Composition with that phase and with the
large-hub subcase is left to the assembly file.
-/

namespace H3LeafAttach

open SimpleGraph

/-!  Near-distance colours on `Fin (2n+1)` -/

/-- The near-distance colour of an edge with endpoints `x, y` in `Fin N`. -/
def cycGap {N : ℕ} (x y : Fin N) : ℕ := min (x - y).val (y - x).val

lemma cycGap_comm {N : ℕ} (x y : Fin N) : cycGap x y = cycGap y x :=
  Nat.min_comm _ _

private lemma finDiff_le {N : ℕ} {x y : Fin N} (q_h : y.val ≤ x.val) :
    (x - y).val = x.val - y.val := by
  have q_hx := x.isLt
  have q_hy := y.isLt
  rw [Fin.val_sub]
  have q_hN : N - y.val + x.val = N + (x.val - y.val) := by omega
  rw [q_hN, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma finDiff_lt {N : ℕ} {x y : Fin N} (q_h : x.val < y.val) :
    (x - y).val = N - (y.val - x.val) := by
  have q_hx := x.isLt
  have q_hy := y.isLt
  rw [Fin.val_sub]
  have q_hN : N - y.val + x.val = N - (y.val - x.val) := by omega
  rw [q_hN, Nat.mod_eq_of_lt (by omega)]

private lemma finDiff_sum_other {N : ℕ} {x y : Fin N} (q_hne : x.val ≠ y.val) :
    (x - y).val + (y - x).val = N := by
  have q_hx := x.isLt
  have q_hy := y.isLt
  rcases lt_or_gt_of_ne q_hne with q_hlt | q_hgt
  · rw [finDiff_lt q_hlt, finDiff_le (le_of_lt q_hlt)]
    omega
  · rw [finDiff_le (le_of_lt q_hgt), finDiff_lt q_hgt]
    omega

private lemma finDiff_other {N : ℕ} {x y : Fin N} (q_hne : x.val ≠ y.val) :
    (y - x).val = N - (x - y).val := by
  have q_hsum := finDiff_sum_other q_hne
  omega

private lemma finDiff_zero {N : ℕ} {x y : Fin N} (q_h : x.val = y.val) :
    (x - y).val = 0 := by
  have q_hx := x.isLt
  rw [Fin.val_sub]
  have q_hN : N - y.val + x.val = N := by omega
  rw [q_hN, Nat.mod_self]

private lemma finDiff_pos {N : ℕ} {x y : Fin N} (q_h : x.val ≠ y.val) :
    0 < (x - y).val := by
  have q_hx := x.isLt
  have q_hy := y.isLt
  rcases lt_or_gt_of_ne q_h with q_hlt | q_hgt
  · rw [finDiff_lt q_hlt]; omega
  · rw [finDiff_le (le_of_lt q_hgt)]; omega

lemma cycGap_of_signed {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N}
    (q_h : x₁ - y₁ = x₂ - y₂ ∨ x₁ - y₁ = y₂ - x₂) :
    cycGap x₁ y₁ = cycGap x₂ y₂ := by
  have key : ∀ {x y u v : Fin N}, x - y = u - v →
      min (x - y).val (y - x).val = min (u - v).val (v - u).val := by
    intro x y u v q_hxyuv
    have q_hval := congrArg Fin.val q_hxyuv
    by_cases q_h1 : x.val = y.val
    · have q_hd1 : (x - y).val = 0 := finDiff_zero q_h1
      have q_hd1' : (y - x).val = 0 := finDiff_zero q_h1.symm
      have q_hd2 : (u - v).val = 0 := by omega
      have q_h2 : u.val = v.val := by
        by_contra q_hne
        have q_hpos := finDiff_pos (x := u) (y := v) q_hne
        omega
      have q_hd2' : (v - u).val = 0 := finDiff_zero q_h2.symm
      rw [q_hd1, q_hd1', q_hd2, q_hd2']
    · have q_hd1' : (y - x).val = N - (x - y).val := finDiff_other q_h1
      have q_hd2pos : 0 < (u - v).val := by omega
      have q_h2 : u.val ≠ v.val := by
        intro q_heq
        have q_hd2 := finDiff_zero q_heq
        omega
      have q_hd2' : (v - u).val = N - (u - v).val := finDiff_other q_h2
      rw [q_hd1', q_hd2', q_hval]
  rcases q_h with q_h | q_h
  · exact key q_h
  · have q_h1 := key q_h
    rw [cycGap_comm x₂ y₂]
    exact q_h1

/-- If `y` is obtained from `x` by adding `c ≤ n`, `c > 0`, the near-distance
colour is `c`. -/
lemma cycGap_plus {n : ℕ} {a c : ℕ} (q_ha : a < 2 * n + 1)
    (q_hac : a + c < 2 * n + 1) (q_hc0 : 0 < c) (q_hc : c ≤ n) :
    cycGap (⟨a, q_ha⟩ : Fin (2 * n + 1)) ⟨a + c, q_hac⟩ = c := by
  unfold cycGap
  have q_h1 : (⟨a, q_ha⟩ - ⟨a + c, q_hac⟩ : Fin (2 * n + 1)).val = 2 * n + 1 - c := by
    have q_h := finDiff_lt (N := 2 * n + 1) (x := (⟨a, q_ha⟩ : Fin (2 * n + 1)))
      (y := ⟨a + c, q_hac⟩) (by simp <;> omega)
    rw [q_h]
    simp
  have q_h2 : (⟨a + c, q_hac⟩ - ⟨a, q_ha⟩ : Fin (2 * n + 1)).val = c := by
    have q_h := finDiff_le (N := 2 * n + 1) (x := (⟨a + c, q_hac⟩ : Fin (2 * n + 1)))
      (y := ⟨a, q_ha⟩) (by simp)
    rw [q_h]
    simp
  rw [q_h1, q_h2, Nat.min_eq_right (by omega)]

/-- If `y` is obtained from `x` by subtracting `c ≤ n` without underflow, the
near-distance colour is `c`. -/
lemma cycGap_minus {n : ℕ} {a c : ℕ} (q_ha : a < 2 * n + 1)
    (q_hc_le : c ≤ a) (q_hc0 : 0 < c) (q_hc : c ≤ n) :
    cycGap (⟨a, q_ha⟩ : Fin (2 * n + 1)) ⟨a - c, by omega⟩ = c := by
  unfold cycGap
  have q_h1 : (⟨a, q_ha⟩ - ⟨a - c, by omega⟩ : Fin (2 * n + 1)).val = c := by
    have q_h := finDiff_le (N := 2 * n + 1) (x := (⟨a, q_ha⟩ : Fin (2 * n + 1)))
      (y := ⟨a - c, by omega⟩) (by simp <;> omega)
    simp only at q_h
    rw [q_h]
    omega
  have q_h2 : (⟨a - c, by omega⟩ - ⟨a, q_ha⟩ : Fin (2 * n + 1)).val = 2 * n + 1 - c := by
    have q_h := finDiff_lt (N := 2 * n + 1) (x := (⟨a - c, by omega⟩ : Fin (2 * n + 1)))
      (y := ⟨a, q_ha⟩) (by simp <;> omega)
    simp only at q_h
    rw [q_h]
    omega
  rw [q_h1, q_h2, Nat.min_eq_left (by omega)]

/-!  Order embeddings of complement colour sets -/

/-- Monotonicity gap lower bound for an order embedding of a finite set of naturals. -/
lemma embGap_lower {C : Finset ℕ} {N : ℕ} (q_hC : C.card = N)
    (i j : Fin N) (q_hij : i.val ≤ j.val) :
    j.val - i.val ≤ (C.orderEmbOfFin q_hC) j - (C.orderEmbOfFin q_hC) i := by
  set e := C.orderEmbOfFin q_hC
  have key : ∀ d : ℕ, ∀ (q_h : i.val + d < N),
      d ≤ e ⟨i.val + d, q_h⟩ - e i := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro q_h
      let j0 : Fin N := ⟨i.val + d, by omega⟩
      let j1 : Fin N := ⟨i.val + (d + 1), q_h⟩
      have q_hprev : d ≤ e j0 - e i := ih j0.isLt
      have q_hle0 : e i ≤ e j0 := e.monotone (by
        rw [Fin.le_def]; dsimp [j0]; omega)
      have q_hlt : j0 < j1 := by
        rw [Fin.lt_def]; dsimp [j0, j1]; omega
      have q_hstep : e j0 < e j1 := e.strictMono q_hlt
      change d + 1 ≤ e j1 - e i
      omega
  have q_hd : i.val + (j.val - i.val) < N := by omega
  have q_hres := key (j.val - i.val) q_hd
  have q_hj : (⟨i.val + (j.val - i.val), q_hd⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
  rw [q_hj] at q_hres
  exact q_hres

/-- Bounds on the `t`-th smallest element of `{1,...,n} \ C`: it is at least `t+1`,
at most `n`, at most `t+1+|C|`, and outside `C`. -/
lemma embBounds {n : ℕ} {C : Finset ℕ} {N : ℕ} (q_hC : (Finset.Icc 1 n \ C).card = N)
    (t : Fin N) :
    let e := (Finset.Icc 1 n \ C).orderEmbOfFin q_hC
    t.val + 1 ≤ e t ∧ e t ≤ n ∧ e t ≤ t.val + 1 + C.card ∧ e t ∉ C := by
  classical
  dsimp only
  set R := Finset.Icc 1 n \ C
  set e := R.orderEmbOfFin q_hC
  have q_hNpos : 0 < N := Nat.zero_lt_of_lt t.isLt
  have q_hmem : e t ∈ R := Finset.orderEmbOfFin_mem R q_hC t
  have q_hmem' := Finset.mem_sdiff.mp q_hmem
  have q_hle_n : e t ≤ n := (Finset.mem_Icc.mp q_hmem'.1).2
  have q_hnotC : e t ∉ C := q_hmem'.2
  have q_h0mem : e ⟨0, q_hNpos⟩ ∈ R := Finset.orderEmbOfFin_mem R q_hC ⟨0, q_hNpos⟩
  have q_h0ge : 1 ≤ e ⟨0, q_hNpos⟩ := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp q_h0mem).1).1
  have q_hge : t.val + 1 ≤ e t := by
    have q_hsub := embGap_lower q_hC ⟨0, q_hNpos⟩ t (by simp)
    change t.val - 0 ≤ e t - e ⟨0, q_hNpos⟩ at q_hsub
    have q_hmono : e ⟨0, q_hNpos⟩ ≤ e t := e.monotone (by simp [Fin.le_def])
    omega
  -- Count the elements of `{1,...,e t}` that are either in `C` or are among `e 0,...,e t`.
  let init := (Finset.univ.filter (fun i : Fin N => i ≤ t)).image e
  have q_hcover : Finset.Icc 1 (e t) ⊆ C ∪ init := by
    intro x q_hx
    by_cases q_hxC : x ∈ C
    · exact Finset.mem_union_left _ q_hxC
    · apply Finset.mem_union_right
      have q_hxR : x ∈ R := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp q_hx).1,
          (Finset.mem_Icc.mp q_hx).2.trans q_hle_n⟩, q_hxC⟩
      have q_hrange : Set.range e = (R : Set ℕ) := Finset.range_orderEmbOfFin R q_hC
      have q_hxr : x ∈ Set.range e := by rw [q_hrange]; exact q_hxR
      obtain ⟨i, rfl⟩ := q_hxr
      have q_hit : i ≤ t := e.le_iff_le.mp (Finset.mem_Icc.mp q_hx).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q_hit⟩, rfl⟩
  have q_hinit_card : init.card ≤ t.val + 1 := by
    have hcard : init.card ≤ (Finset.univ.filter (fun i : Fin N => i ≤ t)).card :=
      Finset.card_image_le
    have hrange : (Finset.univ.filter (fun i : Fin N => i ≤ t)).card ≤ t.val + 1 := by
      have hinj : Set.InjOn (fun i : Fin N => i.val)
          ↑(Finset.univ.filter (fun i : Fin N => i ≤ t)) := by
        intro a _ b _ q_hab; exact Fin.ext q_hab
      have hmap : ∀ i ∈ Finset.univ.filter (fun i : Fin N => i ≤ t), i.val ∈ Finset.range (t.val + 1) := by
        intro i q_hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp q_hi).2)
      have := Finset.card_le_card_of_injOn (fun i : Fin N => i.val) hmap hinj
      simpa using this
    exact hcard.trans hrange
  have q_hcard_le : (Finset.Icc 1 (e t)).card ≤ (C ∪ init).card := Finset.card_le_card q_hcover
  have q_hunion := Finset.card_union_le C init
  rw [Nat.card_Icc] at q_hcard_le
  refine ⟨q_hge, q_hle_n, ?_, q_hnotC⟩
  omega

/-!  The zig-zag slot reordering -/

/-- Zig-zag ordering of `Fin m`: even indices fill slots from the left, odd
indices fill slots from the right. -/
def foldSlot (m : ℕ) (j : Fin m) : Fin m :=
  Fin.mk (if (j.val % 2) = 0 then j.val / 2 else m - 1 - j.val / 2) (by
    split_ifs with q_hpar
    · exact lt_of_le_of_lt (Nat.div_le_self j.val 2) j.isLt
    · have q_hj := j.isLt; omega)

lemma foldSlot_injective (m : ℕ) : Function.Injective (foldSlot m) := by
  intro a b q_hab
  have q_hv : (foldSlot m a).val = (foldSlot m b).val := congrArg Fin.val q_hab
  unfold foldSlot at q_hv
  by_cases q_ha : a.val % 2 = 0 <;> by_cases q_hb : b.val % 2 = 0 <;>
    simp only [q_ha, q_hb, ↓reduceIte] at q_hv <;> apply Fin.ext <;> omega

noncomputable def foldEquiv (m : ℕ) : Fin m ≃ Fin m :=
  Equiv.ofBijective (foldSlot m)
    ((Fintype.bijective_iff_injective_and_card (foldSlot m)).mpr ⟨foldSlot_injective m, rfl⟩)

lemma foldSlot_zero (m : ℕ) (q_hm : 0 < m) : foldSlot m ⟨0, q_hm⟩ = ⟨0, q_hm⟩ := by
  apply Fin.ext
  simp [foldSlot]

lemma foldSlot_one (m : ℕ) (q_hm : 1 < m) : foldSlot m ⟨1, q_hm⟩ = ⟨m - 1, by omega⟩ := by
  apply Fin.ext
  simp [foldSlot]

lemma foldSlot_even {m : ℕ} (j : Fin m) (q_he : j.val % 2 = 0) :
    (foldSlot m j).val = j.val / 2 := by
  simp [foldSlot, q_he]

lemma foldSlot_odd {m : ℕ} (j : Fin m) (q_ho : j.val % 2 ≠ 0) :
    (foldSlot m j).val = m - 1 - j.val / 2 := by
  simp [foldSlot, q_ho]

lemma foldSlot_ne_zero_pos {m : ℕ} {j : Fin m} (q_hj : j.val ≠ 0) :
    0 < (foldSlot m j).val := by
  by_cases q_he : j.val % 2 = 0
  · rw [foldSlot_even j q_he]; omega
  · rw [foldSlot_odd j q_he]; omega

private lemma slotShift_bound {L d : ℕ} (q_hL : 16 * L < L ^ 4) (q_hd : 0 < d) :
    (d + 1) * (8 * L) < d * L ^ 4 := by
  have hA : d + 1 ≤ 2 * d := by omega
  have hB : (d + 1) * (8 * L) ≤ d * (16 * L) := by
    have q_htmp := Nat.mul_le_mul_right (8 * L) hA
    have q_heq : 2 * d * (8 * L) = d * (16 * L) := by ring
    rwa [q_heq] at q_htmp
  have hC : d * (16 * L) < d * L ^ 4 := Nat.mul_lt_mul_of_pos_left q_hL q_hd
  omega

private lemma slotDiff_lt {base step s t p q : ℕ}
    (q_hp_lo : base + s * step ≤ p)
    (q_hp_hi : p < base + s * step + step)
    (q_hq_lo : base + t * step ≤ q)
    (q_hq_hi : q < base + t * step + step)
    (q_hst : s < t) (q_hstep : 0 < step) :
    q - p < (t - s + 1) * step := by
  have hqu : q < base + (t + 1) * step := by
    have q_ht : t * step + step = (t + 1) * step := (Nat.succ_mul t step).symm
    omega
  have hsplit : base + (t + 1) * step = base + s * step + (t - s + 1) * step := by
    have q_hts : s + (t - s + 1) = t + 1 := by omega
    rw [← q_hts, Nat.add_mul]
    omega
  rw [hsplit] at hqu
  have hq_lt : q < p + (t - s + 1) * step := by
    calc q < base + s * step + (t - s + 1) * step := hqu
      _ ≤ p + (t - s + 1) * step := Nat.add_le_add_right q_hp_lo _
  have hXpos : 0 < (t - s + 1) * step := Nat.mul_pos (by omega) q_hstep
  rcases le_total p q with hpq | hqp
  · exact Nat.sub_lt_left_of_lt_add hpq hq_lt
  · rw [Nat.sub_eq_zero_of_le hqp]
    exact hXpos



/-!  Leaf neighbourhoods and the bounded-hub slot interface -/

/-- Leaf neighbours of a vertex in a graph on `Fin (n+1)`. -/
noncomputable def twigLeaves {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => T.Adj v u ∧ T.degree u = 1)

/-- Two oriented edges have the same unsigned finite cyclic difference. -/
private abbrev SameSignedGap {N : ℕ} {V : Type} (g : V → Fin N) (a b c d : V) : Prop :=
  g a - g b = g c - g d ∨ g a - g b = g d - g c

/-- Signed-difference rainbow predicate used by the target reduction. -/
def H3Rainbow (n : ℕ) {V : Type} (T : SimpleGraph V) (g : V → Fin (2 * n + 1)) : Prop :=
  ∀ (a b c d : V), T.Adj a b → T.Adj c d →
    SameSignedGap g a b c d → s(a, b) = s(c, d)

/-- Explicit output of the core-slot embedding phase, together with the
bounded-hub leaf partition needed for attachment.

The ordering `hubEnum` lists the type-A hubs (`j < V1.card`) first and the
type-B hubs afterwards.  Type-A hub `j` sits in the zig-zag slot
`77 q + foldSlot m j * 8 L`, type-B hub `j` in
`98 q + (j - m) * 8 L`.  All other core positions lie in `[90 q, 99 q)`.
-/
structure HubSlotData (n : ℕ) (T : SimpleGraph (Fin (n + 1))) where
  L : ℕ
  hL : 16384 ≤ L
  hq : 10000000000 ≤ n / 100
  core : Finset (Fin (n + 1))
  hubs : Finset (Fin (n + 1))
  V1 : Finset (Fin (n + 1))
  hHubsSub : hubs ⊆ core
  hV1Sub : V1 ⊆ hubs
  core_card_le : core.card ≤ n / 100
  hubEnum : Fin hubs.card ≃ ↥hubs
  V1_iff : ∀ j : Fin hubs.card, j.val < V1.card ↔ (hubEnum j).val ∈ V1
  pos : ↥core → Fin (2 * n + 1)
  pos_inj : Function.Injective pos
  hubPos : Fin hubs.card → Fin (2 * n + 1)
  hubPos_eq : ∀ j, hubPos j = pos ⟨(hubEnum j).val, hHubsSub (hubEnum j).2⟩
  slot_V1 : ∀ (j : Fin hubs.card) (q_hj : j.val < V1.card),
    77 * (n / 100) + (foldSlot V1.card ⟨j.val, q_hj⟩).val * (8 * L) ≤ (hubPos j).val ∧
    (hubPos j).val < 77 * (n / 100) + (foldSlot V1.card ⟨j.val, q_hj⟩).val * (8 * L) + 8 * L
  slot_V2 : ∀ (j : Fin hubs.card), ¬ j.val < V1.card →
    98 * (n / 100) + (j.val - V1.card) * (8 * L) ≤ (hubPos j).val ∧
    (hubPos j).val < 98 * (n / 100) + (j.val - V1.card) * (8 * L) + 8 * L
  nonV1_core_pos : ∀ x : ↥core, x.val ∉ V1 →
    90 * (n / 100) ≤ (pos x).val ∧ (pos x).val < 99 * (n / 100)
  coreCols : Finset ℕ
  coreCols_sub : coreCols ⊆ Finset.Icc 1 n
  coreCols_card : coreCols.card = core.card - 1
  coreCols_edges : ∀ x y : ↥core, T.Adj x.val y.val →
    cycGap (pos x) (pos y) ∈ coreCols
  coreCols_edge_unique : ∀ x y x' y' : ↥core,
    T.Adj x.val y.val → T.Adj x'.val y'.val →
    cycGap (pos x) (pos y) = cycGap (pos x') (pos y') →
    s(x.val, y.val) = s(x'.val, y'.val)
  core_compl_iff : ∀ w : Fin (n + 1), w ∉ core ↔
    ∃ v ∈ hubs, w ∈ twigLeaves T v
  hubs_L4 : ∀ j : Fin hubs.card, L ^ 4 ≤ (twigLeaves T (hubEnum j).val).card
  sum_hub_leaves : ∑ v ∈ hubs, (twigLeaves T v).card = n + 1 - core.card
  widthV1 : V1.card * (8 * L) ≤ n / 100
  widthV2 : (hubs \ V1).card * (8 * L) ≤ n / 100
  V1_nonempty : 1 ≤ V1.card
  V1_gt5 : 5 * (n / 100) < ∑ v ∈ V1, (twigLeaves T v).card
  V1_cases :
    (V1.card = 1 ∧ ∑ v ∈ V1, (twigLeaves T v).card < 75 * (n / 100)) ∨
    (2 ≤ V1.card ∧ ∑ v ∈ V1, (twigLeaves T v).card ≤ 10 * (n / 100))


/-- Attach all outside-core leaves to their hubs, extending the core-slot
embedding to a rainbow embedding of the whole tree. -/
theorem bounded_hubs_leaf_attachment
    {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (D : HubSlotData n T) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1),
      (∀ x : ↥D.core, g x.val = D.pos x) ∧
      (∀ u v, T.Adj u v → g u ≠ g v) ∧
      H3Rainbow n T g := by
  classical
  set scale := n / 100 with q_hscale_def
  set L := D.L with q_hL_def
  set m := D.V1.card with q_hm_def
  set ell := D.hubs.card with q_hell_def
  have hL : 16384 ≤ L := by rw [q_hL_def]; exact D.hL
  have hq : 10000000000 ≤ scale := by rw [q_hscale_def]; exact D.hq
  have q_hm_add_V2 : (D.hubs \ D.V1).card + m = ell := by
    rw [q_hm_def, q_hell_def]
    exact Finset.card_sdiff_add_card_eq_card D.hV1Sub
  have q_hm_le_ell : m ≤ ell := by omega
  have q_hV1card_pos : 0 < D.V1.card := by
    have := D.V1_nonempty; omega
  have q_hV1_le_hubs : D.V1.card ≤ D.hubs.card := Finset.card_le_card D.hV1Sub
  have q_hhubs_le_core : D.hubs.card ≤ D.core.card := Finset.card_le_card D.hHubsSub
  have q_hcore_pos : 0 < D.core.card := lt_of_lt_of_le (lt_of_lt_of_le q_hV1card_pos q_hV1_le_hubs) q_hhubs_le_core
  have q_hcore_card_le : D.core.card ≤ scale := by
    rw [q_hscale_def]; exact D.core_card_le
  -- Counts of leaf-neighbours in the chosen hub enumeration.
  let d : Fin ell → ℕ := fun idx => (twigLeaves T (D.hubEnum idx).val).card
  have q_hd_ge : ∀ idx : Fin ell, L ^ 4 ≤ d idx := by
    intro idx
    rw [q_hL_def]
    exact D.hubs_L4 idx
  let dNat : ℕ → ℕ := fun i => if q_h : i < ell then d ⟨i, q_h⟩ else 0
  let prefTotal : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, dNat i
  have q_hpref_step : ∀ (k : ℕ) (q_hk : k < ell),
      prefTotal (k + 1) = prefTotal k + d ⟨k, q_hk⟩ := by
    intro k q_hk
    unfold prefTotal
    rw [Finset.sum_range_succ]
    have q_hk' : dNat k = d ⟨k, q_hk⟩ := by
      unfold dNat
      rw [dif_pos q_hk]
    rw [q_hk']
  have q_hpref_gap : ∀ a k : ℕ, a + k ≤ ell → prefTotal a + k * L ^ 4 ≤ prefTotal (a + k) := by
    intro a k q_hle
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega)
      have q_hst := q_hpref_step (a + k) (by omega)
      have q_hd_lb := q_hd_ge ⟨a + k, by omega⟩
      have q_hring : (k + 1) * L ^ 4 = k * L ^ 4 + L ^ 4 := by ring
      have q_heq_ak : a + (k + 1) = a + k + 1 := by omega
      rw [q_heq_ak, q_hst, q_hring]
      omega
  have q_hpref_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ ell → prefTotal a ≤ prefTotal b := by
    intro a b q_hab q_hbl
    have q_h := q_hpref_gap a (b - a) (by omega)
    have q_heq : a + (b - a) = b := by omega
    rw [q_heq] at q_h
    omega
  have q_hsum_univ : ∑ idx : Fin ell, d idx = ∑ v ∈ D.hubs, (twigLeaves T v).card := by
    dsimp only [d, ell]
    have := Fintype.sum_equiv D.hubEnum
      (fun idx : Fin D.hubs.card => (twigLeaves T (D.hubEnum idx).val).card)
      (fun v : ↥D.hubs => (twigLeaves T v.val).card) (fun _ => rfl)
    exact this.trans (Finset.sum_coe_sort D.hubs (fun v => (twigLeaves T v).card))
  have q_hpref_all : prefTotal ell = n + 1 - D.core.card := by
    dsimp only [prefTotal, dNat]
    rw [← Finset.sum_fin_eq_sum_range d]
    exact q_hsum_univ.trans D.sum_hub_leaves
  have q_hpref_m_fin : prefTotal m = ∑ j : Fin m, d ⟨j.val, by omega⟩ := by
    dsimp only [prefTotal]
    have q_hrange : ∑ i ∈ Finset.range m, dNat i =
        ∑ i ∈ Finset.range m, if q_h : i < m then d ⟨i, by omega⟩ else 0 := by
      apply Finset.sum_congr rfl
      intro i q_hi
      have q_him : i < m := Finset.mem_range.mp q_hi
      have q_hie : i < ell := by omega
      unfold dNat
      rw [dif_pos q_hie, dif_pos q_him]
    rw [q_hrange]
    exact (Finset.sum_fin_eq_sum_range (fun j : Fin m => d ⟨j.val, by omega⟩)).symm
  have q_hpref_m : prefTotal m = ∑ v ∈ D.V1, (twigLeaves T v).card := by
    rw [q_hpref_m_fin]
    dsimp only [d]
    let v1Index : Fin m ≃ ↥D.V1 :=
      { toFun := fun j =>
          ⟨(D.hubEnum ⟨j.val, by omega⟩).val,
            (D.V1_iff ⟨j.val, by omega⟩).mp j.isLt⟩
        invFun := fun v =>
          let j := D.hubEnum.symm ⟨v.val, D.hV1Sub v.property⟩
          ⟨j.val, by
            have q_hvmem : (D.hubEnum j).val ∈ D.V1 := by
              have : (D.hubEnum j).val = v.val := by
                dsimp [j]
                rw [D.hubEnum.apply_symm_apply]
              rw [this]; exact v.property
            exact (D.V1_iff j).mpr q_hvmem⟩
        left_inv := fun j => by
          apply Fin.ext
          dsimp only
          have := congrArg Fin.val (D.hubEnum.symm_apply_apply ⟨j.val, by omega⟩)
          exact this
        right_inv := fun v => by
          apply Subtype.ext
          dsimp only
          rw [D.hubEnum.apply_symm_apply] }
    have q_hsum_congr :
        ∑ j : Fin m, (twigLeaves T (D.hubEnum ⟨j.val, by omega⟩).val).card =
        ∑ v : ↥D.V1, (twigLeaves T v.val).card :=
      Fintype.sum_equiv v1Index _ _ (fun _ => rfl)
    exact q_hsum_congr.trans (Finset.sum_coe_sort D.V1 (fun v => (twigLeaves T v).card))
  -- Core colour set complement and its ordered enumeration.
  let freeColours := Finset.Icc 1 n \ D.coreCols
  have q_hC_rem_card : freeColours.card = prefTotal ell := by
    have q_h1 : freeColours.card + D.coreCols.card = (Finset.Icc 1 n).card :=
      Finset.card_sdiff_add_card_eq_card D.coreCols_sub
    have q_h2 : (Finset.Icc 1 n).card = n := by simp
    have q_hh1 : freeColours.card + (D.core.card - 1) = n := by
      rw [D.coreCols_card, q_h2] at q_h1
      exact q_h1
    rw [q_hpref_all]
    omega
  let colourOrder := freeColours.orderEmbOfFin q_hC_rem_card
  have q_hcol_bounds : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      ∀ r : Fin (prefTotal ell),
        r.val + 1 ≤ colourOrder r ∧ colourOrder r ≤ n ∧ colourOrder r ≤ r.val + 1 + D.coreCols.card ∧ colourOrder r ∉ D.coreCols := by
    intro _ r
    exact embBounds q_hC_rem_card r
  -- Width and position bounds for the two hub zones.
  have q_hwidthV1 : m * (8 * L) ≤ scale := by
    have := D.widthV1
    simpa [q_hm_def, q_hL_def, q_hscale_def] using this
  have q_hwidthV2 : (D.hubs \ D.V1).card * (8 * L) ≤ scale := by
    have := D.widthV2
    simpa [q_hL_def, q_hscale_def] using this
  let q_hubCoord : Fin ell → ℕ := fun idx => (D.hubPos idx).val
  have q_hhubCoord_V1 : ∀ (j : ℕ) (q_hj : j < m),
      77 * scale + (foldSlot m ⟨j, q_hj⟩).val * (8 * L) ≤ q_hubCoord ⟨j, by omega⟩ ∧
      q_hubCoord ⟨j, by omega⟩ < 77 * scale + (foldSlot m ⟨j, q_hj⟩).val * (8 * L) + 8 * L := by
    intro j q_hj
    have q_hjell : j < ell := by omega
    have q_hjD : j < D.V1.card := by rw [← q_hm_def]; exact q_hj
    have q_hz : foldSlot m ⟨j, q_hj⟩ = foldSlot D.V1.card ⟨j, q_hjD⟩ := by
      apply Fin.ext
      rfl
    have q_hslot := D.slot_V1 ⟨j, q_hjell⟩ q_hjD
    rw [← q_hz]
    simpa [q_hubCoord, q_hscale_def, q_hL_def] using q_hslot
  have q_hhubCoord_V2 : ∀ (idx : Fin ell), ¬ idx.val < m →
      98 * scale + (idx.val - m) * (8 * L) ≤ q_hubCoord idx ∧
      q_hubCoord idx < 98 * scale + (idx.val - m) * (8 * L) + 8 * L := by
    intro idx q_hnlt
    have q_hnltD : ¬ idx.val < D.V1.card := by rw [← q_hm_def]; exact q_hnlt
    have q_hslot := D.slot_V2 idx q_hnltD
    simpa [q_hubCoord, q_hm_def, q_hscale_def, q_hL_def] using q_hslot
  have q_hhubCoord_V1_in : ∀ (idx : Fin ell), idx.val < m →
      77 * scale ≤ q_hubCoord idx ∧ q_hubCoord idx < 78 * scale := by
    intro idx q_hlt
    have q_hI := q_hhubCoord_V1 idx.val q_hlt
    have q_hi : (⟨idx.val, by omega⟩ : Fin ell) = idx := Fin.ext rfl
    rw [q_hi] at q_hI
    have q_hz_ub : (foldSlot m ⟨idx.val, q_hlt⟩).val * (8 * L) + 8 * L ≤ m * (8 * L) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (foldSlot m ⟨idx.val, q_hlt⟩).isLt)
    constructor <;> omega
  have q_hhubCoord_V2_in : ∀ (idx : Fin ell), ¬ idx.val < m →
      98 * scale ≤ q_hubCoord idx ∧ q_hubCoord idx < 99 * scale := by
    intro idx q_hnlt
    have q_hI := q_hhubCoord_V2 idx q_hnlt
    have q_hcard_eq : (D.hubs \ D.V1).card = ell - m := by omega
    have q_hz_ub : (idx.val - m) * (8 * L) + 8 * L ≤ (D.hubs \ D.V1).card * (8 * L) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    constructor <;> omega

  -- The unique hub of every non-core vertex.
  let q_hostHub : (w : Fin (n + 1)) → w ∉ D.core → Fin (n + 1) :=
    fun w q_hw => ((D.core_compl_iff w).mp q_hw).choose
  have q_hhub_hubs : ∀ (w : Fin (n + 1)) (q_hw : w ∉ D.core), q_hostHub w q_hw ∈ D.hubs :=
    fun w q_hw => ((D.core_compl_iff w).mp q_hw).choose_spec.1
  have q_hhub_leaf : ∀ (w : Fin (n + 1)) (q_hw : w ∉ D.core), w ∈ twigLeaves T (q_hostHub w q_hw) :=
    fun w q_hw => ((D.core_compl_iff w).mp q_hw).choose_spec.2
  have q_hhub_adj : ∀ (w : Fin (n + 1)) (q_hw : w ∉ D.core), T.Adj (q_hostHub w q_hw) w := by
    intro w q_hw
    have q_h := q_hhub_leaf w q_hw
    simp only [twigLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at q_h
    exact q_h.1
  have q_hhub_deg : ∀ (w : Fin (n + 1)) (q_hw : w ∉ D.core), T.degree w = 1 := by
    intro w q_hw
    have q_h := q_hhub_leaf w q_hw
    simp only [twigLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at q_h
    exact q_h.2
  let leafEquiv : ∀ idx : Fin ell, ↥(twigLeaves T (D.hubEnum idx).val) ≃ Fin (d idx) :=
    fun idx => Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let q_hubRank : {w : Fin (n + 1) // w ∉ D.core} → Fin ell :=
    fun w => D.hubEnum.symm ⟨q_hostHub w.val w.property, q_hhub_hubs w.val w.property⟩
  have q_hhubRank_val : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      (D.hubEnum (q_hubRank w)).val = q_hostHub w.val w.property := by
    intro w
    dsimp only [q_hubRank]
    rw [D.hubEnum.apply_symm_apply]
  have q_hleaf_mem_hubRank : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      w.val ∈ twigLeaves T (D.hubEnum (q_hubRank w)).val := by
    intro w
    rw [q_hhubRank_val w]
    exact q_hhub_leaf w.val w.property
  let slotRank : (w : {w : Fin (n + 1) // w ∉ D.core}) → Fin (d (q_hubRank w)) :=
    fun w => leafEquiv (q_hubRank w) ⟨w.val, q_hleaf_mem_hubRank w⟩
  have q_hrank_lt : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      prefTotal (q_hubRank w).val + (slotRank w).val < prefTotal ell := by
    intro w
    have q_hst := q_hpref_step (q_hubRank w).val (q_hubRank w).isLt
    have q_hd_eq : d ⟨(q_hubRank w).val, (q_hubRank w).isLt⟩ = d (q_hubRank w) := rfl
    rw [q_hd_eq] at q_hst
    have q_hmono := q_hpref_mono (by have := (q_hubRank w).isLt; omega : (q_hubRank w).val + 1 ≤ ell) (le_refl ell)
    have q_ha := (slotRank w).isLt
    omega
  let leafRank : {w : Fin (n + 1) // w ∉ D.core} → Fin (prefTotal ell) :=
    fun w => ⟨prefTotal (q_hubRank w).val + (slotRank w).val, q_hrank_lt w⟩
  have q_hrank_val : ∀ w, (leafRank w).val = prefTotal (q_hubRank w).val + (slotRank w).val := fun _ => rfl
  have q_hrank_inj : Function.Injective leafRank := by
    intro w₁ w₂ q_heq
    have q_hval := congrArg Fin.val q_heq
    rw [q_hrank_val w₁, q_hrank_val w₂] at q_hval
    have q_hr_eq : q_hubRank w₁ = q_hubRank w₂ := by
      by_contra q_hne
      rcases lt_trichotomy (q_hubRank w₁).val (q_hubRank w₂).val with q_hlt | q_h0 | q_hgt
      · have q_hst := q_hpref_step (q_hubRank w₁).val (q_hubRank w₁).isLt
        have q_hd_eq : d ⟨(q_hubRank w₁).val, (q_hubRank w₁).isLt⟩ = d (q_hubRank w₁) := rfl
        rw [q_hd_eq] at q_hst
        have q_hmono := q_hpref_mono (by omega : (q_hubRank w₁).val + 1 ≤ (q_hubRank w₂).val)
          (le_of_lt (q_hubRank w₂).isLt)
        have q_ha : (slotRank w₁).val < d (q_hubRank w₁) := (slotRank w₁).isLt
        omega
      · exact q_hne (Fin.ext q_h0)
      · have q_hst := q_hpref_step (q_hubRank w₂).val (q_hubRank w₂).isLt
        have q_hd_eq : d ⟨(q_hubRank w₂).val, (q_hubRank w₂).isLt⟩ = d (q_hubRank w₂) := rfl
        rw [q_hd_eq] at q_hst
        have q_hmono := q_hpref_mono (by omega : (q_hubRank w₂).val + 1 ≤ (q_hubRank w₁).val)
          (le_of_lt (q_hubRank w₁).isLt)
        have q_ha : (slotRank w₂).val < d (q_hubRank w₂) := (slotRank w₂).isLt
        omega
    have q_hcum_eq : prefTotal (q_hubRank w₁).val = prefTotal (q_hubRank w₂).val := by rw [q_hr_eq]
    have q_ha_val : (slotRank w₁).val = (slotRank w₂).val := by omega
    have q_hloc_eq : ∀ (w : {w : Fin (n + 1) // w ∉ D.core}) (idx : Fin ell) (q_h : q_hubRank w = idx),
        ((leafEquiv idx) ⟨w.val, by rw [← q_h, q_hhubRank_val w]; exact q_hhub_leaf w.val w.property⟩).val =
          (slotRank w).val := by
      intro w idx q_h; subst q_h; rfl
    have q_hsame : (leafEquiv (q_hubRank w₂)) ⟨w₁.val, by
          rw [← q_hr_eq, q_hhubRank_val w₁]; exact q_hhub_leaf w₁.val w₁.property⟩ =
        (leafEquiv (q_hubRank w₂)) ⟨w₂.val, by
          rw [q_hhubRank_val w₂]; exact q_hhub_leaf w₂.val w₂.property⟩ := by
      apply Fin.ext
      rw [q_hloc_eq w₁ (q_hubRank w₂) q_hr_eq, q_hloc_eq w₂ (q_hubRank w₂) rfl, q_ha_val]
    have q_hw_sub := (leafEquiv (q_hubRank w₂)).injective q_hsame
    have q_hval_eq : w₁.val = w₂.val :=
      congrArg (fun x : ↥(twigLeaves T (D.hubEnum (q_hubRank w₂)).val) => x.val) q_hw_sub
    exact Subtype.ext q_hval_eq
  let inkCol : {w : Fin (n + 1) // w ∉ D.core} → ℕ := fun w => colourOrder (leafRank w)
  have q_hink_inj : Function.Injective inkCol :=
    fun _ _ q_h => q_hrank_inj (colourOrder.injective q_h)
  have q_hink_bounds : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      (leafRank w).val + 1 ≤ inkCol w ∧ inkCol w ≤ n ∧
      inkCol w ≤ (leafRank w).val + 1 + D.coreCols.card ∧ inkCol w ∉ D.coreCols := by
    intro w
    have q_h := embBounds q_hC_rem_card (leafRank w)
    simpa [inkCol, colourOrder, freeColours] using q_h
  -- Bounds on colours assigned to type-A leaves.
  have q_hcoreCols_card_le : D.coreCols.card ≤ scale := by
    rw [D.coreCols_card]
    omega
  have q_hcol_V1_ub : ∀ w : {w : Fin (n + 1) // w ∉ D.core}, (q_hubRank w).val < m →
      (m = 1 ∧ inkCol w ≤ 76 * scale) ∨ (2 ≤ m ∧ inkCol w ≤ 11 * scale) := by
    intro w q_hlt
    have q_hob := q_hink_bounds w
    have q_hrk_ub : (leafRank w).val < prefTotal m := by
      have q_hst := q_hpref_step (q_hubRank w).val (q_hubRank w).isLt
      have q_hd_eq : d ⟨(q_hubRank w).val, (q_hubRank w).isLt⟩ = d (q_hubRank w) := rfl
      rw [q_hd_eq] at q_hst
      have q_hmono := q_hpref_mono (by omega : (q_hubRank w).val + 1 ≤ m) q_hm_le_ell
      have q_ha : (slotRank w).val < d (q_hubRank w) := (slotRank w).isLt
      rw [q_hrank_val w]
      omega
    rcases D.V1_cases with ⟨q_hm1, q_hsum75⟩ | ⟨q_hm2, q_hsum10⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [q_hm_def]; exact q_hm1
      · rw [← q_hpref_m] at q_hsum75
        omega
    · right
      refine ⟨?_, ?_⟩
      · rw [q_hm_def]; exact q_hm2
      · rw [← q_hpref_m] at q_hsum10
        omega
  have q_hL4_gt16L : 16 * L < L ^ 4 := by
    have q_h16 : 16 < L ^ 3 := by
      have q_hbase : (16 : ℕ) < 16384 ^ 3 := by norm_num
      exact lt_of_lt_of_le q_hbase (Nat.pow_le_pow_left hL 3)
    have q_hLpos : 0 < L := by omega
    have q_hmul := Nat.mul_lt_mul_of_pos_right q_h16 q_hLpos
    have q_hpow : L ^ 3 * L = L ^ 4 := by ring
    rwa [q_hpow] at q_hmul
  let placeCoord : {w : Fin (n + 1) // w ∉ D.core} → ℕ := fun w =>
    if (q_hubRank w).val < m ∧ (q_hubRank w).val % 2 = 0 then
      q_hubCoord (q_hubRank w) - inkCol w
    else
      q_hubCoord (q_hubRank w) + inkCol w
  have q_hm_pos : 1 ≤ m := by rw [q_hm_def]; exact D.V1_nonempty
  have q_hm0 : 0 < m := by omega
  have q_hn_q0 : 100 * scale ≤ n := by rw [q_hscale_def]; exact Nat.mul_div_le n 100
  -- Shifting two same-orientation type-A leaves preserves order in the opposite direction.
  have q_htype1_lt : ∀ (w₁ w₂ : {w : Fin (n + 1) // w ∉ D.core}),
      (q_hubRank w₁).val < m → (q_hubRank w₁).val % 2 = 0 →
      (q_hubRank w₂).val < m → (q_hubRank w₂).val % 2 = 0 →
      (q_hubRank w₁).val < (q_hubRank w₂).val → placeCoord w₂ < placeCoord w₁ := by
    intro w₁ w₂ q_hm1 q_he1 q_hm2 q_he2 q_hlt
    set q₁ := (q_hubRank w₁).val / 2 with hq₁_def
    set q₂ := (q_hubRank w₂).val / 2 with hq₂_def
    have q_hq_lt : q₁ < q₂ := by omega
    have q_h1_I := q_hhubCoord_V1 (q_hubRank w₁).val q_hm1
    have q_h2_I := q_hhubCoord_V1 (q_hubRank w₂).val q_hm2
    have q_hi1 : (⟨(q_hubRank w₁).val, by omega⟩ : Fin ell) = q_hubRank w₁ := Fin.ext rfl
    have q_hi2 : (⟨(q_hubRank w₂).val, by omega⟩ : Fin ell) = q_hubRank w₂ := Fin.ext rfl
    rw [q_hi1] at q_h1_I; rw [q_hi2] at q_h2_I
    have q_hzg1 : (foldSlot m ⟨(q_hubRank w₁).val, q_hm1⟩).val = q₁ := by
      rw [foldSlot_even (⟨(q_hubRank w₁).val, q_hm1⟩ : Fin m) q_he1]
    have q_hzg2 : (foldSlot m ⟨(q_hubRank w₂).val, q_hm2⟩).val = q₂ := by
      rw [foldSlot_even (⟨(q_hubRank w₂).val, q_hm2⟩ : Fin m) q_he2]
    rw [q_hzg1] at q_h1_I; rw [q_hzg2] at q_h2_I
    have q_hpos_diff : q_hubCoord (q_hubRank w₂) - q_hubCoord (q_hubRank w₁) < (q₂ - q₁) * L ^ 4 := by
      have q_hstep := slotDiff_lt q_h1_I.1 q_h1_I.2 q_h2_I.1 q_h2_I.2 q_hq_lt (by omega : 0 < 8 * L)
      have q_hshift := slotShift_bound q_hL4_gt16L (by omega : 0 < q₂ - q₁)
      exact lt_trans q_hstep q_hshift
    have q_hrk_diff : (q₂ - q₁) * L ^ 4 < inkCol w₂ - inkCol w₁ := by
      have q_hst1 := q_hpref_step (q_hubRank w₁).val (q_hubRank w₁).isLt
      have q_hd_eq : d ⟨(q_hubRank w₁).val, (q_hubRank w₁).isLt⟩ = d (q_hubRank w₁) := rfl
      rw [q_hd_eq] at q_hst1
      have q_hgap := q_hpref_gap ((q_hubRank w₁).val + 1)
        ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) (by omega)
      have q_heq_r2 : (q_hubRank w₁).val + 1 + ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) =
          (q_hubRank w₂).val := by omega
      rw [q_heq_r2] at q_hgap
      have q_hmul_ge : (q₂ - q₁) * L ^ 4 ≤
          ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) * L ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
      have q_ha1 : (slotRank w₁).val < d (q_hubRank w₁) := (slotRank w₁).isLt
      have q_hrk_le : (leafRank w₁).val ≤ (leafRank w₂).val := by
        rw [q_hrank_val w₁, q_hrank_val w₂]; omega
      have q_hcol_ge := embGap_lower q_hC_rem_card (leafRank w₁) (leafRank w₂) q_hrk_le
      change (leafRank w₂).val - (leafRank w₁).val ≤ inkCol w₂ - inkCol w₁ at q_hcol_ge
      rw [q_hrank_val w₁, q_hrank_val w₂] at q_hcol_ge
      omega
    have q_hc1_ub := q_hcol_V1_ub w₁ q_hm1
    have q_hc2_ub := q_hcol_V1_ub w₂ q_hm2
    have q_hp1_b := q_hhubCoord_V1_in (q_hubRank w₁) q_hm1
    have q_hp2_b := q_hhubCoord_V1_in (q_hubRank w₂) q_hm2
    dsimp only [placeCoord]
    rw [if_pos ⟨q_hm2, q_he2⟩, if_pos ⟨q_hm1, q_he1⟩]
    rcases q_hc1_ub with ⟨_, q_h1b⟩ | ⟨_, q_h1b⟩ <;>
      rcases q_hc2_ub with ⟨_, q_h2b⟩ | ⟨_, q_h2b⟩ <;> omega
  -- Shifting two odd-slot type-A leaves preserves order.
  have q_htype2_lt : ∀ (w₁ w₂ : {w : Fin (n + 1) // w ∉ D.core}),
      (q_hubRank w₁).val < m → (q_hubRank w₁).val % 2 ≠ 0 →
      (q_hubRank w₂).val < m → (q_hubRank w₂).val % 2 ≠ 0 →
      (q_hubRank w₁).val < (q_hubRank w₂).val → placeCoord w₁ < placeCoord w₂ := by
    intro w₁ w₂ q_hm1 q_ho1 q_hm2 q_ho2 q_hlt
    set q₁ := (q_hubRank w₁).val / 2 with hq₁_def
    set q₂ := (q_hubRank w₂).val / 2 with hq₂_def
    have q_hq_lt : q₁ < q₂ := by omega
    set s₁ := m - 1 - q₁ with q_hs₁_def
    set s₂ := m - 1 - q₂ with q_hs₂_def
    have q_h1_I := q_hhubCoord_V1 (q_hubRank w₁).val q_hm1
    have q_h2_I := q_hhubCoord_V1 (q_hubRank w₂).val q_hm2
    have q_hi1 : (⟨(q_hubRank w₁).val, by omega⟩ : Fin ell) = q_hubRank w₁ := Fin.ext rfl
    have q_hi2 : (⟨(q_hubRank w₂).val, by omega⟩ : Fin ell) = q_hubRank w₂ := Fin.ext rfl
    rw [q_hi1] at q_h1_I; rw [q_hi2] at q_h2_I
    have q_hzg1 : (foldSlot m ⟨(q_hubRank w₁).val, q_hm1⟩).val = s₁ := by
      rw [foldSlot_odd (⟨(q_hubRank w₁).val, q_hm1⟩ : Fin m) q_ho1]
    have q_hzg2 : (foldSlot m ⟨(q_hubRank w₂).val, q_hm2⟩).val = s₂ := by
      rw [foldSlot_odd (⟨(q_hubRank w₂).val, q_hm2⟩ : Fin m) q_ho2]
    rw [q_hzg1] at q_h1_I; rw [q_hzg2] at q_h2_I
    have q_hpos_diff : q_hubCoord (q_hubRank w₁) - q_hubCoord (q_hubRank w₂) < (q₂ - q₁) * L ^ 4 := by
      have q_hslt : s₂ < s₁ := by omega
      have q_hstep := slotDiff_lt q_h2_I.1 q_h2_I.2 q_h1_I.1 q_h1_I.2 q_hslt (by omega : 0 < 8 * L)
      have q_hshift := slotShift_bound q_hL4_gt16L (by omega : 0 < q₂ - q₁)
      have q_hidx : s₁ - s₂ + 1 = (q₂ - q₁) + 1 := by omega
      rw [q_hidx] at q_hstep
      exact lt_trans q_hstep q_hshift
    have q_hrk_diff : (q₂ - q₁) * L ^ 4 < inkCol w₂ - inkCol w₁ := by
      have q_hst1 := q_hpref_step (q_hubRank w₁).val (q_hubRank w₁).isLt
      have q_hd_eq : d ⟨(q_hubRank w₁).val, (q_hubRank w₁).isLt⟩ = d (q_hubRank w₁) := rfl
      rw [q_hd_eq] at q_hst1
      have q_hgap := q_hpref_gap ((q_hubRank w₁).val + 1)
        ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) (by omega)
      have q_heq_r2 : (q_hubRank w₁).val + 1 + ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) =
          (q_hubRank w₂).val := by omega
      rw [q_heq_r2] at q_hgap
      have q_hmul_ge : (q₂ - q₁) * L ^ 4 ≤
          ((q_hubRank w₂).val - ((q_hubRank w₁).val + 1)) * L ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
      have q_ha1 : (slotRank w₁).val < d (q_hubRank w₁) := (slotRank w₁).isLt
      have q_hrk_le : (leafRank w₁).val ≤ (leafRank w₂).val := by
        rw [q_hrank_val w₁, q_hrank_val w₂]; omega
      have q_hcol_ge := embGap_lower q_hC_rem_card (leafRank w₁) (leafRank w₂) q_hrk_le
      change (leafRank w₂).val - (leafRank w₁).val ≤ inkCol w₂ - inkCol w₁ at q_hcol_ge
      rw [q_hrank_val w₁, q_hrank_val w₂] at q_hcol_ge
      omega
    dsimp only [placeCoord]
    rw [if_neg (fun q_h => q_ho1 q_h.2), if_neg (fun q_h => q_ho2 q_h.2)]
    omega
  have q_hL4ge1 : 1 ≤ L ^ 4 := by
    calc 1 = 1 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left (by omega : 1 ≤ L) 4
  -- Every nonempty hub fibre has a leaf with the corresponding index.
  have exists_leaf_at : ∀ (idx : Fin ell), 1 ≤ d idx →
      ∃ w : {w : Fin (n + 1) // w ∉ D.core}, q_hubRank w = idx := by
    intro idx q_hd1
    have q_hdpos : 0 < d idx := by omega
    let s : ↥(twigLeaves T (D.hubEnum idx).val) :=
      (leafEquiv idx).symm ⟨0, q_hdpos⟩
    have q_hmem : s.val ∈ twigLeaves T (D.hubEnum idx).val := s.property
    have q_hmem' := q_hmem
    simp only [twigLeaves, Finset.mem_filter, Finset.mem_univ, true_and] at q_hmem'
    have q_hnot : s.val ∉ D.core := by
      rw [D.core_compl_iff]
      exact ⟨(D.hubEnum idx).val, (D.hubEnum idx).property, q_hmem⟩
    refine ⟨⟨s.val, q_hnot⟩, ?_⟩
    apply D.hubEnum.injective
    apply Subtype.ext
    rw [q_hhubRank_val ⟨s.val, q_hnot⟩]
    obtain ⟨u, _, q_hu⟩ := degree_eq_one_iff_existsUnique_adj.mp q_hmem'.2
    exact (q_hu _ (q_hhub_adj s.val q_hnot).symm).trans (q_hu _ q_hmem'.1.symm).symm
  -- Quantified position bounds for the three leaf types.
  have q_hleaf_type1_bounds : ∀ (w : {w : Fin (n + 1) // w ∉ D.core}),
      (q_hubRank w).val < m → (q_hubRank w).val % 2 = 0 →
      scale ≤ placeCoord w ∧ placeCoord w < q_hubCoord ⟨0, by omega⟩ := by
    intro w q_hlt q_he
    have q_hp_b := q_hhubCoord_V1_in (q_hubRank w) q_hlt
    have q_hc_b := q_hink_bounds w
    have q_hc_ub := q_hcol_V1_ub w q_hlt
    have q_hlow : scale ≤ placeCoord w := by
      dsimp only [placeCoord]
      rw [if_pos ⟨q_hlt, q_he⟩]
      rcases q_hc_ub with ⟨_, q_hb⟩ | ⟨_, q_hb⟩ <;> omega
    refine ⟨q_hlow, ?_⟩
    by_cases q_hr0 : (q_hubRank w).val = 0
    · have q_hr0_eq : q_hubRank w = ⟨0, by omega⟩ := Fin.ext q_hr0
      have q_hpos_eq : q_hubCoord (q_hubRank w) = q_hubCoord ⟨0, by omega⟩ := by rw [q_hr0_eq]
      dsimp only [placeCoord]
      rw [if_pos ⟨q_hlt, q_he⟩, q_hpos_eq]
      omega
    · have q_hd0 : 1 ≤ d ⟨0, by omega⟩ := by
        have := q_hd_ge ⟨0, by omega⟩; omega
      obtain ⟨w0, q_hr_w0⟩ := exists_leaf_at ⟨0, by omega⟩ q_hd0
      have q_hlt_w0 : placeCoord w < placeCoord w0 :=
        q_htype1_lt w0 w (by rw [q_hr_w0]; exact q_hm_pos) (by rw [q_hr_w0]; simp)
          q_hlt q_he (by rw [q_hr_w0]; simpa using Nat.pos_of_ne_zero q_hr0)
      have q_hw0_lt : placeCoord w0 ≤ q_hubCoord ⟨0, by omega⟩ := by
        have q_hpos_eq : q_hubCoord (q_hubRank w0) = q_hubCoord ⟨0, by omega⟩ := by rw [q_hr_w0]
        have q_hc0 : 1 ≤ inkCol w0 := by have := (q_hink_bounds w0).1; omega
        dsimp only [placeCoord]
        rw [if_pos ⟨by rw [q_hr_w0]; exact q_hm_pos, by rw [q_hr_w0]; simp⟩, q_hpos_eq]
        omega
      omega
  have q_hleaf_type2_bounds : ∀ (w : {w : Fin (n + 1) // w ∉ D.core}),
      (q_hubRank w).val < m → (q_hubRank w).val % 2 ≠ 0 → ∀ (q_hm2 : 2 ≤ m),
      q_hubCoord ⟨1, by omega⟩ < placeCoord w ∧ placeCoord w < 89 * scale := by
    intro w q_hlt q_hodd q_hm2
    have q_hr0 : (q_hubRank w).val ≠ 0 := by
      intro q_h0
      apply q_hodd
      have q_hzero : (0 : ℕ) % 2 = 0 := by norm_num
      simp [q_h0]
    have q_hc_b := q_hink_bounds w
    have q_hc_ub : inkCol w ≤ 11 * scale := by
      rcases q_hcol_V1_ub w q_hlt with ⟨q_hm1, q_hb⟩ | ⟨_, q_hb⟩
      · omega
      · exact q_hb
    have q_hp_b := q_hhubCoord_V1_in (q_hubRank w) q_hlt
    have q_hcol1 : 1 ≤ inkCol w := by omega
    have q_hlow : q_hubCoord ⟨1, by omega⟩ < placeCoord w := by
      by_cases q_hr1 : (q_hubRank w).val = 1
      · have q_hr_eq : q_hubRank w = ⟨1, by omega⟩ := Fin.ext q_hr1
        have q_hpos_eq : q_hubCoord (q_hubRank w) = q_hubCoord ⟨1, by omega⟩ := by rw [q_hr_eq]
        dsimp only [placeCoord]
        rw [if_neg (fun q_h => q_hodd q_h.2), q_hpos_eq]
        omega
      · have q_hr_gt1 : 1 < (q_hubRank w).val := by omega
        have q_hd1 : 1 ≤ d ⟨1, by omega⟩ := by
          have := q_hd_ge ⟨1, by omega⟩; omega
        obtain ⟨w1, q_hr_w1⟩ := exists_leaf_at ⟨1, by omega⟩ q_hd1
        have q_hr1_lt : (q_hubRank w1).val < m := by
          rw [q_hr_w1]; exact lt_of_lt_of_le (by norm_num : 1 < 2) q_hm2
        have q_hlt_w1 : placeCoord w1 < placeCoord w :=
          q_htype2_lt w1 w q_hr1_lt (by rw [q_hr_w1]; simp) q_hlt q_hodd
            (by rw [q_hr_w1]; exact q_hr_gt1)
        have q_hw1_gt : q_hubCoord ⟨1, by omega⟩ < placeCoord w1 := by
          have q_hpos_eq : q_hubCoord (q_hubRank w1) = q_hubCoord ⟨1, by omega⟩ := by rw [q_hr_w1]
          have q_hnot_even : (q_hubRank w1).val % 2 ≠ 0 := by rw [q_hr_w1]; norm_num
          have q_hcol_w1 : 1 ≤ inkCol w1 := by have := (q_hink_bounds w1).1; omega
          dsimp only [placeCoord]
          rw [if_neg (fun q_h => q_hnot_even q_h.2), q_hpos_eq]
          omega
        omega
    refine ⟨q_hlow, ?_⟩
    dsimp only [placeCoord]
    rw [if_neg (fun q_h => q_hodd q_h.2)]
    omega
  have q_hleaf_type3_bounds : ∀ (w : {w : Fin (n + 1) // w ∉ D.core}),
      ¬ (q_hubRank w).val < m →
      103 * scale < placeCoord w ∧ placeCoord w < 2 * n := by
    intro w q_hnlt
    have q_hob := q_hink_bounds w
    have q_hpb := q_hhubCoord_V2_in (q_hubRank w) q_hnlt
    have q_hrk_ge_m : prefTotal m ≤ (leafRank w).val := by
      have q_hm_mo := q_hpref_mono (not_lt.mp q_hnlt) (le_of_lt (q_hubRank w).isLt)
      rw [q_hrank_val w]; omega
    have q_hcol_gt5 : 5 * scale < inkCol w := by
      have q_hV1gt5 : 5 * scale < ∑ v ∈ D.V1, (twigLeaves T v).card := D.V1_gt5
      rw [q_hpref_m] at q_hrk_ge_m
      omega
    have q_hcol_le_n : inkCol w ≤ n := q_hob.2.1
    dsimp only [placeCoord]
    rw [if_neg (fun q_h => q_hnlt q_h.1)]
    constructor <;> omega
  -- The type-A (V1) reference hub positions are ordered.
  have q_hpos0_pos1 : ∀ (q_hm2 : 2 ≤ m),
      q_hubCoord ⟨0, by omega⟩ ≤ q_hubCoord ⟨1, by omega⟩ := by
    intro q_hm2
    have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 77 * scale + 8 * L := by
      have q_h := (q_hhubCoord_V1 0 q_hm0).2
      have q_hz0 : foldSlot m ⟨0, q_hm0⟩ = ⟨0, q_hm0⟩ := foldSlot_zero m q_hm0
      rw [q_hz0] at q_h
      simpa using q_h
    have q_h1low : 77 * scale + (m - 1) * (8 * L) ≤ q_hubCoord ⟨1, by omega⟩ := by
      have q_h := (q_hhubCoord_V1 1 (by omega)).1
      have q_hz1 : foldSlot m ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ :=
        foldSlot_one m (by omega : 1 < m)
      rw [q_hz1] at q_h
      simpa using q_h
    have q_h1m : 1 ≤ m - 1 := by omega
    have q_hmul : 8 * L ≤ (m - 1) * (8 * L) := by
      simpa using Nat.mul_le_mul_right (8 * L) q_h1m
    omega
  -- Every type-A core vertex is a hub, so its position is a hub position.
  have q_hcore_V1_idx : ∀ x : ↥D.core, x.val ∈ D.V1 →
      ∃ idx : Fin ell, idx.val < m ∧ (D.pos x).val = q_hubCoord idx := by
    intro x q_hx
    have q_hxhub : x.val ∈ D.hubs := D.hV1Sub q_hx
    let s : ↥D.hubs := ⟨x.val, q_hxhub⟩
    let idxD : Fin D.hubs.card := D.hubEnum.symm s
    have q_hidx_eq : (D.hubEnum idxD).val = x.val := by
      have q_h := D.hubEnum.apply_symm_apply s
      exact congrArg Subtype.val q_h
    have q_hidx_mem : (D.hubEnum idxD).val ∈ D.V1 := by rw [q_hidx_eq]; exact q_hx
    have q_hidx_ltD : idxD.val < D.V1.card := (D.V1_iff idxD).mpr q_hidx_mem
    let idx : Fin ell := ⟨idxD.val, by rw [q_hell_def]; exact idxD.isLt⟩
    have q_hval_fin : idx.val = idxD.val := rfl
    have q_hidx_eq' : (D.hubEnum idx).val = x.val := by
      have q_hidx_fin : idx = idxD := Fin.ext q_hval_fin
      rw [q_hidx_fin]; exact q_hidx_eq
    refine ⟨idx, ?_, ?_⟩
    · rw [q_hm_def, q_hval_fin]; exact q_hidx_ltD
    · have q_hsub : (⟨(D.hubEnum idx).val, D.hHubsSub (D.hubEnum idx).2⟩ : ↥D.core) = x :=
        Subtype.ext q_hidx_eq'
      have q_hpe := D.hubPos_eq idx
      rw [q_hsub] at q_hpe
      have q_hval := congrArg Fin.val q_hpe
      simpa [q_hubCoord] using q_hval.symm
  -- Position bounds for type-A core vertices: between the two outer reference
  -- slots, and lying in the `[77q, 78q)` window.
  have q_hcore_V1_bounds : ∀ x : ↥D.core, x.val ∈ D.V1 →
      q_hubCoord ⟨0, by omega⟩ ≤ (D.pos x).val ∧
      (D.pos x).val < 78 * scale ∧
      (m = 1 → (D.pos x).val = q_hubCoord ⟨0, by omega⟩) ∧
      (∀ (q_hm2 : 2 ≤ m), (D.pos x).val ≤ q_hubCoord ⟨1, by omega⟩) := by
    intro x q_hx
    obtain ⟨idx, q_hidx_lt, q_hpidx⟩ := q_hcore_V1_idx x q_hx
    have q_hpi_b := q_hhubCoord_V1_in idx q_hidx_lt
    have q_hlow : q_hubCoord ⟨0, by omega⟩ ≤ (D.pos x).val := by
      rw [q_hpidx]
      by_cases q_hz : idx.val = 0
      · have q_hidx_eq : idx = ⟨0, by omega⟩ := Fin.ext q_hz
        rw [q_hidx_eq]
      · have q_hzpos : 0 < (foldSlot m ⟨idx.val, q_hidx_lt⟩).val :=
          foldSlot_ne_zero_pos q_hz
        have q_hslot := (q_hhubCoord_V1 idx.val q_hidx_lt).1
        have q_hi : (⟨idx.val, by omega⟩ : Fin ell) = idx := Fin.ext rfl
        rw [q_hi] at q_hslot
        have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 77 * scale + 8 * L := by
          have q_h := (q_hhubCoord_V1 0 q_hm0).2
          have q_hz0 : foldSlot m ⟨0, q_hm0⟩ = ⟨0, q_hm0⟩ := foldSlot_zero m q_hm0
          rw [q_hz0] at q_h
          simpa using q_h
        have q_h8 : 8 * L ≤ (foldSlot m ⟨idx.val, q_hidx_lt⟩).val * (8 * L) :=
          Nat.le_mul_of_pos_left (8 * L) q_hzpos
        omega
    have q_hup : (D.pos x).val < 78 * scale := by rw [q_hpidx]; exact q_hpi_b.2
    refine ⟨q_hlow, q_hup, ?_, ?_⟩
    · intro q_hm1
      have q_hidx_val0 : idx.val = 0 := by omega
      have q_hidx_eq : idx = ⟨0, by omega⟩ := Fin.ext q_hidx_val0
      rw [q_hpidx, q_hidx_eq]
    · intro q_hm2
      rw [q_hpidx]
      have q_hpos1_low : 77 * scale + (m - 1) * (8 * L) ≤ q_hubCoord ⟨1, by omega⟩ := by
        have q_h := (q_hhubCoord_V1 1 (by omega)).1
        have q_hz1 : foldSlot m ⟨1, by omega⟩ = ⟨m - 1, by omega⟩ :=
          foldSlot_one m (by omega : 1 < m)
        rw [q_hz1] at q_h
        simpa using q_h
      by_cases q_hi1 : idx.val = 1
      · have q_hidx_eq : idx = ⟨1, by omega⟩ := Fin.ext q_hi1
        rw [q_hidx_eq]
      · have q_hzig_ne : (foldSlot m ⟨idx.val, q_hidx_lt⟩).val ≠ m - 1 := by
          intro q_h_eq
          have q_hzig_eq : foldSlot m ⟨idx.val, q_hidx_lt⟩ = (⟨m - 1, by omega⟩ : Fin m) :=
            Fin.ext q_h_eq
          have q_hz1 : foldSlot m ⟨1, by omega⟩ = (⟨m - 1, by omega⟩ : Fin m) :=
            foldSlot_one m (by omega : 1 < m)
          rw [← q_hz1] at q_hzig_eq
          have q_hinj := foldSlot_injective m q_hzig_eq
          have q_hval_eq : idx.val = 1 := congrArg Fin.val q_hinj
          exact q_hi1 q_hval_eq
        have q_hzig_le : (foldSlot m ⟨idx.val, q_hidx_lt⟩).val ≤ m - 2 := by omega
        have q_hslot := (q_hhubCoord_V1 idx.val q_hidx_lt).2
        have q_hi : (⟨idx.val, by omega⟩ : Fin ell) = idx := Fin.ext rfl
        rw [q_hi] at q_hslot
        have q_hbound : 77 * scale + (foldSlot m ⟨idx.val, q_hidx_lt⟩).val * (8 * L) + 8 * L ≤
            77 * scale + (m - 1) * (8 * L) := by
          have q_hmul : ((foldSlot m ⟨idx.val, q_hidx_lt⟩).val + 1) * (8 * L) ≤
              (m - 1) * (8 * L) := Nat.mul_le_mul_right (8 * L) (by omega)
          calc 77 * scale + (foldSlot m ⟨idx.val, q_hidx_lt⟩).val * (8 * L) + 8 * L
              = 77 * scale + ((foldSlot m ⟨idx.val, q_hidx_lt⟩).val + 1) * (8 * L) := by ring
            _ ≤ 77 * scale + (m - 1) * (8 * L) := Nat.add_le_add_left q_hmul _
        omega
  -- Type-B hub positions are strictly increasing in the hub index.
  have q_hPos_V2_lt : ∀ (idx₁ idx₂ : Fin ell),
      ¬ idx₁.val < m → ¬ idx₂.val < m → idx₁.val < idx₂.val → q_hubCoord idx₁ < q_hubCoord idx₂ := by
    intro i j q_hi q_hj q_hij
    have q_hbi := q_hhubCoord_V2 i q_hi
    have q_hbj := q_hhubCoord_V2 j q_hj
    have q_hmul : (i.val - m) * (8 * L) + 8 * L ≤ (j.val - m) * (8 * L) := by
      have q_hle : i.val - m + 1 ≤ j.val - m := by omega
      calc (i.val - m) * (8 * L) + 8 * L = (i.val - m + 1) * (8 * L) :=
            (Nat.succ_mul _ _).symm
        _ ≤ (j.val - m) * (8 * L) := Nat.mul_le_mul_right _ q_hle
    omega
  -- Leaf colours increase with the hub index.
  have q_hink_lt_of_rank_lt : ∀ w₁ w₂ : {w : Fin (n + 1) // w ∉ D.core},
      (q_hubRank w₁).val < (q_hubRank w₂).val → inkCol w₁ < inkCol w₂ := by
    intro w1 w2 q_hlt
    have q_hrk_lt_val : (leafRank w1).val < (leafRank w2).val := by
      have q_hstep := q_hpref_step (q_hubRank w1).val (q_hubRank w1).isLt
      have q_hd_eq : d ⟨(q_hubRank w1).val, (q_hubRank w1).isLt⟩ = d (q_hubRank w1) := rfl
      rw [q_hd_eq] at q_hstep
      have q_hdpos : 0 < d (q_hubRank w1) := by
        have := q_hd_ge (q_hubRank w1); omega
      have q_ha_lt : (slotRank w1).val < d (q_hubRank w1) := (slotRank w1).isLt
      have q_hrk1_lt : (leafRank w1).val < prefTotal ((q_hubRank w1).val + 1) := by
        rw [q_hrank_val w1]; omega
      have q_hmono : prefTotal ((q_hubRank w1).val + 1) ≤ prefTotal (q_hubRank w2).val :=
        q_hpref_mono (by omega) (by have := (q_hubRank w2).isLt; omega)
      have q_hle2 : prefTotal (q_hubRank w2).val ≤ (leafRank w2).val := by
        rw [q_hrank_val w2]; omega
      omega
    exact colourOrder.strictMono (Fin.lt_def.mpr q_hrk_lt_val)
  -- Colours of type-A leaves do not exceed their hub position.
  have q_hink_le_hubCoord_of_V1 : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      (q_hubRank w).val < m → inkCol w ≤ q_hubCoord (q_hubRank w) := by
    intro w q_hlt
    have q_hpb := q_hhubCoord_V1_in (q_hubRank w) q_hlt
    rcases q_hcol_V1_ub w q_hlt with ⟨_, q_hb⟩ | ⟨_, q_hb⟩ <;> omega
  -- Injectivity of the leaf position map.
  have q_hplace_inj : Function.Injective placeCoord := by
    intro w1 w2 q_hEq
    by_cases q_hT1w1 : (q_hubRank w1).val < m ∧ (q_hubRank w1).val % 2 = 0
    · by_cases q_hT1w2 : (q_hubRank w2).val < m ∧ (q_hubRank w2).val % 2 = 0
      · have q_hb1 := q_hleaf_type1_bounds w1 q_hT1w1.1 q_hT1w1.2
        by_cases q_hrlt : (q_hubRank w1).val < (q_hubRank w2).val
        · have q_hlt := q_htype1_lt w1 w2 q_hT1w1.1 q_hT1w1.2 q_hT1w2.1 q_hT1w2.2 q_hrlt
          omega
        · by_cases q_hgt : (q_hubRank w2).val < (q_hubRank w1).val
          · have q_hlt := q_htype1_lt w2 w1 q_hT1w2.1 q_hT1w2.2 q_hT1w1.1 q_hT1w1.2 q_hgt
            omega
          · have q_hr : q_hubRank w1 = q_hubRank w2 := Fin.ext (by omega)
            have q_hcol_eq : inkCol w1 = inkCol w2 := by
              dsimp only [placeCoord] at q_hEq
              rw [if_pos q_hT1w1, if_pos q_hT1w2] at q_hEq
              have q_hhpos : q_hubCoord (q_hubRank w1) = q_hubCoord (q_hubRank w2) := by rw [q_hr]
              rw [q_hhpos] at q_hEq
              have q_hc1 := q_hink_le_hubCoord_of_V1 w1 q_hT1w1.1
              have q_hc2 := q_hink_le_hubCoord_of_V1 w2 q_hT1w2.1
              rw [q_hhpos] at q_hc1
              omega
            exact q_hink_inj q_hcol_eq
      · by_cases q_hlt2 : (q_hubRank w2).val < m
        · have q_he2 : (q_hubRank w2).val % 2 ≠ 0 := by
            intro q_he; exact q_hT1w2 ⟨q_hlt2, q_he⟩
          have q_hr2_pos : 0 < (q_hubRank w2).val := by
            by_contra q_h0
            have q_hz : (q_hubRank w2).val = 0 := by omega
            apply q_he2
            have q_hzero : (0 : ℕ) % 2 = 0 := by norm_num
            simpa [q_hz] using q_hzero
          have q_hm2 : 2 ≤ m := by omega
          have q_hb1 := q_hleaf_type1_bounds w1 q_hT1w1.1 q_hT1w1.2
          have q_hb2 := q_hleaf_type2_bounds w2 q_hlt2 q_he2 q_hm2
          have q_hp01 := q_hpos0_pos1 q_hm2
          omega
        · have q_hb1 := q_hleaf_type1_bounds w1 q_hT1w1.1 q_hT1w1.2
          have q_hb2 := q_hleaf_type3_bounds w2 q_hlt2
          have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 78 * scale :=
            (q_hhubCoord_V1_in ⟨0, by omega⟩ q_hm0).2
          omega
    · by_cases q_hlt1 : (q_hubRank w1).val < m
      · have q_he1 : (q_hubRank w1).val % 2 ≠ 0 := by
          intro q_he; exact q_hT1w1 ⟨q_hlt1, q_he⟩
        have q_hr1_pos : 0 < (q_hubRank w1).val := by
          by_contra q_h0
          have q_hz : (q_hubRank w1).val = 0 := by omega
          apply q_he1
          have q_hzero : (0 : ℕ) % 2 = 0 := by norm_num
          simpa [q_hz] using q_hzero
        have q_hm2 : 2 ≤ m := by omega
        by_cases q_hT1w2 : (q_hubRank w2).val < m ∧ (q_hubRank w2).val % 2 = 0
        · have q_hb1 := q_hleaf_type2_bounds w1 q_hlt1 q_he1 q_hm2
          have q_hb2 := q_hleaf_type1_bounds w2 q_hT1w2.1 q_hT1w2.2
          have q_hp01 := q_hpos0_pos1 q_hm2
          omega
        · by_cases q_hlt2 : (q_hubRank w2).val < m
          · have q_he2 : (q_hubRank w2).val % 2 ≠ 0 := by
              intro q_he; exact q_hT1w2 ⟨q_hlt2, q_he⟩
            by_cases q_hrlt : (q_hubRank w1).val < (q_hubRank w2).val
            · have q_h := q_htype2_lt w1 w2 q_hlt1 q_he1 q_hlt2 q_he2 q_hrlt
              omega
            · by_cases q_hgt : (q_hubRank w2).val < (q_hubRank w1).val
              · have q_h := q_htype2_lt w2 w1 q_hlt2 q_he2 q_hlt1 q_he1 q_hgt
                omega
              · have q_hr : q_hubRank w1 = q_hubRank w2 := Fin.ext (by omega)
                have q_hcol_eq : inkCol w1 = inkCol w2 := by
                  dsimp only [placeCoord] at q_hEq
                  rw [if_neg (fun q_h => q_he1 q_h.2), if_neg (fun q_h => q_he2 q_h.2)] at q_hEq
                  have q_hhpos : q_hubCoord (q_hubRank w1) = q_hubCoord (q_hubRank w2) := by rw [q_hr]
                  rw [q_hhpos] at q_hEq
                  omega
                exact q_hink_inj q_hcol_eq
          · have q_hb1 := q_hleaf_type2_bounds w1 q_hlt1 q_he1 q_hm2
            have q_hb2 := q_hleaf_type3_bounds w2 q_hlt2
            omega
      · by_cases q_hT1w2 : (q_hubRank w2).val < m ∧ (q_hubRank w2).val % 2 = 0
        · have q_hb1 := q_hleaf_type3_bounds w1 q_hlt1
          have q_hb2 := q_hleaf_type1_bounds w2 q_hT1w2.1 q_hT1w2.2
          have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 78 * scale :=
            (q_hhubCoord_V1_in ⟨0, by omega⟩ q_hm0).2
          omega
        · by_cases q_hlt2 : (q_hubRank w2).val < m
          · have q_he2 : (q_hubRank w2).val % 2 ≠ 0 := by
              intro q_he; exact q_hT1w2 ⟨q_hlt2, q_he⟩
            have q_hr2_pos : 0 < (q_hubRank w2).val := by
              by_contra q_h0
              have q_hz : (q_hubRank w2).val = 0 := by omega
              apply q_he2
              have q_hzero : (0 : ℕ) % 2 = 0 := by norm_num
              simpa [q_hz] using q_hzero
            have q_hm2 : 2 ≤ m := by omega
            have q_hb1 := q_hleaf_type3_bounds w1 q_hlt1
            have q_hb2 := q_hleaf_type2_bounds w2 q_hlt2 q_he2 q_hm2
            omega
          · by_cases q_hrlt : (q_hubRank w1).val < (q_hubRank w2).val
            · have q_hp := q_hPos_V2_lt (q_hubRank w1) (q_hubRank w2) q_hlt1 q_hlt2 q_hrlt
              have q_hc := q_hink_lt_of_rank_lt w1 w2 q_hrlt
              dsimp only [placeCoord] at q_hEq
              rw [if_neg (fun q_h => q_hlt1 q_h.1), if_neg (fun q_h => q_hlt2 q_h.1)] at q_hEq
              omega
            · by_cases q_hgt : (q_hubRank w2).val < (q_hubRank w1).val
              · have q_hp := q_hPos_V2_lt (q_hubRank w2) (q_hubRank w1) q_hlt2 q_hlt1 q_hgt
                have q_hc := q_hink_lt_of_rank_lt w2 w1 q_hgt
                dsimp only [placeCoord] at q_hEq
                rw [if_neg (fun q_h => q_hlt1 q_h.1), if_neg (fun q_h => q_hlt2 q_h.1)] at q_hEq
                omega
              · have q_hr : q_hubRank w1 = q_hubRank w2 := Fin.ext (by omega)
                have q_hcol_eq : inkCol w1 = inkCol w2 := by
                  dsimp only [placeCoord] at q_hEq
                  rw [if_neg (fun q_h => q_hlt1 q_h.1), if_neg (fun q_h => q_hlt2 q_h.1)] at q_hEq
                  have q_hhpos : q_hubCoord (q_hubRank w1) = q_hubCoord (q_hubRank w2) := by rw [q_hr]
                  rw [q_hhpos] at q_hEq
                  omega
                exact q_hink_inj q_hcol_eq
  -- Every odd type-A leaf forces at least two type-A hubs.
  have q_htype2_hm2 : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      (q_hubRank w).val < m → (q_hubRank w).val % 2 ≠ 0 → 2 ≤ m := by
    intro w q_hlt q_hodd
    have q_hposval : 0 < (q_hubRank w).val := by
      by_contra q_h0
      have q_hz : (q_hubRank w).val = 0 := by omega
      apply q_hodd
      have q_hzero : (0 : ℕ) % 2 = 0 := by norm_num
      simpa [q_hz] using q_hzero
    omega
  -- Core positions never coincide with leaf positions.
  have q_hcore_not_leaf : ∀ (x : ↥D.core) (w : {w : Fin (n + 1) // w ∉ D.core}),
      (D.pos x).val ≠ placeCoord w := by
    intro x w
    by_cases q_hxV1 : x.val ∈ D.V1
    · have q_hcb := q_hcore_V1_bounds x q_hxV1
      by_cases q_hT1 : (q_hubRank w).val < m ∧ (q_hubRank w).val % 2 = 0
      · have q_hb := q_hleaf_type1_bounds w q_hT1.1 q_hT1.2
        intro q_hEq; omega
      · by_cases q_hlt : (q_hubRank w).val < m
        · have q_hodd : (q_hubRank w).val % 2 ≠ 0 := by
            intro q_he; exact q_hT1 ⟨q_hlt, q_he⟩
          have q_hm2 := q_htype2_hm2 w q_hlt q_hodd
          have q_hb := q_hleaf_type2_bounds w q_hlt q_hodd q_hm2
          have q_hle := q_hcb.2.2.2 q_hm2
          intro q_hEq; omega
        · have q_hb := q_hleaf_type3_bounds w q_hlt
          intro q_hEq; omega
    · have q_hnp := D.nonV1_core_pos x q_hxV1
      by_cases q_hT1 : (q_hubRank w).val < m ∧ (q_hubRank w).val % 2 = 0
      · have q_hb := q_hleaf_type1_bounds w q_hT1.1 q_hT1.2
        have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 78 * scale :=
          (q_hhubCoord_V1_in ⟨0, by omega⟩ q_hm0).2
        intro q_hEq; omega
      · by_cases q_hlt : (q_hubRank w).val < m
        · have q_hodd : (q_hubRank w).val % 2 ≠ 0 := by
            intro q_he; exact q_hT1 ⟨q_hlt, q_he⟩
          have q_hm2 := q_htype2_hm2 w q_hlt q_hodd
          have q_hb := q_hleaf_type2_bounds w q_hlt q_hodd q_hm2
          intro q_hEq; omega
        · have q_hb := q_hleaf_type3_bounds w q_hlt
          intro q_hEq; omega
  -- Leaf positions fit into `Fin (2n+1)`.
  have q_hleaf_lt_twoN : ∀ w : {w : Fin (n + 1) // w ∉ D.core},
      placeCoord w < 2 * n + 1 := by
    intro w
    by_cases q_hT1 : (q_hubRank w).val < m ∧ (q_hubRank w).val % 2 = 0
    · have q_hb := q_hleaf_type1_bounds w q_hT1.1 q_hT1.2
      have q_h0ub : q_hubCoord ⟨0, by omega⟩ < 78 * scale :=
        (q_hhubCoord_V1_in ⟨0, by omega⟩ q_hm0).2
      omega
    · by_cases q_hlt : (q_hubRank w).val < m
      · have q_hodd : (q_hubRank w).val % 2 ≠ 0 := by
          intro q_he; exact q_hT1 ⟨q_hlt, q_he⟩
        have q_hm2 := q_htype2_hm2 w q_hlt q_hodd
        have q_hb := q_hleaf_type2_bounds w q_hlt q_hodd q_hm2
        omega
      · have q_hb := q_hleaf_type3_bounds w q_hlt
        omega
  -- Extend the core embedding to all vertices.
  let gNat : Fin (n + 1) → Fin (2 * n + 1) := fun w =>
    if q_hw : w ∈ D.core then
      D.pos ⟨w, q_hw⟩
    else
      ⟨placeCoord ⟨w, q_hw⟩, by have := q_hleaf_lt_twoN ⟨w, q_hw⟩; omega⟩
  have q_hgNat_core : ∀ w (q_hw : w ∈ D.core), gNat w = D.pos ⟨w, q_hw⟩ := by
    intro w q_hw
    simp [gNat, dif_pos q_hw]
  have q_hgNat_leaf : ∀ w (q_hw : w ∉ D.core),
      (gNat w).val = placeCoord ⟨w, q_hw⟩ := by
    intro w q_hw
    simp [gNat, dif_neg q_hw]
  have q_hgNat_inj : Function.Injective gNat := by
    intro u v q_huv
    by_cases q_hu : u ∈ D.core <;> by_cases q_hv : v ∈ D.core
    · have q_hpu : gNat u = D.pos ⟨u, q_hu⟩ := q_hgNat_core u q_hu
      have q_hpv : gNat v = D.pos ⟨v, q_hv⟩ := q_hgNat_core v q_hv
      have q_hpos : D.pos ⟨u, q_hu⟩ = D.pos ⟨v, q_hv⟩ := by rw [← q_hpu, ← q_hpv]; exact q_huv
      exact congrArg Subtype.val (D.pos_inj q_hpos)
    · have q_h1 : (gNat u).val = (D.pos ⟨u, q_hu⟩).val := by
        rw [q_hgNat_core u q_hu]
      have q_h2 : (gNat v).val = placeCoord ⟨v, q_hv⟩ := q_hgNat_leaf v q_hv
      have q_hEq : (D.pos ⟨u, q_hu⟩).val = placeCoord ⟨v, q_hv⟩ := by
        rw [← q_h1, ← q_h2]; exact congrArg Fin.val q_huv
      exact absurd q_hEq (q_hcore_not_leaf ⟨u, q_hu⟩ ⟨v, q_hv⟩)
    · have q_h1 : (gNat u).val = placeCoord ⟨u, q_hu⟩ := q_hgNat_leaf u q_hu
      have q_h2 : (gNat v).val = (D.pos ⟨v, q_hv⟩).val := by rw [q_hgNat_core v q_hv]
      have q_hEq : placeCoord ⟨u, q_hu⟩ = (D.pos ⟨v, q_hv⟩).val := by
        rw [← q_h1, ← q_h2]; exact congrArg Fin.val q_huv
      exact absurd q_hEq.symm (q_hcore_not_leaf ⟨v, q_hv⟩ ⟨u, q_hu⟩)
    · have q_h1 : (gNat u).val = placeCoord ⟨u, q_hu⟩ := q_hgNat_leaf u q_hu
      have q_h2 : (gNat v).val = placeCoord ⟨v, q_hv⟩ := q_hgNat_leaf v q_hv
      have q_hEq : placeCoord ⟨u, q_hu⟩ = placeCoord ⟨v, q_hv⟩ := by
        rw [← q_h1, ← q_h2]; exact congrArg Fin.val q_huv
      exact congrArg Subtype.val (q_hplace_inj q_hEq)
  let g : Fin (n + 1) ↪ Fin (2 * n + 1) := ⟨gNat, q_hgNat_inj⟩
  have q_hg_core : ∀ x : ↥D.core, g x.val = D.pos x := by
    intro x
    have q_h := q_hgNat_core x.val x.property
    have q_hx : (⟨x.val, x.property⟩ : ↥D.core) = x := Subtype.ext rfl
    rw [q_hx] at q_h
    exact q_h
  have q_hg_adj_ne : ∀ u v : Fin (n + 1), T.Adj u v → g u ≠ g v := by
    intro u v q_huv q_hEq
    have q_hne : u ≠ v := T.ne_of_adj q_huv
    exact q_hne (q_hgNat_inj q_hEq)
  -- Every edge incident to a non-core vertex has the unique hub of that leaf
  -- as its other endpoint.
  have adj_to_hub : ∀ (w : Fin (n + 1)) (q_hw : w ∉ D.core) (z : Fin (n + 1)),
      T.Adj w z → z = q_hostHub w q_hw := by
    intro w q_hw z q_hwz
    obtain ⟨u0, _, q_hu0⟩ := degree_eq_one_iff_existsUnique_adj.mp (q_hhub_deg w q_hw)
    have q_hz := q_hu0 z q_hwz
    have q_hh := q_hu0 (q_hostHub w q_hw) (q_hhub_adj w q_hw).symm
    exact q_hz.trans q_hh.symm
  -- For a hub-leaf edge, the signed position difference has colour `inkCol`.
  have q_hleaf_hub_colour : ∀ W : {w : Fin (n + 1) // w ∉ D.core},
      (g (q_hostHub W.val W.property)).val = q_hubCoord (q_hubRank W) ∧
      (g W.val).val = placeCoord W ∧
      cycGap (g (q_hostHub W.val W.property)) (g W.val) = inkCol W := by
    intro W
    have q_hghv : (g (q_hostHub W.val W.property)).val = q_hubCoord (q_hubRank W) := by
      have q_hmem : q_hostHub W.val W.property ∈ D.core :=
        D.hHubsSub (q_hhub_hubs W.val W.property)
      have q_hgc := q_hgNat_core (q_hostHub W.val W.property) q_hmem
      have q_hsub : (⟨q_hostHub W.val W.property, q_hmem⟩ : ↥D.core) =
          ⟨(D.hubEnum (q_hubRank W)).val, D.hHubsSub (D.hubEnum (q_hubRank W)).2⟩ := by
        apply Subtype.ext
        exact (q_hhubRank_val W).symm
      have q_hpe := D.hubPos_eq (q_hubRank W)
      calc (g (q_hostHub W.val W.property)).val
          = (D.pos ⟨q_hostHub W.val W.property, q_hmem⟩).val := congrArg Fin.val q_hgc
        _ = (D.pos ⟨(D.hubEnum (q_hubRank W)).val,
              D.hHubsSub (D.hubEnum (q_hubRank W)).2⟩).val := by rw [q_hsub]
        _ = (D.hubPos (q_hubRank W)).val := by rw [q_hpe]
        _ = q_hubCoord (q_hubRank W) := rfl
    have q_hgwv : (g W.val).val = placeCoord W := by
      have q_h := q_hgNat_leaf W.val W.property
      change (gNat W.val).val = placeCoord W
      exact q_h
    refine ⟨q_hghv, q_hgwv, ?_⟩
    have q_ha : q_hubCoord (q_hubRank W) < 2 * n + 1 := by
      rw [← q_hghv]; exact (g (q_hostHub W.val W.property)).isLt
    have q_hgh_fin : g (q_hostHub W.val W.property) =
        (⟨q_hubCoord (q_hubRank W), q_ha⟩ : Fin (2 * n + 1)) := Fin.ext q_hghv
    have q_hcb := q_hink_bounds W
    have q_hc_le_n : inkCol W ≤ n := q_hcb.2.1
    have q_hcpos : 0 < inkCol W := by have := q_hcb.1; omega
    by_cases q_hcond : (q_hubRank W).val < m ∧ (q_hubRank W).val % 2 = 0
    · have q_hc_le_a : inkCol W ≤ q_hubCoord (q_hubRank W) := q_hink_le_hubCoord_of_V1 W q_hcond.1
      have q_hleaf_eq : placeCoord W = q_hubCoord (q_hubRank W) - inkCol W := by
        dsimp only [placeCoord]; rw [if_pos q_hcond]
      have q_hgw_fin : g W.val =
          (⟨q_hubCoord (q_hubRank W) - inkCol W, by omega⟩ : Fin (2 * n + 1)) := by
        apply Fin.ext
        rw [q_hgwv, q_hleaf_eq]
      rw [q_hgh_fin, q_hgw_fin]
      exact cycGap_minus q_ha q_hc_le_a q_hcpos q_hc_le_n
    · have q_hleaf_eq : placeCoord W = q_hubCoord (q_hubRank W) + inkCol W := by
        dsimp only [placeCoord]; rw [if_neg q_hcond]
      have q_hsum_lt : q_hubCoord (q_hubRank W) + inkCol W < 2 * n + 1 := by
        rw [← q_hleaf_eq]; exact q_hleaf_lt_twoN W
      have q_hgw_fin : g W.val =
          (⟨q_hubCoord (q_hubRank W) + inkCol W, q_hsum_lt⟩ : Fin (2 * n + 1)) := by
        apply Fin.ext
        rw [q_hgwv, q_hleaf_eq]
      rw [q_hgh_fin, q_hgw_fin]
      exact cycGap_plus q_ha q_hsum_lt q_hcpos q_hc_le_n
  -- Classification of tree edges into core edges and hub-leaf edges.
  have q_hedge_kind : ∀ u v : Fin (n + 1), T.Adj u v →
      (u ∈ D.core ∧ v ∈ D.core) ∨
      (∃ (q_hu : u ∉ D.core), v = q_hostHub u q_hu ∧
        cycGap (g u) (g v) = inkCol ⟨u, q_hu⟩) ∨
      (∃ (q_hv : v ∉ D.core), u = q_hostHub v q_hv ∧
        cycGap (g u) (g v) = inkCol ⟨v, q_hv⟩) := by
    intro u v q_hadj
    by_cases q_hu : u ∈ D.core
    · by_cases q_hv : v ∈ D.core
      · exact Or.inl ⟨q_hu, q_hv⟩
      · right; right
        have q_hu_eq : u = q_hostHub v q_hv := adj_to_hub v q_hv u q_hadj.symm
        refine ⟨q_hv, q_hu_eq, ?_⟩
        have q_hcol := (q_hleaf_hub_colour ⟨v, q_hv⟩).2.2
        rw [q_hu_eq]
        exact q_hcol
    · right; left
      have q_hv_eq : v = q_hostHub u q_hu := adj_to_hub u q_hu v q_hadj
      refine ⟨q_hu, q_hv_eq, ?_⟩
      have q_hcol := (q_hleaf_hub_colour ⟨u, q_hu⟩).2.2
      rw [q_hv_eq, cycGap_comm]
      exact q_hcol
  have sym2_eq_of_pairs : ∀ {a b c d : Fin (n + 1)},
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) → s(a, b) = s(c, d) := by
    intro a b c d q_hp
    rcases q_hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  -- Equality of near-distance colours determines the unordered tree edge.
  have q_hedge_colour_unique :
      ∀ u v u' v' : Fin (n + 1), T.Adj u v → T.Adj u' v' →
        cycGap (g u) (g v) = cycGap (g u') (g v') → s(u, v) = s(u', v') := by
    intro u v u' v' q_hadj q_hadj' q_hcolEq
    have q_hmem_of_core : ∀ {a b : Fin (n + 1)} (q_ha : a ∈ D.core) (q_hb : b ∈ D.core),
        T.Adj a b → cycGap (g a) (g b) ∈ D.coreCols := by
      intro a b q_ha q_hb q_hab
      have q_hga : g a = D.pos ⟨a, q_ha⟩ := q_hg_core ⟨a, q_ha⟩
      have q_hgb : g b = D.pos ⟨b, q_hb⟩ := q_hg_core ⟨b, q_hb⟩
      rw [q_hga, q_hgb]
      exact D.coreCols_edges ⟨a, q_ha⟩ ⟨b, q_hb⟩ q_hab
    rcases q_hedge_kind u v q_hadj with ⟨q_hu,q_hv⟩ | ⟨q_hu, q_hv_eq, q_hcol1⟩ | ⟨q_hv, q_hu_eq, q_hcol1⟩
    · rcases q_hedge_kind u' v' q_hadj' with ⟨q_hu',q_hv'⟩ | ⟨q_hu', q_hv'_eq, q_hcol2⟩ | ⟨q_hv', q_hu'_eq, q_hcol2⟩
      · have q_hmem1 : cycGap (g u) (g v) ∈ D.coreCols :=
          q_hmem_of_core q_hu q_hv q_hadj
        have q_hpos_eq : cycGap (D.pos ⟨u,q_hu⟩) (D.pos ⟨v,q_hv⟩) =
            cycGap (D.pos ⟨u',q_hu'⟩) (D.pos ⟨v',q_hv'⟩) := by
          have q_hgu : g u = D.pos ⟨u, q_hu⟩ := q_hg_core ⟨u, q_hu⟩
          have q_hgv : g v = D.pos ⟨v, q_hv⟩ := q_hg_core ⟨v, q_hv⟩
          have q_hgu' : g u' = D.pos ⟨u', q_hu'⟩ := q_hg_core ⟨u', q_hu'⟩
          have q_hgv' : g v' = D.pos ⟨v', q_hv'⟩ := q_hg_core ⟨v', q_hv'⟩
          rw [q_hgu, q_hgv, q_hgu', q_hgv'] at q_hcolEq
          exact q_hcolEq
        have q_hs := D.coreCols_edge_unique ⟨u,q_hu⟩ ⟨v,q_hv⟩ ⟨u',q_hu'⟩ ⟨v',q_hv'⟩
          q_hadj q_hadj' q_hpos_eq
        exact q_hs
      · have q_hmem1 : cycGap (g u) (g v) ∈ D.coreCols :=
          q_hmem_of_core q_hu q_hv q_hadj
        have q_hnot2 : cycGap (g u') (g v') ∉ D.coreCols := by
          rw [q_hcol2]
          exact (q_hink_bounds ⟨u', q_hu'⟩).2.2.2
        exact absurd (q_hcolEq ▸ q_hmem1) q_hnot2
      · have q_hmem1 : cycGap (g u) (g v) ∈ D.coreCols :=
          q_hmem_of_core q_hu q_hv q_hadj
        have q_hnot2 : cycGap (g u') (g v') ∉ D.coreCols := by
          rw [q_hcol2]
          exact (q_hink_bounds ⟨v', q_hv'⟩).2.2.2
        exact absurd (q_hcolEq ▸ q_hmem1) q_hnot2
    · rcases q_hedge_kind u' v' q_hadj' with ⟨q_hu',q_hv'⟩ | ⟨q_hu', q_hv'_eq, q_hcol2⟩ | ⟨q_hv', q_hu'_eq, q_hcol2⟩
      · have q_hnot1 : cycGap (g u) (g v) ∉ D.coreCols := by
          rw [q_hcol1]
          exact (q_hink_bounds ⟨u, q_hu⟩).2.2.2
        have q_hmem2 : cycGap (g u') (g v') ∈ D.coreCols :=
          q_hmem_of_core q_hu' q_hv' q_hadj'
        exact absurd (q_hcolEq.symm ▸ q_hmem2) q_hnot1
      · -- both edges have their non-core endpoint as first endpoint
        have q_hcol_le : inkCol ⟨u, q_hu⟩ = inkCol ⟨u', q_hu'⟩ := by
          rw [← q_hcol1, q_hcolEq, q_hcol2]
        have q_hW : (⟨u, q_hu⟩ : {w : Fin (n + 1) // w ∉ D.core}) = ⟨u', q_hu'⟩ :=
          q_hink_inj q_hcol_le
        have q_huval : u = u' := congrArg Subtype.val q_hW
        have q_hhub : q_hostHub u q_hu = q_hostHub u' q_hu' := by
          cases q_huval
          rfl
        apply sym2_eq_of_pairs
        left
        exact ⟨q_huval, q_hv_eq.trans (q_hhub.trans q_hv'_eq.symm)⟩
      · -- first edge leaf-first, second edge leaf-second
        have q_hcol_le : inkCol ⟨u, q_hu⟩ = inkCol ⟨v', q_hv'⟩ := by
          rw [← q_hcol1, q_hcolEq, q_hcol2]
        have q_hW : (⟨u, q_hu⟩ : {w : Fin (n + 1) // w ∉ D.core}) = ⟨v', q_hv'⟩ :=
          q_hink_inj q_hcol_le
        have q_huval : u = v' := congrArg Subtype.val q_hW
        have q_hhub : q_hostHub u q_hu = q_hostHub v' q_hv' := by
          cases q_huval
          rfl
        apply sym2_eq_of_pairs
        right
        exact ⟨q_huval, q_hv_eq.trans (q_hhub.trans q_hu'_eq.symm)⟩
    · rcases q_hedge_kind u' v' q_hadj' with ⟨q_hu',q_hv'⟩ | ⟨q_hu', q_hv'_eq, q_hcol2⟩ | ⟨q_hv', q_hu'_eq, q_hcol2⟩
      · have q_hnot1 : cycGap (g u) (g v) ∉ D.coreCols := by
          rw [q_hcol1]
          exact (q_hink_bounds ⟨v, q_hv⟩).2.2.2
        have q_hmem2 : cycGap (g u') (g v') ∈ D.coreCols :=
          q_hmem_of_core q_hu' q_hv' q_hadj'
        exact absurd (q_hcolEq.symm ▸ q_hmem2) q_hnot1
      · -- first edge leaf-second, second edge leaf-first
        have q_hcol_le : inkCol ⟨v, q_hv⟩ = inkCol ⟨u', q_hu'⟩ := by
          rw [← q_hcol1, q_hcolEq, q_hcol2]
        have q_hW : (⟨v, q_hv⟩ : {w : Fin (n + 1) // w ∉ D.core}) = ⟨u', q_hu'⟩ :=
          q_hink_inj q_hcol_le
        have q_hvval : v = u' := congrArg Subtype.val q_hW
        have q_hhub : q_hostHub v q_hv = q_hostHub u' q_hu' := by
          cases q_hvval
          rfl
        apply sym2_eq_of_pairs
        right
        exact ⟨q_hu_eq.trans (q_hhub.trans q_hv'_eq.symm), q_hvval⟩
      · -- both edges have their non-core endpoint as second endpoint
        have q_hcol_le : inkCol ⟨v, q_hv⟩ = inkCol ⟨v', q_hv'⟩ := by
          rw [← q_hcol1, q_hcolEq, q_hcol2]
        have q_hW : (⟨v, q_hv⟩ : {w : Fin (n + 1) // w ∉ D.core}) = ⟨v', q_hv'⟩ :=
          q_hink_inj q_hcol_le
        have q_hvval : v = v' := congrArg Subtype.val q_hW
        have q_hhub : q_hostHub v q_hv = q_hostHub v' q_hv' := by
          cases q_hvval
          rfl
        apply sym2_eq_of_pairs
        left
        exact ⟨q_hu_eq.trans (q_hhub.trans q_hu'_eq.symm), q_hvval⟩
  have q_hrainbow : H3Rainbow n T g := by
    intro u₁ v₁ u₂ v₂ q_h1 q_h2 q_hsign
    exact q_hedge_colour_unique u₁ v₁ u₂ v₂ q_h1 q_h2 (cycGap_of_signed q_hsign)
  exact ⟨g, q_hg_core, q_hg_adj_ne, q_hrainbow⟩

end H3LeafAttach

-- ===== END H3_attach_leaves.lean =====


-- ===== BEGIN H3_large_hub.lean =====

/-!
 Large-hub case for Ringel R2.H3

Self-contained formalization of the large-hub subcase: a tree on `n+1`
vertices with a vertex having at least `75 * (n/100)` leaf-neighbours yields
an injective rainbow embedding into the ND-coloured `K_{2n+1}`.
-/

namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2
open SimpleGraph

private def largeHubRainbow (n : ℕ) {V : Type} (T : SimpleGraph V) (g : V → Fin (2 * n + 1)) : Prop :=
  ∀ p q r s, T.Adj p q → T.Adj r s →
    (g p - g q = g r - g s ∨ g p - g q = g s - g r) → s(p, q) = s(r, s)
noncomputable def hubLeafSet {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun u => T.Adj v u ∧ T.degree u = 1)

private def sepDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private def cycDist {n : ℕ} (p q : Fin (2 * n + 1)) : ℕ :=
  min (p - q).val (q - p).val

private lemma sepDist_comm (a b : ℕ) : sepDist a b = sepDist b a := by
  unfold sepDist
  exact Nat.add_comm (a - b) (b - a)

private lemma sepDist_pos {a b : ℕ} (h : a ≠ b) : 1 ≤ sepDist a b := by
  unfold sepDist
  have : a < b ∨ b < a := lt_or_gt_of_ne h
  rcases this with hab | hba <;> omega

private lemma sepDist_alt {x y c : ℕ} (h : sepDist x y = c) :
    y = x + c ∨ y = x - c := by
  unfold sepDist at h
  omega

private lemma cycDist_of_signedDiff {n : ℕ} {p q r s : Fin (2 * n + 1)}
    (h : p - q = r - s ∨ p - q = s - r) :
    cycDist p q = cycDist r s := by
  unfold cycDist
  rcases h with hpq | hpq
  · have hqp : q - p = s - r := by
      rw [show q - p = -(p - q) by abel,
          show s - r = -(r - s) by abel, hpq]
    rw [hpq, hqp]
  · have hqp : q - p = r - s := by
      rw [show q - p = -(p - q) by abel, hpq]
      abel
    rw [hpq, hqp]
    exact Nat.min_comm _ _

private lemma mod_double {N x : ℕ} (_hN : 0 < N) (hx : x < 2 * N) :
    x % N = if x < N then x else x - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cycDist_of_nat {N i j : ℕ} (hi : i < 2 * N + 1) (hj : j < 2 * N + 1)
    (hs : sepDist i j ≤ N) :
    cycDist (n := N) ⟨i, hi⟩ ⟨j, hj⟩ = sepDist i j := by
  unfold cycDist
  simp only [Fin.val_sub]
  have hs' : (i - j) + (j - i) ≤ N := hs
  have h1 : 2 * N + 1 - j + i < 2 * (2 * N + 1) := by omega
  have h2 : 2 * N + 1 - i + j < 2 * (2 * N + 1) := by omega
  rw [mod_double (by omega) h1, mod_double (by omega) h2]
  unfold sepDist
  split_ifs <;> omega

private lemma cycDist_zero_far {n c : ℕ} (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    cycDist (n := n) ⟨0, by omega⟩ ⟨2 * n + 1 - c, by omega⟩ = c := by
  unfold cycDist
  simp only [Fin.val_sub]
  have h1 : 2 * n + 1 - (2 * n + 1 - c) + 0 = c := by omega
  have h2 : 2 * n + 1 - 0 + (2 * n + 1 - c) < 2 * (2 * n + 1) := by omega
  rw [h1]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [mod_double (by omega) h2]
  split_ifs <;> omega

private lemma cycDist_comm {n : ℕ} (x y : Fin (2 * n + 1)) :
    cycDist x y = cycDist y x := by
  unfold cycDist
  exact Nat.min_comm _ _

private lemma cycDist_eq_of_val {n : ℕ} {x y : Fin (2 * n + 1)} {a b : ℕ}
    (hx : x.val = a) (hy : y.val = b) (hd : sepDist a b ≤ n) :
    cycDist x y = sepDist a b := by
  have ha : a < 2 * n + 1 := by rw [← hx]; exact x.isLt
  have hb : b < 2 * n + 1 := by rw [← hy]; exact y.isLt
  have hxeq : x = ⟨a, ha⟩ := Fin.ext hx
  have hyeq : y = ⟨b, hb⟩ := Fin.ext hy
  rw [hxeq, hyeq]
  exact cycDist_of_nat ha hb hd

private lemma leaf_adj_unique {V : Type*} {G : SimpleGraph V} {w x y : V}
    [Fintype (G.neighborSet w)] (hw : G.degree w = 1) (hx : G.Adj w x) (hy : G.Adj w y) :
    x = y := by
  obtain ⟨u, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
  rw [huniq x hx, huniq y hy]

private lemma walk_meets_set {U : Type*} {G : SimpleGraph U} {S : Finset U}
    {x y : U} (p : G.Walk x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ a b : U, G.Adj a b ∧ a ∉ S ∧ b ∈ S := by
  induction p with
  | nil => exact absurd hy hx
  | @cons u v w hadj _ ih =>
      by_cases hv : v ∈ S
      · exact ⟨u, v, hadj, hx, hv⟩
      · exact ih hv hy

private def RootPrefix {W : Type*} (G : SimpleGraph W) (r : W) {k : ℕ}
    (e : Fin k → W) : Prop :=
  (∀ i : Fin k, i.val ≠ 0 → ∃ j : Fin k, j.val < i.val ∧ G.Adj (e j) (e i)) ∧
  (∀ h0 : 0 < k, e ⟨0, h0⟩ = r)

private lemma rooted_spanning_order {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.Preconnected) (r : W) :
    ∀ k, ∀ hk1 : 1 ≤ k, k ≤ Fintype.card W →
      ∃ e : Fin k ↪ W, RootPrefix G r (e : Fin k → W) := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      refine ⟨⟨fun _ => r, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
      exact ⟨fun i hi => by omega, fun _ => rfl⟩
  | succ k hk1 ih =>
      intro hk
      obtain ⟨e, hroot⟩ := ih (by omega)
      unfold RootPrefix at hroot
      obtain ⟨hpred, he0⟩ := hroot
      have him : (Finset.univ.image e).card = k := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
      have hlt : (Finset.univ.image e).card < (Finset.univ : Finset W).card := by
        rw [him, Finset.card_univ]; omega
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨q⟩ := hG z r
      obtain ⟨a, b, hab, ha_not, hb_in⟩ :=
        walk_meets_set (S := Finset.univ.image e) q hz (by
          rw [← he0 (by omega)]
          exact Finset.mem_image_of_mem e (Finset.mem_univ _))
      obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hb_in
      subst hj0
      let e' : Fin (k + 1) → W := fun i =>
        if h : i.val < k then e ⟨i.val, h⟩ else a
      have he'_inj : Function.Injective e' := by
        intro i₁ i₂ h
        dsimp only [e'] at h
        by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
        · rw [dif_pos h1, dif_pos h2] at h
          have hsub := e.injective h
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
        · rw [dif_pos h1, dif_neg h2] at h
          exact absurd (by rw [← h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · rw [dif_neg h1, dif_pos h2] at h
          exact absurd (by rw [h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · exact Fin.ext (by omega)
      have he'_zero : ∀ h0 : 0 < k + 1,
          (⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) ⟨0, h0⟩ = r := by
        intro h0
        change e' ⟨0, h0⟩ = r
        rw [show e' ⟨0, h0⟩ = e ⟨0, by omega⟩ from by
          dsimp only [e']; rw [dif_pos (by omega)]]
        exact he0 (by omega)
      have he'_pred : ∀ i : Fin (k + 1), i.val ≠ 0 →
          ∃ j : Fin (k + 1), j.val < i.val ∧
            G.Adj ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) j)
                  ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) i) := by
        intro i hi
        have hiPos : 0 < i.val := Nat.pos_of_ne_zero hi
        change ∃ j : Fin (k + 1), j.val < i.val ∧ G.Adj (e' j) (e' i)
        by_cases hik : i.val < k
        · rw [show e' i = e ⟨i.val, hik⟩ from by dsimp only [e']; rw [dif_pos hik]]
          obtain ⟨j, hjlt, hadj⟩ := hpred ⟨i.val, hik⟩ hi
          refine ⟨⟨j.val, by omega⟩, hjlt, ?_⟩
          have hjk : (⟨j.val, by omega⟩ : Fin (k + 1)).val < k := j.isLt
          rw [show e' ⟨j.val, by omega⟩ = e j from by
            dsimp only [e']; rw [dif_pos hjk]]
          exact hadj
        · have hik_eq : i.val = k := by omega
          refine ⟨⟨j0.val, by omega⟩, ?_, ?_⟩
          · rw [hik_eq]; exact j0.isLt
          · have hj0k : (⟨j0.val, by omega⟩ : Fin (k + 1)).val < k := j0.isLt
            rw [show e' i = a from by dsimp only [e']; rw [dif_neg hik]]
            rw [show e' ⟨j0.val, by omega⟩ = e j0 from by
              dsimp only [e']; rw [dif_pos hj0k]]
            exact hab.symm
      exact ⟨⟨e', he'_inj⟩, he'_pred, he'_zero⟩

private structure HubRoot {W : Type*} [Fintype W] (G : SimpleGraph W) (r : W) where
  rank : Fin (Fintype.card W) ≃ W
  rank_zero : rank ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r
  pred : (i : Fin (Fintype.card W)) → 0 < i.val → Fin (Fintype.card W)
  pred_lt : ∀ i hi, (pred i hi).val < i.val
  pred_adj : ∀ i hi, G.Adj (rank (pred i hi)) (rank i)

private noncomputable def buildHubRoot {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.Preconnected) (r : W) : HubRoot G r := by
  classical
  have hcard : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
  let hex := rooted_spanning_order hG r (Fintype.card W) hcard le_rfl
  let e : Fin (Fintype.card W) ↪ W := Classical.choose hex
  have he0 : e ⟨0, by omega⟩ = r := (Classical.choose_spec hex).2 (by omega)
  have hpred : ∀ i : Fin (Fintype.card W), i.val ≠ 0 →
      ∃ j : Fin (Fintype.card W), j.val < i.val ∧ G.Adj (e j) (e i) :=
    (Classical.choose_spec hex).1
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp⟩
  let eqv : Fin (Fintype.card W) ≃ W := Equiv.ofBijective e hbij
  have hzero : eqv ⟨0, hcard⟩ = r := by
    change e ⟨0, hcard⟩ = r
    exact he0
  let predFn : (i : Fin (Fintype.card W)) → 0 < i.val → Fin (Fintype.card W) :=
    fun i hi => Classical.choose (hpred i (Nat.ne_of_gt hi))
  have predFn_lt : ∀ i hi, (predFn i hi).val < i.val :=
    fun i hi => (Classical.choose_spec (hpred i (Nat.ne_of_gt hi))).1
  have predFn_adj : ∀ i hi, G.Adj (eqv (predFn i hi)) (eqv i) := by
    intro i hi
    have hadj := (Classical.choose_spec (hpred i (Nat.ne_of_gt hi))).2
    change G.Adj (e (predFn i hi)) (e i)
    exact hadj
  exact ⟨eqv, hzero, predFn, predFn_lt, predFn_adj⟩

private lemma parent_edge_bijection {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r : W} (O : HubRoot G r)
    {u v : W} (huv : G.Adj u v) :
    ∃ t : Fin (Fintype.card W - 1),
      s(u, v) = s(O.rank (O.pred ⟨t.val + 1, by omega⟩ (by simp)),
                  O.rank ⟨t.val + 1, by omega⟩) := by
  classical
  let edgeOf : Fin (Fintype.card W - 1) → Sym2 W := fun t =>
    s(O.rank (O.pred ⟨t.val + 1, by omega⟩ (by simp)),
      O.rank ⟨t.val + 1, by omega⟩)
  have hinj : Function.Injective edgeOf := by
    intro t₁ t₂ h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (O.rank.injective h2)
      simp at hv
      exact Fin.ext (by omega)
    · have hlt1 := O.pred_lt ⟨t₁.val + 1, by omega⟩ (by simp)
      have hlt2 := O.pred_lt ⟨t₂.val + 1, by omega⟩ (by simp)
      have e1 := congrArg Fin.val (O.rank.injective h1)
      have e2 := congrArg Fin.val (O.rank.injective h2)
      simp at hlt1 hlt2 e1 e2
      omega
  have hsub : Finset.univ.image edgeOf ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr (O.pred_adj ⟨t.val + 1, by omega⟩ (by simp))
  have hcard : (Finset.univ.image edgeOf).card = G.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hc := hG.card_edgeFinset
    omega
  have heq : Finset.univ.image edgeOf = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : s(u, v) ∈ Finset.univ.image edgeOf := by
    rw [heq]
    exact G.mem_edgeFinset.mpr huv
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
  exact ⟨t, ht.symm⟩

private lemma separated_heights {n m : ℕ} (hm : 1 ≤ m) (hbound : 3 * m + 5 ≤ n)
    (Q : (i : Fin m) → 0 < i.val → Fin m)
    (Qlt : ∀ i hi, (Q i hi).val < i.val) :
    ∃ lev : Fin m → ℕ,
      Function.Injective lev ∧
      lev ⟨0, hm⟩ = 0 ∧
      (∀ i, lev i ≤ n - 1) ∧
      Function.Injective (fun t : Fin (m - 1) =>
        sepDist (lev (Q ⟨t.val + 1, by omega⟩ (by simp)))
                (lev ⟨t.val + 1, by omega⟩)) := by
  classical
  have step : ∀ k (hk1 : 1 ≤ k) (hkm : k ≤ m),
      ∃ lev : Fin k → ℕ,
        Function.Injective lev ∧
        (∀ i, lev i ≤ n - 1) ∧
        (∀ hk0 : 0 < k, lev ⟨0, hk0⟩ = 0) ∧
        Function.Injective (fun t : Fin (k - 1) =>
          sepDist
            (lev ⟨(Q ⟨t.val + 1, by omega⟩ (by simp)).val, by
              have hq := Qlt ⟨t.val + 1, by omega⟩ (by simp)
              simp at hq; omega⟩)
            (lev ⟨t.val + 1, by have ht := t.isLt; omega⟩)) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
        intro _
        let zeroLev : Fin 1 → ℕ := fun _ => 0
        refine ⟨zeroLev, ?_, ?_, ?_, ?_⟩
        · intro a b _; exact Subsingleton.elim a b
        · intro i; dsimp [zeroLev]; omega
        · intro hk0; rfl
        · intro t; exact Fin.elim0 t
    | succ k hk1 ih =>
        intro hkm
        obtain ⟨lev, hlev_inj, hlev_le, hlev0, hlev_col⟩ := ih (by omega)
        let qTop := Q ⟨k, by omega⟩ (by simp; omega)
        have hqTop_lt : qTop.val < k := Qlt ⟨k, by omega⟩ (by simp; omega)
        let qTopIdx : Fin k := ⟨qTop.val, hqTop_lt⟩
        let anchor := lev qTopIdx
        let oldPar : Fin (k - 1) → Fin k := fun t =>
          ⟨(Q ⟨t.val + 1, by omega⟩ (by simp)).val, by
            have hq := Qlt ⟨t.val + 1, by omega⟩ (by simp)
            simp at hq; omega⟩
        let oldCol : Fin (k - 1) → ℕ := fun t =>
          sepDist (lev (oldPar t)) (lev ⟨t.val + 1, by omega⟩)
        have hold_col_inj : Function.Injective oldCol := hlev_col
        let posSet : Finset ℕ := Finset.univ.image lev
        let colSet : Finset ℕ := Finset.univ.image oldCol
        let forbidden : Finset ℕ :=
          posSet ∪ colSet.biUnion (fun c => ({anchor + c, anchor - c} : Finset ℕ))
        have hpos_card : posSet.card ≤ k := by
          have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
            (f := lev)
          simpa using hle
        have hcol_card : colSet.card ≤ k - 1 := by
          have hle := Finset.card_image_le (s := (Finset.univ : Finset (Fin (k - 1))))
            (f := oldCol)
          simpa using hle
        have hforb_cols : (colSet.biUnion (fun c => ({anchor + c, anchor - c} : Finset ℕ))).card
            ≤ 2 * (k - 1) := by
          have hle : (colSet.biUnion (fun c => ({anchor + c, anchor - c} : Finset ℕ))).card
              ≤ ∑ _c ∈ colSet, 2 := by
            refine Finset.card_biUnion_le.trans ?_
            exact Finset.sum_le_sum fun _ _ => Finset.card_le_two
          have hsum : (∑ _c ∈ colSet, 2 : ℕ) = 2 * colSet.card := by simp [Nat.mul_comm]
          omega
        have hforb_lt : forbidden.card < (Finset.Icc 1 (n - 1)).card := by
          have hu := Finset.card_union_le posSet
            (colSet.biUnion (fun c => ({anchor + c, anchor - c} : Finset ℕ)))
          have hI : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
          have h_eq : forbidden = posSet ∪
              colSet.biUnion (fun c => ({anchor + c, anchor - c} : Finset ℕ)) := rfl
          rw [h_eq, hI]
          omega
        obtain ⟨y, hyI, hyNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
        have hy_bounds : 1 ≤ y ∧ y ≤ n - 1 := Finset.mem_Icc.mp hyI
        have hy_fresh : y ∉ posSet := fun h => hyNot (Finset.mem_union_left _ h)
        have hy_diff : ∀ c ∈ colSet, sepDist anchor y ≠ c := by
          intro c hc heq
          apply hyNot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩)
          rcases sepDist_alt heq with h | h
          · simp [h]
          · simp [h]
        let ext : Fin (k + 1) → ℕ := fun i =>
          if hi : i.val < k then lev ⟨i.val, hi⟩ else y
        have hext_inj : Function.Injective ext := by
          intro a b hab
          dsimp only [ext] at hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · rw [dif_pos ha, dif_pos hb] at hab
            have hsub := hlev_inj hab
            exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
          · rw [dif_pos ha, dif_neg hb] at hab
            exact absurd (by rw [← hab]; exact Finset.mem_image_of_mem lev (Finset.mem_univ _)) hy_fresh
          · rw [dif_neg ha, dif_pos hb] at hab
            exact absurd (by rw [hab]; exact Finset.mem_image_of_mem lev (Finset.mem_univ _)) hy_fresh
          · exact Fin.ext (by omega)
        have hext_zero : ∀ hk0 : 0 < k + 1, ext ⟨0, hk0⟩ = 0 := by
          intro hk0
          rw [show ext ⟨0, hk0⟩ = lev ⟨0, by omega⟩ from by
            dsimp only [ext]; rw [dif_pos (by omega)]]
          exact hlev0 (by omega)
        have hext_le : ∀ i : Fin (k + 1), ext i ≤ n - 1 := by
          intro i
          dsimp only [ext]
          split_ifs with h
          · exact hlev_le ⟨i.val, h⟩
          · exact hy_bounds.2
        have hext_col : Function.Injective (fun t : Fin (k + 1 - 1) =>
            sepDist
              (ext ⟨(Q ⟨t.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t.val + 1, by omega⟩ (by simp)
                simp at hq; omega⟩)
              (ext ⟨t.val + 1, by omega⟩)) := by
          intro t1 t2 heq
          have ht1 : t1.val < k := by simpa using t1.isLt
          have ht2 : t2.val < k := by simpa using t2.isLt
          by_cases h1 : t1.val + 1 < k <;> by_cases h2 : t2.val + 1 < k
          · have hp1lt : (Q ⟨t1.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega
            have hp2lt : (Q ⟨t2.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega
            have he1p : ext ⟨(Q ⟨t1.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ =
              lev (oldPar ⟨t1.val, by omega⟩) := by
              dsimp only [ext]; rw [dif_pos hp1lt]
            have he1i : ext ⟨t1.val + 1, by omega⟩ = lev ⟨t1.val + 1, by omega⟩ := by
              dsimp only [ext]; rw [dif_pos (by omega)]
            have he2p : ext ⟨(Q ⟨t2.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ =
              lev (oldPar ⟨t2.val, by omega⟩) := by
              dsimp only [ext]; rw [dif_pos hp2lt]
            have he2i : ext ⟨t2.val + 1, by omega⟩ = lev ⟨t2.val + 1, by omega⟩ := by
              dsimp only [ext]; rw [dif_pos (by omega)]
            have hcol_eq : oldCol ⟨t1.val, by omega⟩ = oldCol ⟨t2.val, by omega⟩ := by
              dsimp only [oldCol]
              rw [← he1p, ← he1i, ← he2p, ← he2i]
              exact heq
            have hsub := hold_col_inj hcol_eq
            exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) hsub)
          · have hp1lt : (Q ⟨t1.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega
            have ht2eq : t2.val + 1 = k := by omega
            have hp2eq : (Q ⟨t2.val + 1, by omega⟩ (by simp)).val = qTop.val := by
              dsimp [qTop]
              congr 2
              exact Fin.ext ht2eq
            have he1p : ext ⟨(Q ⟨t1.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ =
              lev (oldPar ⟨t1.val, by omega⟩) := by
              dsimp only [ext]; rw [dif_pos hp1lt]
            have he1i : ext ⟨t1.val + 1, by omega⟩ = lev ⟨t1.val + 1, by omega⟩ := by
              dsimp only [ext]; rw [dif_pos (by omega)]
            have hp2lt : (Q ⟨t2.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega
            have he2p : ext ⟨(Q ⟨t2.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ = anchor := by
              dsimp only [ext, anchor, qTopIdx]
              rw [dif_pos hp2lt]
              congr 1
              exact Fin.ext hp2eq
            have he2i : ext ⟨t2.val + 1, by omega⟩ = y := by
              dsimp only [ext]; rw [dif_neg (by omega)]
            have hcol_eq : oldCol ⟨t1.val, by omega⟩ = sepDist anchor y := by
              dsimp only [oldCol]
              simp only [← he1p, ← he1i, ← he2p, ← he2i]
              exact heq
            have hmem : oldCol ⟨t1.val, by omega⟩ ∈ colSet :=
              Finset.mem_image_of_mem oldCol (Finset.mem_univ _)
            exact absurd hcol_eq.symm (hy_diff _ hmem)
          · have hp2lt : (Q ⟨t2.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega
            have ht1eq : t1.val + 1 = k := by omega
            have hp1eq : (Q ⟨t1.val + 1, by omega⟩ (by simp)).val = qTop.val := by
              dsimp [qTop]
              congr 2
              exact Fin.ext ht1eq
            have hp1lt : (Q ⟨t1.val + 1, by omega⟩ (by simp)).val < k := by
              have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega
            have he1p : ext ⟨(Q ⟨t1.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t1.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ = anchor := by
              dsimp only [ext, anchor, qTopIdx]
              rw [dif_pos hp1lt]
              congr 1
              exact Fin.ext hp1eq
            have he1i : ext ⟨t1.val + 1, by omega⟩ = y := by
              dsimp only [ext]; rw [dif_neg (by omega)]
            have he2p : ext ⟨(Q ⟨t2.val + 1, by omega⟩ (by simp)).val, by
                have hq := Qlt ⟨t2.val + 1, by omega⟩ (by simp); simp at hq; omega⟩ =
              lev (oldPar ⟨t2.val, by omega⟩) := by
              dsimp only [ext]; rw [dif_pos hp2lt]
            have he2i : ext ⟨t2.val + 1, by omega⟩ = lev ⟨t2.val + 1, by omega⟩ := by
              dsimp only [ext]; rw [dif_pos (by omega)]
            have hcol_eq : oldCol ⟨t2.val, by omega⟩ = sepDist anchor y := by
              dsimp only [oldCol]
              simp only [← he2p, ← he2i, ← he1p, ← he1i]
              exact heq.symm
            have hmem : oldCol ⟨t2.val, by omega⟩ ∈ colSet :=
              Finset.mem_image_of_mem oldCol (Finset.mem_univ _)
            exact absurd hcol_eq.symm (hy_diff _ hmem)
          · exact Fin.ext (by omega)
        exact ⟨ext, hext_inj, hext_le, hext_zero, hext_col⟩
  obtain ⟨lev, hinj, hle, h0, hcol⟩ := step m hm le_rfl
  exact ⟨lev, hinj, h0 hm, hle, hcol⟩

private lemma pruned_core_tree {n : ℕ}
    (core : Finset (Fin (n + 1)))
    (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (hcard : 0 < core.card)
    (hleaf : ∀ w, w ∉ core → T.degree w = 1) :
    (T.induce (↑core : Set (Fin (n + 1)))).IsTree := by
  classical
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hcard
  letI : Nonempty ↥(core : Set (Fin (n + 1))) := ⟨⟨w0, hw0⟩⟩
  refine ⟨⟨hT.connected.preconnected.induce_of_degree_eq_one ?_⟩, hT.isAcyclic.induce _⟩
  intro x hx
  intro p hp q hq
  have hxdeg : T.degree x = 1 := hleaf x (by simpa using hx)
  obtain ⟨u, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hxdeg
  exact (hu p hp).trans (hu q hq).symm

private lemma rainbow_from_core_coloring {n : ℕ}
    {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj] (hG : G.IsTree)
    (core : Finset (Fin (n + 1))) (hub : Fin (n + 1)) (hhub : hub ∈ core)
    (R : HubRoot (G.induce (core : Set (Fin (n + 1)))) ⟨hub, hhub⟩)
    (hleaf_deg : ∀ w : Fin (n + 1), w ∉ core → G.degree w = 1)
    (hleaf_adj : ∀ w : Fin (n + 1), w ∉ core → G.Adj hub w)
    (emb : Fin (n + 1) ↪ Fin (2 * n + 1))
    (coreCols : Finset ℕ)
    (hcore_mem : ∀ t : Fin (Fintype.card ↥(core : Set (Fin (n + 1))) - 1),
      cycDist (emb (R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val)
              (emb (R.rank ⟨t.val + 1, by omega⟩).val) ∈ coreCols)
    (hcore_inj : ∀ t₁ t₂ : Fin (Fintype.card ↥(core : Set (Fin (n + 1))) - 1),
      cycDist (emb (R.rank (R.pred ⟨t₁.val + 1, by omega⟩ (by simp))).val)
              (emb (R.rank ⟨t₁.val + 1, by omega⟩).val) =
      cycDist (emb (R.rank (R.pred ⟨t₂.val + 1, by omega⟩ (by simp))).val)
              (emb (R.rank ⟨t₂.val + 1, by omega⟩).val) → t₁ = t₂)
    (hleaf_notMem : ∀ w : {w : Fin (n + 1) // w ∉ core},
      cycDist (emb hub) (emb w.val) ∉ coreCols)
    (hleaf_inj : Function.Injective
      (fun w : {w : Fin (n + 1) // w ∉ core} => cycDist (emb hub) (emb w.val))) :
    largeHubRainbow n G emb := by
  classical
  let sz := Fintype.card ↥(core : Set (Fin (n + 1)))
  let flat := Fin (sz - 1) ⊕ {w : Fin (n + 1) // w ∉ core}
  let edgeOf : flat → Sym2 (Fin (n + 1)) := fun z =>
    match z with
    | Sum.inl t =>
        s((R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val,
          (R.rank ⟨t.val + 1, by omega⟩).val)
    | Sum.inr w => s(hub, w.val)
  let coreEdgeColor : Fin (sz - 1) → ℕ := fun t =>
    cycDist (emb (R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val)
            (emb (R.rank ⟨t.val + 1, by omega⟩).val)
  let leafEdgeColor : {w : Fin (n + 1) // w ∉ core} → ℕ := fun w =>
    cycDist (emb hub) (emb w.val)
  let shade : flat → ℕ := fun z =>
    match z with
    | Sum.inl t => coreEdgeColor t
    | Sum.inr w => leafEdgeColor w
  have hshade_inj : Function.Injective shade := by
    intro x y hxy
    cases x with
    | inl t1 =>
      cases y with
      | inl t2 =>
        have hc : coreEdgeColor t1 = coreEdgeColor t2 := by
          simpa [shade] using hxy
        exact congrArg Sum.inl (hcore_inj t1 t2 hc)
      | inr w =>
        have hmem : leafEdgeColor w ∈ coreCols := by
          have hc : shade (Sum.inl t1) ∈ coreCols := by
            simpa [shade] using hcore_mem t1
          rw [hxy] at hc
          simpa [shade] using hc
        exact absurd hmem (hleaf_notMem w)
    | inr w =>
      cases y with
      | inl t2 =>
        have hmem : leafEdgeColor w ∈ coreCols := by
          have hc : shade (Sum.inl t2) ∈ coreCols := by
            simpa [shade] using hcore_mem t2
          rw [← hxy] at hc
          simpa [shade] using hc
        exact absurd hmem (hleaf_notMem w)
      | inr w2 =>
        have hc : leafEdgeColor w = leafEdgeColor w2 := by
          simpa [shade] using hxy
        exact congrArg Sum.inr (hleaf_inj hc)
  have hedge_surj : ∀ a b : Fin (n + 1), G.Adj a b → ∃ z : flat, s(a, b) = edgeOf z := by
    intro a b hab
    by_cases ha : a ∈ core <;> by_cases hb : b ∈ core
    · have hCoreTree : (G.induce (core : Set (Fin (n + 1)))).IsTree :=
        pruned_core_tree core G hG (Finset.card_pos.mpr ⟨hub, hhub⟩) hleaf_deg
      have hAdjInd : (G.induce (core : Set (Fin (n + 1)))).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      obtain ⟨t, ht⟩ := parent_edge_bijection hCoreTree R hAdjInd
      refine ⟨Sum.inl t, ?_⟩
      simpa [edgeOf] using
        congrArg (fun z : Sym2 ↥(core : Finset (Fin (n + 1))) => z.map Subtype.val) ht
    · have h_a : a = hub :=
        leaf_adj_unique (hleaf_deg b hb) hab.symm (hleaf_adj b hb).symm
      refine ⟨Sum.inr ⟨b, hb⟩, ?_⟩
      dsimp [edgeOf]
      rw [h_a]
    · have h_b : b = hub :=
        leaf_adj_unique (hleaf_deg a ha) hab (hleaf_adj a ha).symm
      refine ⟨Sum.inr ⟨a, ha⟩, ?_⟩
      dsimp [edgeOf]
      rw [h_b, Sym2.eq_swap]
    · have h_b : b = hub :=
        leaf_adj_unique (hleaf_deg a ha) hab (hleaf_adj a ha).symm
      exact absurd (by rw [h_b]; exact hhub) hb
  have hedge_color : ∀ (a b : Fin (n + 1)) (z : flat),
      s(a, b) = edgeOf z → cycDist (emb a) (emb b) = shade z := by
    intro a b z h
    cases z with
    | inl t =>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [shade]; rw [h1, h2]
      · dsimp [shade]; rw [h1, h2]; exact cycDist_comm _ _
    | inr w =>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [shade]; rw [h1, h2]
      · dsimp [shade]; rw [h1, h2]; exact cycDist_comm _ _
  intro a b c d hab1 hab2 hdiff
  obtain ⟨z1, hz1⟩ := hedge_surj a b hab1
  obtain ⟨z2, hz2⟩ := hedge_surj c d hab2
  have hc1 : cycDist (emb a) (emb b) = shade z1 := hedge_color a b z1 hz1
  have hc2 : cycDist (emb c) (emb d) = shade z2 := hedge_color c d z2 hz2
  have hcc : cycDist (emb a) (emb b) = cycDist (emb c) (emb d) :=
    cycDist_of_signedDiff hdiff
  have hz : z1 = z2 := hshade_inj (by
    rw [← hc1, hcc, hc2])
  rw [hz1, hz2, hz]

theorem large_hub_embedding {n : ℕ} (hn : 10000 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (v1 : Fin (n + 1)) (hv1 : 75 * (n / 100) ≤ (hubLeafSet T v1).card) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), largeHubRainbow n T g := by
  classical
  let Lset : Finset (Fin (n + 1)) := hubLeafSet T v1
  let M : Finset (Fin (n + 1)) := Finset.univ \ Lset
  have hv1_notMem_L : v1 ∉ Lset := by
    intro h
    have h' : T.Adj v1 v1 ∧ T.degree v1 = 1 := by simpa [Lset, hubLeafSet] using h
    exact T.irrefl h'.1
  have hv1_M : v1 ∈ M :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv1_notMem_L⟩
  have hcard_sum : M.card + Lset.card = n + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Lset)
    simpa [M] using h
  have hrem_deg : ∀ w : Fin (n + 1), w ∉ M → T.degree w = 1 := fun w hw => by
    have hwL : w ∈ Lset := by
      by_contra hnot
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    have h' : T.Adj v1 w ∧ T.degree w = 1 := by simpa [Lset, hubLeafSet] using hwL
    exact h'.2
  have hrem_adj : ∀ w : Fin (n + 1), w ∉ M → T.Adj v1 w := fun w hw => by
    have hwL : w ∈ Lset := by
      by_contra hnot
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    have h' : T.Adj v1 w ∧ T.degree w = 1 := by simpa [Lset, hubLeafSet] using hwL
    exact h'.1
  have hM_bound : 3 * M.card + 5 ≤ n := by
    set q := n / 100 with hq
    have hq_le' : q * 100 ≤ n := Nat.div_mul_le_self n 100
    have hq_le : 100 * q ≤ n := by omega
    have hdivmod : 100 * q + n % 100 = n := by
      have h := Nat.div_add_mod n 100
      rw [mul_comm] at h
      omega
    have hmod : n % 100 < 100 := Nat.mod_lt n (by norm_num)
    have hq100 : 100 ≤ q := by omega
    have hv1q : 75 * q ≤ Lset.card := by simpa [Lset] using hv1
    omega
  have hMpos : 0 < M.card := Finset.card_pos.mpr ⟨v1, hv1_M⟩
  have hTM : (T.induce (M : Set (Fin (n + 1)))).IsTree :=
    pruned_core_tree M T hT hMpos hrem_deg
  let r0 : ↥(M : Set (Fin (n + 1))) := ⟨v1, hv1_M⟩
  let R : HubRoot (T.induce (M : Set (Fin (n + 1)))) r0 :=
    buildHubRoot hTM.connected.preconnected r0
  let m := Fintype.card ↥(M : Set (Fin (n + 1)))
  have hm_eq : m = M.card := by
    dsimp [m]
    exact Fintype.card_coe M
  have hm1 : 1 ≤ m := by
    rw [hm_eq]
    exact Finset.card_pos.mpr ⟨v1, hv1_M⟩
  have hbound : 3 * m + 5 ≤ n := by
    rw [hm_eq]
    exact hM_bound
  obtain ⟨f, hf_inj, hf_zero, hf_le, hf_col_inj⟩ :=
    separated_heights hm1 hbound R.pred R.pred_lt
  let ecCore : Fin (m - 1) → ℕ := fun t =>
    let vt : Fin m := ⟨t.val + 1, by omega⟩
    let par := R.pred vt (by simp [vt])
    sepDist (f par) (f vt)
  have hecCore_inj : Function.Injective ecCore := by
    simpa [ecCore] using hf_col_inj
  let Ccore : Finset ℕ := Finset.univ.image ecCore
  have hCcore_sub : Ccore ⊆ Finset.Icc 1 n := by
    intro c hc
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_Icc]
    constructor
    · have hne_idx : R.pred ⟨t.val + 1, by omega⟩ (by simp) ≠
          ⟨t.val + 1, by omega⟩ := by
        intro h
        have hval := congrArg Fin.val h
        have hlt := R.pred_lt ⟨t.val + 1, by omega⟩ (by simp)
        simp at hval hlt
        omega
      have hne_f : f (R.pred ⟨t.val + 1, by omega⟩ (by simp)) ≠
          f ⟨t.val + 1, by omega⟩ :=
        fun h => hne_idx (hf_inj h)
      exact sepDist_pos hne_f
    · have h1 := hf_le (R.pred ⟨t.val + 1, by omega⟩ (by simp))
      have h2 := hf_le ⟨t.val + 1, by omega⟩
      change sepDist (f (R.pred ⟨t.val + 1, by omega⟩ (by simp)))
          (f ⟨t.val + 1, by omega⟩) ≤ n
      unfold sepDist
      omega
  have hCcore_card : Ccore.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hecCore_inj, Finset.card_fin]
  let Crem : Finset ℕ := Finset.Icc 1 n \ Ccore
  have hCrem_card : Crem.card = Lset.card := by
    change (Finset.Icc 1 n \ Ccore).card = Lset.card
    have h1 := Finset.card_sdiff_add_card_eq_card hCcore_sub
    have h2 : (Finset.Icc 1 n).card = n := by simp
    have h3 : Ccore.card = m - 1 := hCcore_card
    have h4 : M.card + Lset.card = n + 1 := hcard_sum
    have h5 : m = M.card := hm_eq
    omega
  have hCrem_mem : ∀ c ∈ Crem, 1 ≤ c ∧ c ≤ n := by
    intro c hc
    exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc).1
  have hcard_compl : Fintype.card {w : Fin (n + 1) // w ∉ M} = Crem.card := by
    have hLcard : Fintype.card {w : Fin (n + 1) // w ∉ M} = Lset.card := by
      rw [← Fintype.card_coe Lset]
      apply Fintype.card_congr
      refine
        { toFun := fun w => ⟨w.val, ?_⟩
          invFun := fun w => ⟨w.val, ?_⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      · by_contra hnot
        exact w.property (by simp [M, hnot])
      · intro hM
        dsimp only [M] at hM
        exact (Finset.mem_sdiff.mp hM).2 w.property
    rw [hLcard, hCrem_card]
  let bijLeaf : {w : Fin (n + 1) // w ∉ M} ≃ ↥Crem :=
    Fintype.equivOfCardEq (by simpa using hcard_compl)
  let gNat : Fin (n + 1) → ℕ := fun u =>
    dite (u ∈ M) (fun hu => f (R.rank.symm ⟨u, hu⟩))
      (fun hu => 2 * n + 1 - (bijLeaf ⟨u, hu⟩).val)
  have hgNat_lt (u : Fin (n + 1)) : gNat u < 2 * n + 1 := by
    dsimp only [gNat]
    by_cases hu : u ∈ M
    · rw [dif_pos hu]
      have hle := hf_le (R.rank.symm ⟨u, hu⟩)
      omega
    · rw [dif_neg hu]
      have hc := hCrem_mem (bijLeaf ⟨u, hu⟩).val (bijLeaf ⟨u, hu⟩).property
      omega
  have hgNat_inj : Function.Injective gNat := by
    intro u w h
    by_cases hu : u ∈ M <;> by_cases hw : w ∈ M
    · dsimp only [gNat] at h
      rw [dif_pos hu, dif_pos hw] at h
      have hsymm := hf_inj h
      have hval := congrArg (fun i => (R.rank i).val) hsymm
      simpa using hval
    · dsimp only [gNat] at h
      rw [dif_pos hu, dif_neg hw] at h
      have h1 := hf_le (R.rank.symm ⟨u, hu⟩)
      have hc := hCrem_mem (bijLeaf ⟨w, hw⟩).val (bijLeaf ⟨w, hw⟩).property
      omega
    · dsimp only [gNat] at h
      rw [dif_neg hu, dif_pos hw] at h
      have h1 := hf_le (R.rank.symm ⟨w, hw⟩)
      have hc := hCrem_mem (bijLeaf ⟨u, hu⟩).val (bijLeaf ⟨u, hu⟩).property
      omega
    · dsimp only [gNat] at h
      rw [dif_neg hu, dif_neg hw] at h
      have hcu := hCrem_mem (bijLeaf ⟨u, hu⟩).val (bijLeaf ⟨u, hu⟩).property
      have hcw := hCrem_mem (bijLeaf ⟨w, hw⟩).val (bijLeaf ⟨w, hw⟩).property
      have hc_eq : (bijLeaf ⟨u, hu⟩).val = (bijLeaf ⟨w, hw⟩).val := by omega
      have heq : (bijLeaf ⟨u, hu⟩) = (bijLeaf ⟨w, hw⟩) := Subtype.ext hc_eq
      have hin := bijLeaf.injective heq
      exact congrArg Subtype.val hin
  let gFun : Fin (n + 1) → Fin (2 * n + 1) := fun u => ⟨gNat u, hgNat_lt u⟩
  have hgFun_inj : Function.Injective gFun := by
    intro u w h
    exact hgNat_inj (congrArg Fin.val h)
  let g : Fin (n + 1) ↪ Fin (2 * n + 1) := ⟨gFun, hgFun_inj⟩
  have hg_v1 : g v1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    change gNat v1 = 0
    dsimp only [gNat]
    rw [dif_pos hv1_M]
    have hsymm : R.rank.symm ⟨v1, hv1_M⟩ = ⟨0, by omega⟩ := by
      apply R.rank.injective
      rw [R.rank.apply_symm_apply]
      exact R.rank_zero.symm
    rw [hsymm]
    simpa using hf_zero
  have hcore_val : ∀ i : Fin m, (g (R.rank i).val).val = f i := by
    intro i
    change gNat (R.rank i).val = f i
    dsimp only [gNat]
    split_ifs with hu
    · have hsymm : R.rank.symm ⟨(R.rank i).val, hu⟩ = i := by
        simpa using R.rank.symm_apply_apply i
      rw [hsymm]
    · exact absurd (R.rank i).property hu
  have hcore_cyc : ∀ t : Fin (m - 1),
      cycDist (g (R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val)
              (g (R.rank ⟨t.val + 1, by omega⟩).val) = ecCore t := by
    intro t
    have hvp := hcore_val (R.pred ⟨t.val + 1, by omega⟩ (by simp))
    have hvi := hcore_val ⟨t.val + 1, by omega⟩
    have hd : sepDist (f (R.pred ⟨t.val + 1, by omega⟩ (by simp)))
        (f ⟨t.val + 1, by omega⟩) ≤ n := by
      have h1 := hf_le (R.pred ⟨t.val + 1, by omega⟩ (by simp))
      have h2 := hf_le ⟨t.val + 1, by omega⟩
      unfold sepDist
      omega
    simpa [ecCore] using cycDist_eq_of_val hvp hvi hd
  have hleaf_cyc : ∀ w : {w : Fin (n + 1) // w ∉ M},
      cycDist (g v1) (g w.val) = (bijLeaf w).val := by
    intro w
    let c := (bijLeaf w).val
    have hc := hCrem_mem c (bijLeaf w).property
    have hgw : g w.val = ⟨2 * n + 1 - c, by omega⟩ := by
      apply Fin.ext
      change gNat w.val = 2 * n + 1 - c
      dsimp only [gNat]
      rw [dif_neg w.property]
    rw [hg_v1, hgw]
    exact cycDist_zero_far hc.1 hc.2
  have hcore_mem : ∀ t : Fin (m - 1),
      cycDist (g (R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val)
              (g (R.rank ⟨t.val + 1, by omega⟩).val) ∈ Ccore := by
    intro t
    rw [hcore_cyc t]
    exact Finset.mem_image_of_mem ecCore (Finset.mem_univ t)
  have hcore_inj : Function.Injective
      (fun t : Fin (m - 1) =>
        cycDist (g (R.rank (R.pred ⟨t.val + 1, by omega⟩ (by simp))).val)
                (g (R.rank ⟨t.val + 1, by omega⟩).val)) := by
    intro t1 t2 h
    apply hecCore_inj
    have h2 : ecCore t1 = ecCore t2 := by
      rw [← hcore_cyc t1, ← hcore_cyc t2]
      exact h
    exact h2
  have hleaf_notMem : ∀ w : {w : Fin (n + 1) // w ∉ M},
      cycDist (g v1) (g w.val) ∉ Ccore := by
    intro w hmem
    rw [hleaf_cyc w] at hmem
    have hc := (Finset.mem_sdiff.mp (bijLeaf w).property).2
    exact hc hmem
  have hleaf_inj : Function.Injective
      (fun w : {w : Fin (n + 1) // w ∉ M} => cycDist (g v1) (g w.val)) := by
    intro w1 w2 h
    dsimp only at h
    rw [hleaf_cyc w1, hleaf_cyc w2] at h
    exact bijLeaf.injective (Subtype.ext h)
  exact ⟨g, rainbow_from_core_coloring hT M v1 hv1_M R hrem_deg hrem_adj g Ccore
    hcore_mem hcore_inj hleaf_notMem hleaf_inj⟩


theorem large_hub_embedding_exists {n : ℕ} (hn : 10000 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hbig : ∃ v : Fin (n + 1), 75 * (n / 100) ≤ (hubLeafSet T v).card) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), largeHubRainbow n T g := by
  obtain ⟨v, hv⟩ := hbig
  exact large_hub_embedding hn hT v hv

theorem large_hub_embedding_pow {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hbig : ∃ v : Fin (n + 1), 75 * (n / 100) ≤ (hubLeafSet T v).card) :
    ∃ g : Fin (n + 1) → Fin (2 * n + 1),
      (∀ u v, T.Adj u v → g u ≠ g v) ∧ largeHubRainbow n T g := by
  have h10000 : 10000 ≤ n := by
    have hpow : 10000 ≤ 2 ^ 196 := by norm_num
    omega
  obtain ⟨g, hg⟩ := large_hub_embedding_exists h10000 hT hbig
  exact ⟨g, fun u v huv h => huv.ne (g.injective h), hg⟩

end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

-- ===== END H3_large_hub.lean =====


-- ===== BEGIN H3_final_scaffold_assembly.lean =====

/-!
 Low-risk assembly: bridges, large-hub case, and final Filter.atTop target

Bridges between the local predicates of `H3_structure` and the definitions used by
`H3_large_hub` and `RingelHubSplit`, the pointwise large-hub case, and the final
eventual assembly reducing `H3` to the bounded-hubs eventual hypothesis.
-/

namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

open SimpleGraph Filter
open scoped BigOperators

/-  Bridges -/

lemma largeHubRainbow_iff_h3Rainbow {n : ℕ} {V : Type} (T : SimpleGraph V)
    (g : V → Fin (2 * n + 1)) :
    largeHubRainbow n T g ↔ h3Rainbow n T g := by
  unfold largeHubRainbow h3Rainbow
  rfl

lemma h3LeafNbrs_eq_hubLeafSet {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    h3LeafNbrs T v = hubLeafSet T v := by
  ext u
  simp only [h3LeafNbrs, hubLeafSet, Finset.mem_filter, Finset.mem_univ, true_and]

lemma h3Scale_eq_mpsScale (n : ℕ) : h3Scale n = RingelHubSplit.mpsScale n := rfl

lemma h3LeafNbrs_eq_ringel_leafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    h3LeafNbrs T v = RingelHubSplit.leafNbrs T v := by
  ext u
  rw [mem_h3LeafNbrs, RingelHubSplit.mem_leafNbrs]
  simp [RingelHubSplit.vdeg]

lemma h3Hub_eq_ringel_hubSet {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    h3Hub T = RingelHubSplit.hubSet T := by
  ext v
  rw [mem_h3Hub, RingelHubSplit.mem_hubSet]
  simp [h3LeafNbrs_eq_ringel_leafNbrs, h3Scale_eq_mpsScale]

lemma h3Core_eq_ringel_prunedCore {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    h3Core T = RingelHubSplit.prunedCore T := by
  ext w
  rw [mem_h3Core, RingelHubSplit.mem_prunedCore]
  simp [h3LeafNbrs_eq_ringel_leafNbrs, h3Scale_eq_mpsScale, RingelHubSplit.vdeg]

/-  Pointwise large-hub case -/

private theorem h3_large_hub_case_aux {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hbig : ∃ v : Fin (n + 1), 75 * (n / 100) ≤ (h3LeafNbrs T v).card) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g := by
  have h10000 : 10000 ≤ n := by
    have hpow : 10000 ≤ 2 ^ 196 := by norm_num
    omega
  have hbig' : ∃ v : Fin (n + 1), 75 * (n / 100) ≤ (hubLeafSet T v).card := by
    obtain ⟨v, hv⟩ := hbig
    exact ⟨v, by simpa [h3LeafNbrs_eq_hubLeafSet] using hv⟩
  obtain ⟨g, hg⟩ := large_hub_embedding_exists h10000 hT hbig'
  exact ⟨g, (largeHubRainbow_iff_h3Rainbow (T := T) (g := g)).mp hg⟩

theorem h3_large_hub_case {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree) (_hcase : h3CaseC T)
    (hbig : ∃ v : Fin (n + 1), 75 * (n / 100) ≤ (h3LeafNbrs T v).card) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g :=
  h3_large_hub_case_aux hn hT hbig

/-  Final eventual assembly -/

theorem h3_target_from_large_and_bounded
    (bounded_hubs_case : ∀ᶠ n in Filter.atTop,
      ∀ T : SimpleGraph (Fin (n + 1)),
        T.IsTree → h3CaseC T →
          (∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100)) →
            ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g) :
    H3 := by
  unfold H3
  filter_upwards [bounded_hubs_case, Filter.eventually_ge_atTop (2 ^ 196)]
    with n hb hn T hT hcase
  by_cases hbig : ∃ v : Fin (n + 1),
      75 * (n / 100) ≤ (h3LeafNbrs T v).card
  · exact h3_large_hub_case_aux hn hT hbig
  · have hbound : ∀ v : Fin (n + 1),
        (h3LeafNbrs T v).card < 75 * (n / 100) := by
      intro v
      exact lt_of_not_ge (fun hv => hbig ⟨v, hv⟩)
    exact hb T hT hcase hbound

end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

-- ===== END H3_final_scaffold_assembly.lean =====

namespace CoreOrderBuilder

open SimpleGraph

private lemma walk_crosses_finset {U : Type*} {G : SimpleGraph U} {S : Finset U}
    {x y : U} (p : G.Walk x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ a b : U, G.Adj a b ∧ a ∉ S ∧ b ∈ S := by
  induction p with
  | nil => exact absurd hy hx
  | @cons u v w hadj _ ih =>
      by_cases hv : v ∈ S
      · exact ⟨u, v, hadj, hx, hv⟩
      · exact ih hv hy

private lemma growing_embedding {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.Preconnected) (r : W) :
    ∀ k (hk : 1 ≤ k), k ≤ Fintype.card W →
      ∃ emb : Fin k ↪ W,
        emb ⟨0, by omega⟩ = r ∧
        ∀ t : Fin k, 0 < t.val →
          ∃ s : Fin k, s.val < t.val ∧ G.Adj (emb s) (emb t) := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      refine ⟨⟨fun _ => r, fun a b _ => Subsingleton.elim a b⟩, rfl, ?_⟩
      intro i hi; omega
  | succ k hk1 ih =>
      intro hk
      obtain ⟨e, he0, hpred⟩ := ih (by omega)
      have him : (Finset.univ.image e).card = k := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
      have hlt : (Finset.univ.image e).card < (Finset.univ : Finset W).card := by
        rw [him, Finset.card_univ]; omega
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨q⟩ := hG z r
      obtain ⟨a, b, hab, ha_not, hb_in⟩ :=
        walk_crosses_finset (S := Finset.univ.image e) q hz (by
          rw [← he0]
          exact Finset.mem_image_of_mem e (Finset.mem_univ _))
      obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hb_in
      subst hj0
      let e' : Fin (k + 1) → W := fun i =>
        if h : i.val < k then e ⟨i.val, h⟩ else a
      have he'_inj : Function.Injective e' := by
        intro i₁ i₂ h
        dsimp only [e'] at h
        by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
        · rw [dif_pos h1, dif_pos h2] at h
          have hsub := e.injective h
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
        · rw [dif_pos h1, dif_neg h2] at h
          exact absurd (by rw [← h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · rw [dif_neg h1, dif_pos h2] at h
          exact absurd (by rw [h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · exact Fin.ext (by omega)
      have he'_zero : (⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) ⟨0, by omega⟩ = r := by
        change e' ⟨0, by omega⟩ = r
        rw [show e' ⟨0, by omega⟩ = e ⟨0, by omega⟩ from by
          dsimp only [e']; rw [dif_pos (by omega)]]
        exact he0
      have he'_pred : ∀ i : Fin (k + 1), 0 < i.val →
          ∃ j : Fin (k + 1), j.val < i.val ∧
            G.Adj ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) j)
                  ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) i) := by
        intro i hi
        change ∃ j : Fin (k + 1), j.val < i.val ∧ G.Adj (e' j) (e' i)
        by_cases hik : i.val < k
        · rw [show e' i = e ⟨i.val, hik⟩ from by dsimp only [e']; rw [dif_pos hik]]
          obtain ⟨j, hjlt, hadj⟩ := hpred ⟨i.val, hik⟩ hi
          refine ⟨⟨j.val, by omega⟩, hjlt, ?_⟩
          have hjk : (⟨j.val, by omega⟩ : Fin (k + 1)).val < k := j.isLt
          rw [show e' ⟨j.val, by omega⟩ = e j from by
            dsimp only [e']; rw [dif_pos hjk]]
          exact hadj
        · have hik_eq : i.val = k := by omega
          refine ⟨⟨j0.val, by omega⟩, ?_, ?_⟩
          · rw [hik_eq]; exact j0.isLt
          · have hj0k : (⟨j0.val, by omega⟩ : Fin (k + 1)).val < k := j0.isLt
            rw [show e' i = a from by dsimp only [e']; rw [dif_neg hik]]
            rw [show e' ⟨j0.val, by omega⟩ = e j0 from by
              dsimp only [e']; rw [dif_pos hj0k]]
            exact hab.symm
      exact ⟨⟨e', he'_inj⟩, he'_zero, he'_pred⟩

private lemma tree_of_leaf_complement (m : ℕ)
    {T : SimpleGraph (Fin (m + 1))} [DecidableRel T.Adj] (hT : T.IsTree)
    (U : Finset (Fin (m + 1))) (hUne : U.Nonempty)
    (hleaf : ∀ x : Fin (m + 1), x ∉ U → T.degree x = 1) :
    (T.induce (U : Set (Fin (m + 1)))).IsTree := by
  classical
  have hne : Nonempty ↥(U : Set (Fin (m + 1))) := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨⟨x, by simpa using hx⟩⟩
  have hpre : (T.induce (U : Set (Fin (m + 1)))).Preconnected := by
    refine hT.connected.preconnected.induce_of_degree_eq_one ?_
    intro x hx a ha b hb
    have hxdeg : T.degree x = 1 := hleaf x (by simpa using hx)
    obtain ⟨u, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hxdeg
    exact (hu a ha).trans (hu b hb).symm
  exact ⟨⟨hpre⟩, hT.isAcyclic.induce _⟩

private lemma prunedCore_nonempty {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree) :
    (RingelHubSplit.prunedCore T).Nonempty := by
  classical
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hdeg_all : ∀ w : Fin (n + 1), T.degree w = 1 := by
    intro w
    have hw : w ∉ RingelHubSplit.prunedCore T := by simp [hne]
    have hv : RingelHubSplit.vdeg T w = 1 := by
      by_contra hnot
      exact hw ((RingelHubSplit.mem_prunedCore).mpr (fun h => hnot h.1))
    simpa [RingelHubSplit.vdeg] using hv
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ w : Fin (n + 1), T.degree w = n + 1 := by
    simp [hdeg_all]
  have hc := hT.card_edgeFinset
  simp at hc
  have hbig : 2 ≤ n := by
    have hpow : 2 ≤ 2 ^ 196 := by norm_num
    omega
  omega

private lemma prunedCore_induce_isTree {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree) :
    (T.induce (RingelHubSplit.prunedCore T : Set (Fin (n + 1)))).IsTree := by
  classical
  have hne := prunedCore_nonempty (T := T) hn hT
  apply tree_of_leaf_complement n hT (RingelHubSplit.prunedCore T) hne
  intro w hw
  have hv : RingelHubSplit.vdeg T w = 1 := by
    by_contra hnot
    exact hw ((RingelHubSplit.mem_prunedCore).mpr (fun h => hnot h.1))
  simpa [RingelHubSplit.vdeg] using hv

theorem coreOrder_of_isTree_root {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (core : Finset (Fin (n + 1))) (r : ↥core)
    (hG : (T.induce (core : Set (Fin (n + 1)))).IsTree) :
    Nonempty (H3CoreSlotWrapper.CoreOrder (T := T) core) := by
  classical
  let W := ↥core
  let G : SimpleGraph W := T.induce (core : Set (Fin (n + 1)))
  have hG' : G.IsTree := hG
  have hcardW : Fintype.card W = core.card := Fintype.card_coe core
  have hk1 : 1 ≤ core.card := by
    have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  have hpre : G.Preconnected := hG'.connected.preconnected
  let hex := growing_embedding hpre r core.card hk1 (by omega)
  let e : Fin core.card ↪ W := Classical.choose hex
  have he0 : e ⟨0, by omega⟩ = r := (Classical.choose_spec hex).1
  have hpredSpec : ∀ i : Fin core.card, 0 < i.val →
      ∃ j : Fin core.card, j.val < i.val ∧ G.Adj (e j) (e i) :=
    (Classical.choose_spec hex).2
  have he_inj : Function.Injective e := e.injective
  have he_bij : Function.Bijective e := by
    -- finite injective => bijective
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨he_inj, ?_⟩
    rw [Fintype.card_fin, hcardW]
  let rank : Fin core.card ≃ W := Equiv.ofBijective e he_bij
  have hrank_apply : ∀ i, rank i = e i := fun i => rfl
  let pred : (i : Fin core.card) → 0 < i.val → Fin core.card :=
    fun i hi => Classical.choose (hpredSpec i hi)
  have hpred_lt : ∀ i hi, (pred i hi).val < i.val :=
    fun i hi => (Classical.choose_spec (hpredSpec i hi)).1
  have hpred_adj : ∀ i hi, G.Adj (rank (pred i hi)) (rank i) := by
    intro i hi
    have hadj := (Classical.choose_spec (hpredSpec i hi)).2
    change G.Adj (e (pred i hi)) (e i)
    exact hadj
  refine ⟨{
    card_pos := by omega
    rank := rank
    prev := pred
    prev_lt := hpred_lt
    prev_adj := ?_
    edge_cover := ?_ }⟩
  · intro i hi
    have hadj := hpred_adj i hi
    exact SimpleGraph.induce_adj.mp hadj
  · intro x y hxy
    have hxyG : G.Adj x y := SimpleGraph.induce_adj.mpr hxy
    let edgeOf : Fin (core.card - 1) → Sym2 W := fun t =>
      s(rank (pred ⟨t.val + 1, by omega⟩ (by simp)),
        rank ⟨t.val + 1, by omega⟩)
    have hinj : Function.Injective edgeOf := by
      intro t₁ t₂ h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (rank.injective h2)
        simp at hv
        exact Fin.ext (by omega)
      · have hlt1 := hpred_lt ⟨t₁.val + 1, by omega⟩ (by simp)
        have hlt2 := hpred_lt ⟨t₂.val + 1, by omega⟩ (by simp)
        have e1 := congrArg Fin.val (rank.injective h1)
        have e2 := congrArg Fin.val (rank.injective h2)
        simp at hlt1 hlt2 e1 e2
        omega
    have hsub : Finset.univ.image edgeOf ⊆ G.edgeFinset := by
      intro ed he
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr (hpred_adj ⟨t.val + 1, by omega⟩ (by simp))
    have hcard : (Finset.univ.image edgeOf).card = G.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hc := hG'.card_edgeFinset
      omega
    have heq : Finset.univ.image edgeOf = G.edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : s(x, y) ∈ Finset.univ.image edgeOf := by
      rw [heq]
      exact G.mem_edgeFinset.mpr hxyG
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
    let i : Fin core.card := ⟨t.val + 1, by omega⟩
    have hi0 : 0 < i.val := by simp [i]
    refine ⟨i, hi0, ?_⟩
    have hsym : s(x, y) = s(rank (pred i hi0), rank i) := by
      rw [← ht]
    rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · right
      exact ⟨hy.symm, hx.symm⟩
    · left
      exact ⟨hx.symm, hy.symm⟩

theorem coreOrder_exists {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hcore : (RingelHubSplit.prunedCore T).card ≤ n / 100) :
    Nonempty (H3CoreSlotWrapper.CoreOrder (T := T) (RingelHubSplit.prunedCore T)) := by
  classical
  obtain ⟨r0, hr0⟩ := prunedCore_nonempty (T := T) hn hT
  exact coreOrder_of_isTree_root (RingelHubSplit.prunedCore T) ⟨r0, hr0⟩
    (prunedCore_induce_isTree (T := T) hn hT)

theorem coreOrder_h3Core_exists {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hcore : (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.h3Core T).card ≤ n / 100) :
    Nonempty (H3CoreSlotWrapper.CoreOrder (T := T)
      (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.h3Core T)) := by
  classical
  have hn2 : 2 ≤ n := by
    have hpow : 2 ≤ 2 ^ 196 := by norm_num
    omega
  obtain ⟨r0, hr0⟩ :=
    _root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.h3Core_nonempty (T := T) hn2
  exact coreOrder_of_isTree_root _ ⟨r0, hr0⟩
    (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.h3Core_induce_isTree (T := T) hT hn2)

theorem coreOrder_leafPartition_h3Core_exists {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hcore : (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.H3LeafPartition.h3Core T).card ≤ n / 100) :
    Nonempty (H3CoreSlotWrapper.CoreOrder (T := T)
      (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.H3LeafPartition.h3Core T)) := by
  classical
  obtain ⟨r0, hr0⟩ :=
    _root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.H3LeafPartition.h3Core_nonempty
      (T := T) hn
  exact coreOrder_of_isTree_root _ ⟨r0, hr0⟩
    (_root_.OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.H3LeafPartition.h3CoreGraph_isTree
      (T := T) hT hn)

end CoreOrderBuilder

namespace OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

open SimpleGraph Filter
open scoped BigOperators
open H3CoreSlotWrapper

/-  Bridges between the local Section 7 worlds -/

private lemma h3B_mpsScale_eq (n : ℕ) :
    RingelHubSplit.mpsScale n = h3Scale n := rfl

private lemma h3B_leafNbrs_eq {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    RingelHubSplit.leafNbrs T v = h3LeafNbrs T v := by
  classical
  ext u
  rw [RingelHubSplit.mem_leafNbrs, mem_h3LeafNbrs]
  constructor
  · intro h; exact ⟨h.1, by simpa [RingelHubSplit.vdeg] using h.2⟩
  · intro h; exact ⟨h.1, by simpa [RingelHubSplit.vdeg] using h.2⟩

private lemma h3B_prunedCore_eq {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    RingelHubSplit.prunedCore T = h3Core T := by
  classical
  ext w
  rw [RingelHubSplit.mem_prunedCore, mem_h3Core]
  simp [RingelHubSplit.vdeg, h3B_leafNbrs_eq, h3B_mpsScale_eq]

private lemma h3B_hubSet_eq {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    RingelHubSplit.hubSet T = h3Hub T := by
  classical
  ext v
  rw [RingelHubSplit.mem_hubSet, mem_h3Hub]
  simp [h3B_leafNbrs_eq, h3B_mpsScale_eq]

private lemma h3B_twigLeaves_eq_h3LeafNbrs {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    H3LeafAttach.twigLeaves T v = h3LeafNbrs T v := by
  classical
  ext u
  simp [H3LeafAttach.twigLeaves, h3LeafNbrs]

private lemma h3B_twigLeaves_eq_ringel {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (v : Fin (n + 1)) :
    H3LeafAttach.twigLeaves T v = RingelHubSplit.leafNbrs T v := by
  rw [h3B_twigLeaves_eq_h3LeafNbrs, h3B_leafNbrs_eq]

/-  Scale power bound -/

private lemma h3B_sq_succ_add_two_le_pow_two (s : ℕ) (hs : 14 ≤ s) :
    (s + 1) ^ 2 + 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      have hpoly : 2 * s + 3 ≤ (s + 1) ^ 2 + 2 := by nlinarith
      have h2s : 2 * s + 3 ≤ 2 ^ s := le_trans hpoly ih
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
      have hgoal : (s + 1 + 1) ^ 2 + 2 = ((s + 1) ^ 2 + 2) + (2 * s + 3) := by ring
      omega

private lemma h3B_n_lt_two_pow_aux (n : ℕ) (hn : 2 ^ 196 ≤ n) :
    n < 2 ^ (2 ^ Nat.sqrt (Nat.log 2 n) - 2) := by
  have hlog : 196 ≤ Nat.log 2 n := by
    have h := Nat.log_mono (b := 2) (c := 2) (m := 2 ^ 196) (n := n)
      (by norm_num) (le_refl 2) hn
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hs : 14 ≤ Nat.sqrt (Nat.log 2 n) := by
    rw [Nat.le_sqrt]
    omega
  have hm_lt : Nat.log 2 n < (Nat.sqrt (Nat.log 2 n) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt (Nat.log 2 n)
    simpa [pow_two] using h
  have hdom := h3B_sq_succ_add_two_le_pow_two (Nat.sqrt (Nat.log 2 n)) hs
  have hm1_le : Nat.log 2 n + 1 ≤ 2 ^ Nat.sqrt (Nat.log 2 n) - 2 := by
    omega
  calc
    n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ 2 ^ (2 ^ Nat.sqrt (Nat.log 2 n) - 2) :=
      Nat.pow_le_pow_right (by norm_num) hm1_le

private lemma h3B_n_lt_two_pow_h3Scale (n : ℕ) (hn : 2 ^ 196 ≤ n) :
    n < 2 ^ (h3Scale n - 2) := by
  unfold h3Scale
  exact h3B_n_lt_two_pow_aux n hn

/-  Cyclic gap as absolute difference on the core range -/

private lemma h3B_cycGap_eq_of_le {N : ℕ} {x y : Fin N} (hle : y.val ≤ x.val)
    (hhalf : x.val - y.val < N - (x.val - y.val)) :
    H3LeafAttach.cycGap x y = x.val - y.val := by
  have hx := x.isLt
  have hy := y.isLt
  unfold H3LeafAttach.cycGap
  by_cases heq : x.val = y.val
  · have hxy0 : (x - y).val = 0 := by
      rw [Fin.val_sub]
      have : N - y.val + x.val = N := by omega
      rw [this, Nat.mod_self]
    have hyx0 : (y - x).val = 0 := by
      rw [Fin.val_sub]
      have : N - x.val + y.val = N := by omega
      rw [this, Nat.mod_self]
    rw [hxy0, hyx0]
    omega
  · have hlt : y.val < x.val := by omega
    have hxy : (x - y).val = x.val - y.val := by
      rw [Fin.val_sub]
      have hN : N - y.val + x.val = N + (x.val - y.val) := by omega
      rw [hN, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hyx : (y - x).val = N - (x.val - y.val) := by
      rw [Fin.val_sub]
      have hN : N - x.val + y.val = N - (x.val - y.val) := by omega
      rw [hN, Nat.mod_eq_of_lt (by omega)]
    rw [hxy, hyx]
    exact Nat.min_eq_left (le_of_lt hhalf)

private lemma h3B_cycGap_eq_h3Dist {N : ℕ} {x y : Fin N}
    (hhalf : h3Dist x.val y.val < N - h3Dist x.val y.val) :
    H3LeafAttach.cycGap x y = h3Dist x.val y.val := by
  unfold h3Dist at hhalf ⊢
  by_cases hle : y.val ≤ x.val
  · have hd : (x.val - y.val) + (y.val - x.val) = x.val - y.val := by omega
    rw [hd] at hhalf ⊢
    exact h3B_cycGap_eq_of_le hle hhalf
  · have hlt : x.val < y.val := by omega
    have hd : (x.val - y.val) + (y.val - x.val) = y.val - x.val := by omega
    rw [hd] at hhalf ⊢
    have h := h3B_cycGap_eq_of_le (x := y) (y := x) (le_of_lt hlt) hhalf
    rw [H3LeafAttach.cycGap_comm, h]

private lemma h3B_foldEquiv_val (m : ℕ) (j : Fin m) :
    (H3LeafAttach.foldEquiv m j).val = (H3LeafAttach.foldSlot m j).val := rfl

/-  Rooted core ordering for the bounded-hubs case -/

private lemma h3B_walk_crosses_finset {U : Type*} {G : SimpleGraph U} {S : Finset U}
    {x y : U} (p : G.Walk x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ a b : U, G.Adj a b ∧ a ∉ S ∧ b ∈ S := by
  induction p with
  | nil => exact absurd hy hx
  | @cons u v w hadj _ ih =>
      by_cases hv : v ∈ S
      · exact ⟨u, v, hadj, hx, hv⟩
      · exact ih hv hy

private lemma h3B_growing_embedding {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.Preconnected) (r : W) :
    ∀ k (hk : 1 ≤ k), k ≤ Fintype.card W →
      ∃ emb : Fin k ↪ W,
        emb ⟨0, by omega⟩ = r ∧
        ∀ t : Fin k, 0 < t.val →
          ∃ s : Fin k, s.val < t.val ∧ G.Adj (emb s) (emb t) := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      refine ⟨⟨fun _ => r, fun a b _ => Subsingleton.elim a b⟩, rfl, ?_⟩
      intro i hi; omega
  | succ k hk1 ih =>
      intro hk
      obtain ⟨e, he0, hpred⟩ := ih (by omega)
      have him : (Finset.univ.image e).card = k := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
      have hlt : (Finset.univ.image e).card < (Finset.univ : Finset W).card := by
        rw [him, Finset.card_univ]; omega
      obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨q⟩ := hG z r
      obtain ⟨a, b, hab, ha_not, hb_in⟩ :=
        h3B_walk_crosses_finset (S := Finset.univ.image e) q hz (by
          rw [← he0]
          exact Finset.mem_image_of_mem e (Finset.mem_univ _))
      obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hb_in
      subst hj0
      let e' : Fin (k + 1) → W := fun i =>
        if h : i.val < k then e ⟨i.val, h⟩ else a
      have he'_inj : Function.Injective e' := by
        intro i₁ i₂ h
        dsimp only [e'] at h
        by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
        · rw [dif_pos h1, dif_pos h2] at h
          have hsub := e.injective h
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
        · rw [dif_pos h1, dif_neg h2] at h
          exact absurd (by rw [← h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · rw [dif_neg h1, dif_pos h2] at h
          exact absurd (by rw [h]; exact Finset.mem_image_of_mem e (Finset.mem_univ _)) ha_not
        · exact Fin.ext (by omega)
      have he'_zero : (⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) ⟨0, by omega⟩ = r := by
        change e' ⟨0, by omega⟩ = r
        rw [show e' ⟨0, by omega⟩ = e ⟨0, by omega⟩ from by
          dsimp only [e']; rw [dif_pos (by omega)]]
        exact he0
      have he'_pred : ∀ i : Fin (k + 1), 0 < i.val →
          ∃ j : Fin (k + 1), j.val < i.val ∧
            G.Adj ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) j)
                  ((⟨e', he'_inj⟩ : Fin (k + 1) ↪ W) i) := by
        intro i hi
        change ∃ j : Fin (k + 1), j.val < i.val ∧ G.Adj (e' j) (e' i)
        by_cases hik : i.val < k
        · rw [show e' i = e ⟨i.val, hik⟩ from by dsimp only [e']; rw [dif_pos hik]]
          obtain ⟨j, hjlt, hadj⟩ := hpred ⟨i.val, hik⟩ hi
          refine ⟨⟨j.val, by omega⟩, hjlt, ?_⟩
          have hjk : (⟨j.val, by omega⟩ : Fin (k + 1)).val < k := j.isLt
          rw [show e' ⟨j.val, by omega⟩ = e j from by
            dsimp only [e']; rw [dif_pos hjk]]
          exact hadj
        · have hik_eq : i.val = k := by omega
          refine ⟨⟨j0.val, by omega⟩, ?_, ?_⟩
          · rw [hik_eq]; exact j0.isLt
          · have hj0k : (⟨j0.val, by omega⟩ : Fin (k + 1)).val < k := j0.isLt
            rw [show e' i = a from by dsimp only [e']; rw [dif_neg hik]]
            rw [show e' ⟨j0.val, by omega⟩ = e j0 from by
              dsimp only [e']; rw [dif_pos hj0k]]
            exact hab.symm
      exact ⟨⟨e', he'_inj⟩, he'_zero, he'_pred⟩

private noncomputable def h3B_coreOrder {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    {core : Finset (Fin (n + 1))}
    (hG : (T.induce (core : Set (Fin (n + 1)))).IsTree)
    (hpos : 0 < core.card) :
    H3CoreSlotWrapper.CoreOrder (T := T) core := by
  classical
  let G : SimpleGraph ↥core := T.induce (core : Set (Fin (n + 1)))
  have hG' : G.IsTree := hG
  have hGpre : G.Preconnected := hG'.connected.preconnected
  let r : Fin (n + 1) := Classical.choose (Finset.card_pos.mp hpos)
  have hr : r ∈ core := Classical.choose_spec (Finset.card_pos.mp hpos)
  let rW : ↥core := ⟨r, hr⟩
  have hcardW : Fintype.card ↥core = core.card := by simp
  have hleW : core.card ≤ Fintype.card ↥core := by omega
  let hex := h3B_growing_embedding (G := G) hGpre rW core.card (by omega) hleW
  let e : Fin core.card ↪ ↥core := Classical.choose hex
  have hpred : ∀ i : Fin core.card, 0 < i.val →
      ∃ j : Fin core.card, j.val < i.val ∧ G.Adj (e j) (e i) :=
    (Classical.choose_spec hex).2
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, by simpa using hcardW.symm⟩
  let eqv : Fin core.card ≃ ↥core := Equiv.ofBijective e hbij
  let predFn : (i : Fin core.card) → 0 < i.val → Fin core.card :=
    fun i hi => Classical.choose (hpred i hi)
  have predFn_lt : ∀ i hi, (predFn i hi).val < i.val :=
    fun i hi => (Classical.choose_spec (hpred i hi)).1
  have predFn_adj : ∀ i hi, T.Adj (eqv (predFn i hi)).val (eqv i).val := by
    intro i hi
    have hadj := (Classical.choose_spec (hpred i hi)).2
    have hGadj : G.Adj (eqv (predFn i hi)) (eqv i) := by
      change G.Adj (e (predFn i hi)) (e i)
      exact hadj
    exact hGadj
  refine ⟨hpos, eqv, predFn, predFn_lt, predFn_adj, ?_⟩
  intro x y hxy
  have hxyG : G.Adj x y := hxy
  let edgeOf : Fin (core.card - 1) → Sym2 ↥core := fun t =>
    s(eqv (predFn ⟨t.val + 1, by have := t.isLt; omega⟩ (by simp)),
      eqv ⟨t.val + 1, by have := t.isLt; omega⟩)
  have hinj : Function.Injective edgeOf := by
    intro t₁ t₂ h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (eqv.injective h2)
      simp at hv
      exact Fin.ext (by omega)
    · have hlt1 := predFn_lt ⟨t₁.val + 1, by have := t₁.isLt; omega⟩ (by simp)
      have hlt2 := predFn_lt ⟨t₂.val + 1, by have := t₂.isLt; omega⟩ (by simp)
      have e1 := congrArg Fin.val (eqv.injective h1)
      have e2 := congrArg Fin.val (eqv.injective h2)
      simp at hlt1 hlt2 e1 e2
      omega
  have hsub : Finset.univ.image edgeOf ⊆ G.edgeFinset := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact G.mem_edgeFinset.mpr
      (predFn_adj ⟨t.val + 1, by have := t.isLt; omega⟩ (by simp))
  have hcard : (Finset.univ.image edgeOf).card = G.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hc := hG'.card_edgeFinset
    rw [hcardW] at hc
    omega
  have heq : Finset.univ.image edgeOf = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : s(x, y) ∈ Finset.univ.image edgeOf := by
    rw [heq]
    exact G.mem_edgeFinset.mpr hxyG
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hmem
  let i0 : Fin core.card := ⟨t.val + 1, by have := t.isLt; omega⟩
  have hi0 : 0 < i0.val := by simp [i0]
  have hedge_eq : s(x, y) = s(eqv (predFn i0 hi0), eqv i0) := by
    simpa [edgeOf, i0, hi0] using ht.symm
  rcases Sym2.eq_iff.1 hedge_eq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨i0, hi0, Or.inr ⟨hy.symm, hx.symm⟩⟩
  · exact ⟨i0, hi0, Or.inl ⟨hx.symm, hy.symm⟩⟩

/-  Explicit hub enumeration -/

private structure H3BHubEnumData {α : Type*} [DecidableEq α]
    {hubs V1 : Finset α} (hV1sub : V1 ⊆ hubs)
    (z : Fin V1.card ≃ ↥V1) (w : Fin (hubs \ V1).card ≃ ↥(hubs \ V1))
    (foldE : Fin V1.card ≃ Fin V1.card) where
  e : Fin hubs.card ≃ ↥hubs
  e_lt : ∀ (j : Fin hubs.card) (hj : j.val < V1.card),
    e j = ⟨(z (foldE ⟨j.val, hj⟩)).val, hV1sub (z (foldE ⟨j.val, hj⟩)).property⟩
  e_ge : ∀ (j : Fin hubs.card) (hj : ¬ j.val < V1.card)
    (k : Fin (hubs \ V1).card) (hjk : j.val = V1.card + k.val),
    e j = ⟨(w k).val, (Finset.mem_sdiff.mp (w k).property).1⟩
  e_mem_iff : ∀ j : Fin hubs.card, j.val < V1.card ↔ (e j).val ∈ V1

private noncomputable def h3B_hubEnumData {α : Type*} [DecidableEq α]
    {hubs V1 : Finset α} (hV1sub : V1 ⊆ hubs)
    (z : Fin V1.card ≃ ↥V1) (w : Fin (hubs \ V1).card ≃ ↥(hubs \ V1))
    (foldE : Fin V1.card ≃ Fin V1.card) :
    H3BHubEnumData hV1sub z w foldE := by
  classical
  have hcard : V1.card + (hubs \ V1).card = hubs.card := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hV1sub
  let f : Fin hubs.card → ↥hubs := fun j =>
    if hj : j.val < V1.card then
      let i := foldE ⟨j.val, hj⟩
      ⟨(z i).val, hV1sub (z i).property⟩
    else
      let k : Fin (hubs \ V1).card := ⟨j.val - V1.card, by have := j.isLt; omega⟩
      ⟨(w k).val, (Finset.mem_sdiff.mp (w k).property).1⟩
  have hf_lt : ∀ (j : Fin hubs.card) (hj : j.val < V1.card),
      f j = ⟨(z (foldE ⟨j.val, hj⟩)).val, hV1sub (z (foldE ⟨j.val, hj⟩)).property⟩ := by
    intro j hj
    dsimp only [f]
    rw [dif_pos hj]
  have hf_ge : ∀ (j : Fin hubs.card) (hj : ¬ j.val < V1.card)
      (k : Fin (hubs \ V1).card) (hjk : j.val = V1.card + k.val),
      f j = ⟨(w k).val, (Finset.mem_sdiff.mp (w k).property).1⟩ := by
    intro j hj k hjk
    dsimp only [f]
    rw [dif_neg hj]
    have hk_eq : (⟨j.val - V1.card, by have := j.isLt; omega⟩ : Fin (hubs \ V1).card) = k := by
      apply Fin.ext
      simp
      omega
    rw [hk_eq]
  have hf_mem_iff : ∀ j, j.val < V1.card ↔ (f j).val ∈ V1 := by
    intro j
    by_cases hj : j.val < V1.card
    · rw [hf_lt j hj]
      simp [hj, (z (foldE ⟨j.val,hj⟩)).property]
    · let k : Fin (hubs \ V1).card := ⟨j.val - V1.card, by have := j.isLt; omega⟩
      have hjk : j.val = V1.card + k.val := by dsimp [k]; omega
      rw [hf_ge j hj k hjk]
      simp only [hj, false_iff]
      intro hmem
      have hwmem := (w k).property
      exact (Finset.mem_sdiff.mp hwmem).2 hmem
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    have hiff1 := hf_mem_iff j1
    have hiff2 := hf_mem_iff j2
    by_cases h1 : j1.val < V1.card <;> by_cases h2 : j2.val < V1.card
    · rw [hf_lt j1 h1, hf_lt j2 h2] at h
      have hzv : (z (foldE ⟨j1.val,h1⟩)).val = (z (foldE ⟨j2.val,h2⟩)).val :=
        congrArg (fun w : ↥hubs => w.val) h
      have hz : z (foldE ⟨j1.val,h1⟩) = z (foldE ⟨j2.val,h2⟩) := Subtype.ext hzv
      have hfold := z.injective hz
      have hi := foldE.injective hfold
      exact Fin.ext (by simpa using congrArg Fin.val hi)
    · exfalso
      have hm1 : (f j1).val ∈ V1 := hiff1.mp h1
      have hm2 : (f j2).val ∉ V1 := fun hm => h2 (hiff2.mpr hm)
      exact hm2 (by rw [← h]; exact hm1)
    · exfalso
      have hm2 : (f j2).val ∈ V1 := hiff2.mp h2
      have hm1 : (f j1).val ∉ V1 := fun hm => h1 (hiff1.mpr hm)
      exact hm1 (by rw [h]; exact hm2)
    · let k1 : Fin (hubs \ V1).card := ⟨j1.val - V1.card, by have := j1.isLt; omega⟩
      let k2 : Fin (hubs \ V1).card := ⟨j2.val - V1.card, by have := j2.isLt; omega⟩
      have hjk1 : j1.val = V1.card + k1.val := by dsimp [k1]; omega
      have hjk2 : j2.val = V1.card + k2.val := by dsimp [k2]; omega
      rw [hf_ge j1 h1 k1 hjk1, hf_ge j2 h2 k2 hjk2] at h
      have hwv : (w k1).val = (w k2).val := congrArg (fun w : ↥hubs => w.val) h
      have hw : w k1 = w k2 := Subtype.ext hwv
      have hk := w.injective hw
      have hv : k1.val = k2.val := congrArg Fin.val hk
      apply Fin.ext
      dsimp [k1, k2] at hv
      omega
  have hf_surj : Function.Surjective f := by
    intro x
    by_cases hx : x.val ∈ V1
    · let i0 : ↥V1 := ⟨x.val, hx⟩
      let i1 : Fin V1.card := z.symm i0
      let jm : Fin V1.card := foldE.symm i1
      let j : Fin hubs.card := ⟨jm.val, by have := jm.isLt; omega⟩
      have hj : j.val < V1.card := by dsimp [j,jm]; exact jm.isLt
      refine ⟨j, ?_⟩
      rw [hf_lt j hj]
      have hfin : (⟨j.val, hj⟩ : Fin V1.card) = jm := by
        apply Fin.ext
        rfl
      have hfold : foldE ⟨j.val, hj⟩ = i1 := by
        rw [hfin]
        exact foldE.apply_symm_apply i1
      rw [hfold]
      have hz : z i1 = i0 := z.apply_symm_apply i0
      apply Subtype.ext
      exact congrArg (fun v : ↥V1 => v.val) hz
    · let k0 : ↥(hubs \ V1) := ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
      let k : Fin (hubs \ V1).card := w.symm k0
      let j : Fin hubs.card := ⟨V1.card + k.val, by
        have hk := k.isLt; omega⟩
      have hj : ¬ j.val < V1.card := by dsimp [j]; omega
      have hjk : j.val = V1.card + k.val := rfl
      refine ⟨j, ?_⟩
      rw [hf_ge j hj k hjk]
      have hw : w k = k0 := w.apply_symm_apply k0
      apply Subtype.ext
      exact congrArg (fun v : ↥(hubs \ V1) => v.val) hw
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, ?_, ?_, ?_⟩
  · intro j hj
    exact hf_lt j hj
  · intro j hj k hjk
    exact hf_ge j hj k hjk
  · intro j
    exact hf_mem_iff j

/-  Bounded-hubs HubSlotData construction -/

theorem h3HubSlotData_exists {n : ℕ} (hn : 2 ^ 196 ≤ n)
    {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    (hcase : h3CaseC T)
    (hbound : ∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100)) :
    ∃ D : H3LeafAttach.HubSlotData n T,
      D.core = h3Core T ∧ D.hubs = h3Hub T ∧ D.L = h3Scale n := by
  classical
  have hn2 : 2 ≤ n := by
    have hpow : 2 ≤ 2 ^ 196 := by norm_num
    omega
  have hL : 16384 ≤ h3Scale n := by
    have h := RingelHubSplit.scale_ge_16384 hn
    rwa [h3B_mpsScale_eq] at h
  have hq10 : 10000000000 ≤ n / 100 := RingelHubSplit.div100_ge_ten_billion hn
  have hq4 : 4 ≤ n / 100 := by omega
  have hqpos : 1 ≤ n / 100 := by omega
  have hbound' : ∀ v : Fin (n + 1),
      (RingelHubSplit.leafNbrs T v).card < 75 * (n / 100) := by
    intro v
    rw [h3B_leafNbrs_eq]
    exact hbound v
  have hcore' : (RingelHubSplit.prunedCore T).card ≤ n / 100 := by
    rw [h3B_prunedCore_eq]
    exact hcase
  obtain ⟨V1, hV1subHubSet, hV1nonempty, hV1gt5, hV1cases,
      hV1width, hV2width⟩ :=
    RingelHubSplit.hub_split_lemma hn hT hcore' hbound'
  let hubs := h3Hub T
  let V2 := hubs \ V1
  let core := h3Core T
  have hV1subHubs : V1 ⊆ hubs := by
    intro x hx
    have hx' := hV1subHubSet hx
    rwa [h3B_hubSet_eq] at hx'
  have hV1subCore : V1 ⊆ core :=
    hV1subHubs.trans (h3Hub_subset_h3Core T hn2)
  have hV2subHubs : V2 ⊆ hubs := Finset.sdiff_subset
  have hV2subCore : V2 ⊆ core :=
    hV2subHubs.trans (h3Hub_subset_h3Core T hn2)
  let V0 : Finset (Fin (n + 1)) := core \ (V1 ∪ V2)
  have hV0subCore : V0 ⊆ core := Finset.sdiff_subset
  have h01 : ∀ x, x ∈ V0 → x ∈ V1 → False := by
    intro x hx hx1
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left V2 hx1)
  have h02 : ∀ x, x ∈ V0 → x ∈ V2 → False := by
    intro x hx hx2
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right V1 hx2)
  have h12 : ∀ x, x ∈ V1 → x ∈ V2 → False := by
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx1
  have hcover : ∀ x, x ∈ core → x ∈ V0 ∨ x ∈ V1 ∨ x ∈ V2 := by
    intro x hx
    by_cases hx1 : x ∈ V1
    · exact Or.inr (Or.inl hx1)
    · by_cases hx2 : x ∈ V2
      · exact Or.inr (Or.inr hx2)
      · left
        refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
        rw [Finset.mem_union]
        rintro (h | h)
        · exact hx1 h
        · exact hx2 h
  have hV1width' : V1.card * (8 * h3Scale n) ≤ n / 100 := by
    have h := hV1width
    rwa [h3B_mpsScale_eq] at h
  have hV2width' : V2.card * (8 * h3Scale n) ≤ n / 100 := by
    have h := hV2width
    rw [h3B_mpsScale_eq, h3B_hubSet_eq] at h
    exact h
  have hV1le : V1.card ≤ n / 100 := by
    calc V1.card = V1.card * 1 := (Nat.mul_one _).symm
      _ ≤ V1.card * (8 * h3Scale n) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n / 100 := hV1width'
  have hV2le : V2.card ≤ n / 100 := by
    calc V2.card = V2.card * 1 := (Nat.mul_one _).symm
      _ ≤ V2.card * (8 * h3Scale n) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n / 100 := hV2width'
  have hpowN := h3B_n_lt_two_pow_h3Scale n hn
  have hpow1 : V1.card < 2 ^ (h3Scale n - 2) :=
    lt_of_le_of_lt (le_trans hV1le (Nat.div_le_self n 100)) hpowN
  have hpow2 : V2.card < 2 ^ (h3Scale n - 2) :=
    lt_of_le_of_lt (le_trans hV2le (Nat.div_le_self n 100)) hpowN
  have hcore_le : core.card ≤ n / 100 := by
    dsimp [core]
    exact hcase
  have hposcore : 0 < core.card := by
    dsimp [core]
    exact Finset.card_pos.mpr (h3Core_nonempty T hn2)
  have hGcore : (T.induce (core : Set (Fin (n + 1)))).IsTree := by
    dsimp [core]
    exact h3Core_induce_isTree T hT hn2
  let W : H3CoreSlotWrapper.CoreOrder (T := T) core :=
    h3B_coreOrder hGcore hposcore
  obtain ⟨E⟩ := H3CoreSlotWrapper.small_core_slot_embedding
    (core := core) (V0 := V0) (V1 := V1) (V2 := V2)
    (L := h3Scale n) (q0 := n / 100) W hL hq4 hcore_le
    hV1subCore hV2subCore h01 h02 h12 hcover hV1width' hV2width' hpow1 hpow2
  have hboundsE : ∀ x : ↥core,
      77 * (n / 100) ≤ E.posCore x ∧ E.posCore x < 99 * (n / 100) :=
    E.posCore_bounds (q0 := n / 100) hqpos hV1width' hV2width' hcover
  have hpos_lt : ∀ x : ↥core, E.posCore x < 2 * n + 1 := by
    intro x
    have hb := (hboundsE x).2
    have h100 : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
    omega
  let pos : ↥core → Fin (2 * n + 1) := fun x => ⟨E.posCore x, hpos_lt x⟩
  have hpos_val : ∀ x : ↥core, (pos x).val = E.posCore x := fun x => rfl
  have hcycGap_h3Dist : ∀ x y : ↥core, T.Adj x.val y.val →
      H3LeafAttach.cycGap (pos x) (pos y) =
        h3Dist (E.posCore x) (E.posCore y) := by
    intro x y _hxy
    have hhalf : h3Dist (pos x).val (pos y).val <
        (2 * n + 1) - h3Dist (pos x).val (pos y).val := by
      have hbx := (hboundsE x).2
      have hby := (hboundsE y).2
      have h100 : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
      dsimp [pos]
      unfold h3Dist
      omega
    have hcyc := h3B_cycGap_eq_h3Dist (N := 2 * n + 1) hhalf
    simpa [hpos_val] using hcyc
  have hnonV1_core_pos : ∀ x : ↥core, x.val ∉ V1 →
      90 * (n / 100) ≤ (pos x).val ∧ (pos x).val < 99 * (n / 100) := by
    intro x hxnot
    have hb := hboundsE x
    rcases hcover x.val x.2 with h0 | h1 | h2
    · have h0b := Finset.mem_Ico.mp (E.posV0 x h0)
      constructor
      · simpa [pos] using h0b.1
      · simpa [pos] using hb.2
    · exact absurd h1 hxnot
    · obtain ⟨k, hk⟩ := E.posV2 x h2
      have hkm := slotIco_mem.mp hk
      have hlo98 : 98 * (n / 100) ≤ E.posCore x :=
        le_trans (Nat.le_add_right _ _) hkm.1
      have h90 : 90 * (n / 100) ≤ 98 * (n / 100) := by omega
      constructor
      · simpa [pos] using le_trans h90 hlo98
      · simpa [pos] using hb.2
  have hEsub : E.coreCols ⊆ Finset.Icc 1 (22 * (n / 100)) :=
    E.coreCols_sub_Icc hqpos hV1width' hV2width' hcover
  have hcyc_eq_h3Dist_weaker : ∀ x y : ↥core,
      h3Dist (E.posCore x) (E.posCore y) =
        h3Dist (E.posCore y) (E.posCore x) := by
    intro x y
    unfold h3Dist
    omega
  have hEcoreCols_edges' : ∀ x y : ↥core, T.Adj x.val y.val →
      H3LeafAttach.cycGap (pos x) (pos y) ∈ E.coreCols := by
    intro x y hxy
    rw [hcycGap_h3Dist x y hxy]
    exact E.coreCols_edges (x := x) (y := y) hxy
  have hEcoreCols_unique' : ∀ x y x' y' : ↥core,
      T.Adj x.val y.val → T.Adj x'.val y'.val →
      H3LeafAttach.cycGap (pos x) (pos y) =
        H3LeafAttach.cycGap (pos x') (pos y') →
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
    intro x y x' y' hxy hxy' hdist
    have hdist' : h3Dist (E.posCore x) (E.posCore y) =
        h3Dist (E.posCore x') (E.posCore y') := by
      calc h3Dist (E.posCore x) (E.posCore y)
          = H3LeafAttach.cycGap (pos x) (pos y) :=
              (hcycGap_h3Dist x y hxy).symm
        _ = H3LeafAttach.cycGap (pos x') (pos y') := hdist
        _ = h3Dist (E.posCore x') (E.posCore y') := hcycGap_h3Dist x' y' hxy'
    exact E.coreCols_edge_unique (x := x) (y := y) (x' := x') (y' := y') hxy hxy' hdist'
  have hsumV1_ringel : ∑ v ∈ V1, (H3LeafAttach.twigLeaves T v).card =
      ∑ v ∈ V1, (RingelHubSplit.leafNbrs T v).card := by
    apply Finset.sum_congr rfl
    intro v _
    rw [h3B_twigLeaves_eq_ringel]
  have hV1gt5' : 5 * (n / 100) <
      ∑ v ∈ V1, (H3LeafAttach.twigLeaves T v).card := by
    rw [hsumV1_ringel]
    exact hV1gt5
  have hV1cases' :
      (V1.card = 1 ∧ ∑ v ∈ V1, (H3LeafAttach.twigLeaves T v).card <
        75 * (n / 100)) ∨
      (2 ≤ V1.card ∧ ∑ v ∈ V1, (H3LeafAttach.twigLeaves T v).card ≤
        10 * (n / 100)) := by
    rw [hsumV1_ringel]
    exact hV1cases
  have hHubsSub : hubs ⊆ core := by
    dsimp [hubs, core]
    exact h3Hub_subset_h3Core T hn2
  have hcard_split : V1.card + (hubs \ V1).card = hubs.card := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hV1subHubs
  let zV1 : Fin V1.card ≃ ↥V1 := E.z
  let wV2 : Fin (hubs \ V1).card ≃ ↥(hubs \ V1) := E.w
  let H := h3B_hubEnumData (hV1sub := hV1subHubs) zV1 wV2
    (H3LeafAttach.foldEquiv V1.card)
  let hubPos : Fin hubs.card → Fin (2 * n + 1) :=
    fun j => pos ⟨(H.e j).val, hHubsSub (H.e j).property⟩
  have hubPos_eq : ∀ j : Fin hubs.card,
      hubPos j = pos ⟨(H.e j).val, hHubsSub (H.e j).property⟩ := fun j => rfl
  have hslotV1 : ∀ (j : Fin hubs.card) (hj : j.val < V1.card),
      77 * (n / 100) +
          (H3LeafAttach.foldSlot V1.card ⟨j.val, hj⟩).val *
            (8 * h3Scale n) ≤ (hubPos j).val ∧
      (hubPos j).val <
        77 * (n / 100) +
          (H3LeafAttach.foldSlot V1.card ⟨j.val, hj⟩).val *
            (8 * h3Scale n) + 8 * h3Scale n := by
    intro j hj
    let i : Fin V1.card := H3LeafAttach.foldEquiv V1.card ⟨j.val, hj⟩
    have hhubval : (hubPos j).val =
        E.posCore ⟨(zV1 i).val, E.hV1sub (zV1 i).property⟩ := by
      dsimp only [hubPos, pos, zV1, i]
      rw [H.e_lt j hj]
    have hb := slotIco_mem.mp (E.pos_z i)
    have hfoldval := h3B_foldEquiv_val V1.card ⟨j.val, hj⟩
    dsimp only [i] at hb
    rw [hfoldval] at hb
    rw [hhubval]
    exact hb
  have hslotV2 : ∀ (j : Fin hubs.card), ¬ j.val < V1.card →
      98 * (n / 100) + (j.val - V1.card) * (8 * h3Scale n) ≤ (hubPos j).val ∧
      (hubPos j).val <
        98 * (n / 100) + (j.val - V1.card) * (8 * h3Scale n) + 8 * h3Scale n := by
    intro j hj
    have hjge : V1.card ≤ j.val := Nat.le_of_not_lt hj
    let kH : Fin (hubs \ V1).card := ⟨j.val - V1.card, by
      have hjlt := j.isLt
      have := hcard_split
      omega⟩
    have hjk : j.val = V1.card + kH.val := by dsimp [kH]; omega
    have hhubval : (hubPos j).val =
        E.posCore ⟨(E.w kH).val, E.hV2sub (E.w kH).property⟩ := by
      dsimp only [hubPos, pos]
      rw [H.e_ge j hj kH hjk]
    have hb := slotIco_mem.mp (E.pos_w kH)
    rw [hhubval]
    simpa [kH] using hb
  have hcoreCols_card : E.coreCols.card = core.card - 1 := E.coreCols_card
  have hcoreCols_edges' : ∀ x y : ↥core, T.Adj x.val y.val →
      H3LeafAttach.cycGap (pos x) (pos y) ∈ E.coreCols := hEcoreCols_edges'
  have hcoreCols_unique' : ∀ x y x' y' : ↥core,
      T.Adj x.val y.val → T.Adj x'.val y'.val →
      H3LeafAttach.cycGap (pos x) (pos y) =
        H3LeafAttach.cycGap (pos x') (pos y') →
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := hEcoreCols_unique'
  have hcoreCols_sub_n : E.coreCols ⊆ Finset.Icc 1 n := by
    intro x hx
    have hx' := hEsub hx
    rw [Finset.mem_Icc] at hx' ⊢
    have h100 : 100 * (n / 100) ≤ n := Nat.mul_div_le n 100
    constructor
    · exact hx'.1
    · have h22 : 22 * (n / 100) ≤ 100 * (n / 100) := by omega
      exact le_trans hx'.2 (le_trans h22 h100)
  have hcoreCols_unique_val : ∀ x y x' y' : ↥core,
      T.Adj x.val y.val → T.Adj x'.val y'.val →
      H3LeafAttach.cycGap (pos x) (pos y) =
        H3LeafAttach.cycGap (pos x') (pos y') →
      s(x.val, y.val) = s(x'.val, y'.val) := by
    intro x y x' y' hxy hxy' hdist
    rcases hEcoreCols_unique' x y x' y' hxy hxy' hdist with ⟨rfl, rfl⟩ | ⟨hx, hy⟩
    · rfl
    · rw [hx, hy]
      exact Sym2.eq_swap
  have hcore_compl : ∀ w : Fin (n + 1), w ∉ core ↔
      ∃ v ∈ hubs, w ∈ H3LeafAttach.twigLeaves T v := by
    intro w
    have hwset : w ∉ core ↔ w ∈ Finset.univ \ h3Core T := by
      dsimp [core]
      simp
    rw [hwset, outside_core_eq_biUnion_hub T hn2]
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, hwv⟩
      exact ⟨v, hv, by rw [h3B_twigLeaves_eq_h3LeafNbrs]; exact hwv⟩
    · rintro ⟨v, hv, hwv⟩
      exact ⟨v, hv, by rw [h3B_twigLeaves_eq_h3LeafNbrs] at hwv; exact hwv⟩
  have hhubsL4 : ∀ j : Fin hubs.card,
      h3Scale n ^ 4 ≤
        (H3LeafAttach.twigLeaves T (H.e j).val).card := by
    intro j
    have hvHub : (H.e j).val ∈ h3Hub T := by
      have := (H.e j).property
      simpa [hubs] using this
    have hS := (mem_h3Hub T (H.e j).val).mp hvHub
    rw [h3B_twigLeaves_eq_h3LeafNbrs]
    exact hS
  have hsum_hubs : ∑ v ∈ hubs, (H3LeafAttach.twigLeaves T v).card =
      n + 1 - core.card := by
    have hroot := outside_core_card_sum_hubs T hn2
    have hsum : ∑ v ∈ h3Hub T, (H3LeafAttach.twigLeaves T v).card =
        ∑ v ∈ h3Hub T, (h3LeafNbrs T v).card := by
      apply Finset.sum_congr rfl
      intro v _
      rw [h3B_twigLeaves_eq_h3LeafNbrs]
    simpa [hubs, core] using hsum.trans hroot
  have hpos_inj : Function.Injective pos := by
    intro x y h
    apply E.posCore_injective
    have hv := congrArg Fin.val h
    dsimp [pos] at hv
    exact hv
  let D : H3LeafAttach.HubSlotData n T :=
    { L := h3Scale n
      hL := hL
      hq := hq10
      core := core
      hubs := hubs
      V1 := V1
      hHubsSub := hHubsSub
      hV1Sub := hV1subHubs
      core_card_le := hcore_le
      hubEnum := H.e
      V1_iff := H.e_mem_iff
      pos := pos
      pos_inj := hpos_inj
      hubPos := hubPos
      hubPos_eq := hubPos_eq
      slot_V1 := hslotV1
      slot_V2 := hslotV2
      nonV1_core_pos := hnonV1_core_pos
      coreCols := E.coreCols
      coreCols_sub := hcoreCols_sub_n
      coreCols_card := hcoreCols_card
      coreCols_edges := hcoreCols_edges'
      coreCols_edge_unique := hcoreCols_unique_val
      core_compl_iff := hcore_compl
      hubs_L4 := hhubsL4
      sum_hub_leaves := hsum_hubs
      widthV1 := hV1width'
      widthV2 := by simpa [V2] using hV2width'
      V1_nonempty := hV1nonempty
      V1_gt5 := hV1gt5'
      V1_cases := hV1cases' }
  refine ⟨D, rfl, rfl, rfl⟩

theorem h3_bounded_case_pointwise {n : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hT : T.IsTree) (hn : 2 ^ 196 ≤ n) (hcase : h3CaseC T)
    (hsmall : ∀ w : Fin (n + 1), (h3LeafNbrs T w).card < 75 * (n / 100)) :
    ∃ emb : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T emb := by
  obtain ⟨D, -, -, -⟩ := h3HubSlotData_exists hn hT hcase hsmall
  obtain ⟨g, -, -, hgrainbow⟩ :=
    H3LeafAttach.bounded_hubs_leaf_attachment D
  refine ⟨g, ?_⟩
  intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hdiff
  exact hgrainbow u₁ v₁ u₂ v₂ hadj₁ hadj₂ hdiff

theorem h3_bounded_case :
    ∀ᶠ n in Filter.atTop, ∀ (T : SimpleGraph (Fin (n + 1))),
      T.IsTree → h3CaseC T →
      (∀ v : Fin (n + 1), (h3LeafNbrs T v).card < 75 * (n / 100)) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ 196, ?_⟩
  intro n hn T hT hcase hbound
  exact h3_bounded_case_pointwise hT hn hcase hbound

theorem h3_target_assembled_from_cases
    (large_hub_case : ∀ {n : ℕ} {T : SimpleGraph (Fin (n + 1))},
      T.IsTree → 2 ^ 196 ≤ n →
      (∃ v : Fin (n + 1),
        75 * (n / 100) ≤ (h3LeafNbrs T v).card) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g) :
    H3 := by
  unfold H3
  exact H3_assembly large_hub_case
    (fun {n} {T} hT hn hcase hbound =>
      h3_bounded_case_pointwise hT hn hcase hbound)

-- ===== END H3_bounded_assembly.lean =====

/-  Unconditional assembly (merged bounded-hubs section) -/

theorem h3_target_unconditional : H3 :=
  h3_target_from_large_and_bounded h3_bounded_case

theorem h3_target_unconditional_atTop :
    ∀ᶠ n in Filter.atTop, ∀ (T : SimpleGraph (Fin (n + 1))),
      T.IsTree → h3CaseC T →
        ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1), h3Rainbow n T g :=
  h3_target_from_large_and_bounded h3_bounded_case

end OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2

theorem OMA.solution : OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.H3 :=
  OMA.R_Arxiv_2001_02665_ringel_conjecture_large_R2.h3_target_unconditional

