import OMAReductions.R_Erdos1178_erdos_1178_R2
import Mathlib

/-!
# One configuration type suffices for the edge increment

Write v = (r-2)e+3. Pack edge-disjoint e-edge configurations on at most v
vertices until the remainder avoids all such configurations. The induction
hypothesis bounds that remainder. Under avoidance of e+1 edges on v+r-2
vertices, blocks using fewer than v vertices are isolated. Their contribution
is at most e times the number of vertices (H1).

Each remaining block uses exactly v vertices and meets every outside edge
in at most one vertex. There are finitely many labeled templates on v vertices,
so it suffices to bound the number of edge-disjoint copies of one template
in an avoiding family (H2). The matching threshold lower bound uses the
previously verified alteration argument credited below.
-/

-- Credit: @William7743

section

namespace BESIncrement

open Finset

/-- A maximal family of edge-disjoint blocks leaves a configuration-free remainder.
Generalizes the maximal-packing argument in `pack_four`:
https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/Erdos1178.erdos_1178.R1.H3.R1.lean -/
theorem pack {n r e v : ℕ} (G : Finset (Finset (Fin n))) (_hu : G.IsUniform r)
    (he : 0 < e) :
    ∃ B : Finset (Finset (Finset (Fin n))), B.biUnion id ⊆ G ∧
      (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint ∧
      (∀ t ∈ B, t.card = e ∧ (t.biUnion id).card ≤ v) ∧
      ¬ (G \ B.biUnion id).ContainsSubgraph v e := by
  classical
  let C := G.powerset.filter (fun t => t.card = e ∧ (t.biUnion id).card ≤ v)
  let D := C.powerset.filter (fun B : Finset (Finset (Finset (Fin n))) =>
    (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint)
  have hEmpty : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨B, hB, hMax⟩ := exists_max_image D Finset.card ⟨∅, hEmpty⟩
  obtain ⟨hBC, hDisjoint⟩ := mem_filter.mp hB
  have hBlock {t} (ht : t ∈ B) : t ∈ C := mem_powerset.mp hBC ht
  have hSub : B.biUnion id ⊆ G := biUnion_subset.mpr
    (fun t ht => mem_powerset.mp (mem_filter.mp (hBlock ht)).1)
  refine ⟨B, hSub, hDisjoint, (fun t ht => (mem_filter.mp (hBlock ht)).2), ?_⟩
  rintro ⟨S, hS, hCount⟩
  obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq hCount
  have hRemainder {a} (ha : a ∈ T) : a ∈ G \ B.biUnion id :=
    (mem_filter.mp (hT ha)).1
  have hSep {b} (hb : b ∈ B) : Disjoint T b := by
    apply Finset.disjoint_left.mpr
    intro a ha hab
    exact (mem_sdiff.mp (hRemainder ha)).2 (mem_biUnion.mpr ⟨b, hb, hab⟩)
  have hNew : T ∉ B := by
    intro hTB
    have hNull : T = ∅ := disjoint_self.mp (hSep hTB)
    exact he.ne' (by simpa [hNull] using hCard.symm)
  have hTC : T ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      (mem_sdiff.mp (hRemainder ha)).1), hCard, ?_⟩
    have hSupport : T.biUnion id ⊆ S :=
      biUnion_subset.mpr (fun a ha => (mem_filter.mp (hT ha)).2)
    exact (card_le_card hSupport).trans_eq hS
  have hMore : insert T B ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hTC (mem_powerset.mp hBC)), ?_⟩
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
    exact ⟨hDisjoint, fun b hb _ => hSep hb⟩
  have hBound := hMax _ hMore
  rw [card_insert_of_notMem hNew] at hBound
  omega

end BESIncrement

end

section

namespace BESIncrement

theorem contains_mono_edges {n v e : ℕ} {G H : Finset (Finset (Fin n))}
    (h : G ⊆ H) : G.ContainsSubgraph v e → H.ContainsSubgraph v e := by
  classical
  rintro ⟨S, hS, he⟩
  refine ⟨S, hS, he.trans (Finset.card_le_card ?_)⟩
  intro a ha
  obtain ⟨haG, haS⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨h haG, haS⟩

private theorem ex_bound_pred {n r : ℕ} {G : Finset (Finset (Fin n))}
    {P : Finset (Finset (Fin n)) → Prop} (hu : G.IsUniform r) (hp : P G) :
    G.card ≤ Hypergraph.extremalNumber n r P := by
  classical
  unfold Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) (b := G) ?_
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hp⟩
  intro a ha
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu a ha⟩

theorem ex_bound {n r v e : ℕ} {G : Finset (Finset (Fin n))}
    (hu : G.IsUniform r) (hf : ¬ G.ContainsSubgraph v e) :
    G.card ≤ Hypergraph.configurationExtremalNumber n r v e :=
  ex_bound_pred (P := fun H => ¬ H.ContainsSubgraph v e) hu hf

theorem tight_thin {n r e v : ℕ} {G t : Finset (Finset (Fin n))}
    (hr : 3 ≤ r) (hn : v + (r - 2) ≤ n) (hu : G.IsUniform r)
    (hf : ¬ G.ContainsSubgraph (v + (r - 2)) (e + 1))
    (ht : t ⊆ G) (he : t.card = e) (hs : (t.biUnion id).card ≤ v)
    {a : Finset (Fin n)} (ha : a ∈ G) (hat : a ∉ t) :
    (a ∩ t.biUnion id).card ≤ 1 := by
  classical
  by_contra! hlarge
  have hUnion : (a ∪ t.biUnion id).card ≤ v + (r - 2) := by
    have h := Finset.card_union_add_card_inter a (t.biUnion id)
    have haCard := hu a ha
    omega
  obtain ⟨S, hS, _, hScard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (a ∪ t.biUnion id)) hUnion (by simpa using hn)
  apply hf
  refine ⟨S, hScard, ?_⟩
  have hInsert : insert a t ⊆ G.filter (· ⊆ S) := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.mem_filter.mpr ⟨ha, (Finset.subset_union_left).trans hS⟩
    · refine Finset.mem_filter.mpr ⟨ht hb, ?_⟩
      intro x hx
      exact hS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩))
  simpa [Finset.card_insert_of_notMem hat, he] using Finset.card_le_card hInsert

end BESIncrement

end

section

open scoped BigOperators

namespace BESIncrement

theorem block_template {n v : ℕ} (t : Finset (Finset (Fin n)))
    (ht : (t.biUnion id).card = v) :
    ∃ F : Finset (Finset (Fin v)), ∃ f : Fin v ↪ Fin n,
      t = F.image (fun a => a.map f) := by
  classical
  let e := (Finset.equivFinOfCardEq ht).symm
  let f : Fin v ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let pull (a : Finset (Fin n)) : Finset (Fin v) :=
    Finset.univ.filter (fun i => f i ∈ a)
  have hmap (a : Finset (Fin n)) (ha : a ∈ t) : (pull a).map f = a := by
    ext x
    simp only [Finset.mem_map, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hx' : x ∈ t.biUnion id := Finset.mem_biUnion.mpr ⟨a, ha, hx⟩
      let y : ↑(t.biUnion id) := ⟨x, hx'⟩
      have hfy : f (e.symm y) = x := by
        change (e (e.symm y)).val = x
        rw [e.apply_symm_apply]
      exact ⟨e.symm y, hfy ▸ hx, hfy⟩
  refine ⟨t.image pull, f, ?_⟩
  ext a
  simp only [Finset.mem_image]
  constructor
  · intro ha
    exact ⟨pull a, ⟨a, ha, rfl⟩, hmap a ha⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    rwa [hmap b hb]

theorem template_slice {n v : ℕ} (T : Finset (Finset (Finset (Fin n))))
    (ht : ∀ t ∈ T, (t.biUnion id).card = v) :
    ∃ U ⊆ T, ∃ F : Finset (Finset (Fin v)),
      (∀ t ∈ U, ∃ f : Fin v ↪ Fin n, t = F.image (fun a => a.map f)) ∧
        T.card ≤ Fintype.card (Finset (Finset (Fin v))) * U.card := by
  classical
  let template (t : Finset (Finset (Fin n))) : Finset (Finset (Fin v)) :=
    if h : t ∈ T then Classical.choose (block_template t (ht t h)) else ∅
  let fiber (F : Finset (Finset (Fin v))) := T.filter (fun t => template t = F)
  obtain ⟨F, _, hF⟩ := Finset.exists_max_image Finset.univ
    (fun F => (fiber F).card) ⟨∅, Finset.mem_univ _⟩
  refine ⟨fiber F, Finset.filter_subset _ _, F, ?_, ?_⟩
  · intro t ht'
    obtain ⟨hT, heq⟩ := Finset.mem_filter.mp ht'
    have hr := Classical.choose_spec (block_template t (ht t hT))
    rwa [show Classical.choose (block_template t (ht t hT)) = F by
      simpa [template, hT] using heq] at hr
  · calc
      T.card = ∑ G : Finset (Finset (Fin v)), (fiber G).card := by
        symm
        simpa [fiber] using
          Finset.sum_card_fiberwise_eq_card_filter T Finset.univ template
      _ ≤ ∑ _G : Finset (Finset (Fin v)), (fiber F).card :=
        Finset.sum_le_sum (fun G hG => hF G hG)
      _ = Fintype.card (Finset (Finset (Fin v))) * (fiber F).card := by simp

end BESIncrement

end

section

/-
The Brown–Erdős–Sós lower bound by random selection and deletion.
Adapted from @GWDx's accepted proof in the Open Math Agents project:
https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1178.erdos_1178.R1.H1.lean
The infimum comparison follows the R1 reduction by @sntntHb:
https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/Erdos1178.erdos_1178.R1.lean
Color the possible edges with `D` labels and keep those with label zero.
Finite double counting gives the average of the retained edge count minus
the number of forbidden configurations. Deleting one edge from each of
those configurations gives an admissible hypergraph.
-/

open Asymptotics Filter Finset
open scoped Classical

namespace BESIncrement

section Alteration

variable {ι : Type*} [DecidableEq ι]

/-- Removing one member of each forbidden set contained in a sample costs at most one element
per such set. -/
private theorem delete_forbidden (B : Finset (Finset ι)) (U : Finset ι)
    (hB : ∀ C ∈ B, C.Nonempty) : ∃ H : Finset ι,
    U.card - (B.filter (· ⊆ U)).card ≤ H.card ∧ ∀ C ∈ B, ¬ C ⊆ H := by
  let badU := B.filter (· ⊆ U)
  let doomed := badU.biUnion fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅
  refine ⟨U \ doomed, ?_, ?_⟩
  · have hdoomed : doomed.card ≤ badU.card := by
      simpa only [Nat.mul_one] using card_biUnion_le_card_mul badU
        (fun C ↦ if h : C ∈ B then {(hB C h).choose} else ∅) 1
        (fun C hC ↦ by simp [(mem_filter.mp hC).1])
    have hi : (U ∩ doomed).card ≤ doomed.card := card_le_card inter_subset_right
    have hs := card_sdiff_add_card_inter U doomed
    change U.card - badU.card ≤ (U \ doomed).card
    omega
  · intro C hC hsub
    have hbad : C ∈ badU := mem_filter.mpr ⟨hC, hsub.trans sdiff_subset⟩
    have hx : (hB C hC).choose ∈ doomed := mem_biUnion.mpr
      ⟨C, hbad, by simp [hC]⟩
    exact (mem_sdiff.mp (hsub (hB C hC).choose_spec)).2 hx

variable [Fintype ι]

/-- Prescribing the label on a set of coordinates leaves all other coordinates free. -/
private theorem card_labelings {D : ℕ} (z : Fin D) (C : Finset ι) :
    ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ (univ.filter fun i : ι ↦ f i = z)).card =
      D ^ (Fintype.card ι - C.card) := by
  have hpi : ((univ : Finset (ι → Fin D)).filter fun f ↦ C ⊆ (univ.filter fun i : ι ↦ f i = z)) =
      Fintype.piFinset (fun i : ι ↦ if i ∈ C then {z} else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      by_cases hi : i ∈ C
      · simpa [hi] using (mem_filter.mp (hf hi)).2
      · simp [hi]
    · intro hf i hi
      exact mem_filter.mpr ⟨mem_univ i, by simpa [hi] using hf i⟩
  rw [hpi, Fintype.card_piFinset]
  simp only [apply_ite, card_singleton, card_univ, Fintype.card_fin]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  have hn : (univ.filter fun i : ι ↦ i ∉ C) = Cᶜ := by ext i; simp
  rw [hn, card_compl]

private theorem sum_containment {D : ℕ} (hD : 0 < D) (z : Fin D) (C : Finset ι) :
    (∑ f : ι → Fin D, if C ⊆ (univ.filter fun i : ι ↦ f i = z) then (1 : ℝ) else 0) =
      (Fintype.card (ι → Fin D) : ℝ) / (D : ℝ) ^ C.card := by
  rw [sum_boole, card_labelings z C]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hD.ne'))).mpr
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ C)]

/-- A finite averaging form of the probabilistic deletion argument. -/
private theorem alteration (B : Finset (Finset ι)) {e D : ℕ}
    (he : 0 < e) (hD : 0 < D) (hB : ∀ C ∈ B, C.card = e) :
    ∃ H : Finset ι,
      (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e ≤ (H.card : ℝ) ∧
      ∀ C ∈ B, ¬ C ⊆ H := by
  let z : Fin D := ⟨0, hD⟩
  let A := Fintype.card (ι → Fin D)
  let bad (f : ι → Fin D) := B.filter (· ⊆ (univ.filter fun i : ι ↦ f i = z))
  have edgeSum : (∑ f : ι → Fin D, ((univ.filter fun i : ι ↦ f i = z).card : ℝ)) =
      (A : ℝ) * ((Fintype.card ι : ℝ) / D) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ i : ι, if ({i} : Finset ι) ⊆ (univ.filter fun i : ι ↦ f i = z) then (1 : ℝ) else 0 := by
        simp only [singleton_subset_iff, mem_filter, mem_univ, true_and, sum_boole]
      _ = ∑ i : ι, ∑ f : ι → Fin D, if ({i} : Finset ι) ⊆ (univ.filter fun i : ι ↦ f i = z) then (1 : ℝ) else 0 :=
        sum_comm
      _ = _ := by
        simp_rw [sum_containment hD]
        simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul, A]
        ring
  have badSum : (∑ f : ι → Fin D, ((bad f).card : ℝ)) =
      (A : ℝ) * ((B.card : ℝ) / (D : ℝ) ^ e) := by
    calc
      _ = ∑ f : ι → Fin D, ∑ C ∈ B, if C ⊆ (univ.filter fun i : ι ↦ f i = z) then (1 : ℝ) else 0 := by
        simp only [sum_boole, bad]
      _ = ∑ C ∈ B, ∑ f : ι → Fin D, if C ⊆ (univ.filter fun i : ι ↦ f i = z) then (1 : ℝ) else 0 := sum_comm
      _ = ∑ _C ∈ B, (A : ℝ) / (D : ℝ) ^ e :=
        sum_congr rfl fun C hC ↦ by rw [sum_containment hD, hB C hC]
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul]
        ring
  let avg : ℝ := (Fintype.card ι : ℝ) / D - (B.card : ℝ) / (D : ℝ) ^ e
  have total : (∑ f : ι → Fin D, (((univ.filter fun i : ι ↦ f i = z).card : ℝ) - ((bad f).card : ℝ))) =
      (A : ℝ) * avg := by rw [sum_sub_distrib, edgeSum, badSum, mul_sub]
  have exists_sample : ∃ f : ι → Fin D, avg ≤ ((univ.filter fun i : ι ↦ f i = z).card : ℝ) - ((bad f).card : ℝ) := by
    by_contra! hn
    have hne : (univ : Finset (ι → Fin D)).Nonempty := ⟨fun _ ↦ z, mem_univ _⟩
    have hlt : (∑ f : ι → Fin D, (((univ.filter fun i : ι ↦ f i = z).card : ℝ) - ((bad f).card : ℝ))) <
        ∑ _f : ι → Fin D, avg :=
      sum_lt_sum_of_nonempty hne (fun f _ ↦ hn f)
    rw [total, sum_const, card_univ, nsmul_eq_mul] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨f, hf⟩ := exists_sample
  have hne : ∀ C ∈ B, C.Nonempty := fun C hC ↦ card_pos.mp (by rwa [hB C hC])
  obtain ⟨H, hH, hfree⟩ := delete_forbidden B (univ.filter fun i : ι ↦ f i = z) hne
  refine ⟨H, hf.trans ?_, hfree⟩
  have hadd : (univ.filter fun i : ι ↦ f i = z).card ≤ H.card + (bad f).card := by
    change (univ.filter fun i : ι ↦ f i = z).card - (bad f).card ≤ H.card at hH
    omega
  have hre : ((univ.filter fun i : ι ↦ f i = z).card : ℝ) ≤ (H.card : ℝ) + ((bad f).card : ℝ) := by
    exact_mod_cast hadd
  linarith

end Alteration

/-- A uniform lower bound for the number of candidate edges once the ground set is large. -/
private theorem choose_lower {r n : ℕ} (hn : 2 * r ≤ n) :
    (n : ℝ) ^ r ≤ ((2 : ℝ) ^ r * r.factorial) * (n.choose r : ℝ) := by
  have hs : (n : ℝ) ≤ 2 * ((n + 1 - r : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n + 1 - r) by omega)
  have hf := (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
    (Nat.pow_le_choose (α := ℝ) r n)
  calc
    _ ≤ (2 * ((n + 1 - r : ℕ) : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hs _
    _ = 2 ^ r * ((n + 1 - r : ℕ) : ℝ) ^ r := mul_pow _ _ _
    _ ≤ 2 ^ r * ((n.choose r : ℝ) * r.factorial) := by gcongr
    _ = _ := by ring

/-- With a fixed scale factor in the label count, both terms in the alteration bound have
quadratic order. Choose the scale so that the bad configurations contribute at most half. -/
private theorem numerical_bound {r e n B M : ℕ}
    (hr : 2 ≤ r) (he : 2 ≤ e) (hn : 0 < n) (hnr : 2 * r ≤ n)
    {K : ℕ} (hB : B ≤ n ^ ((r - 2) * e + 2) * K)
    (hM : M = 2 * (2 ^ r * r.factorial) * (K + 1)) :
    (n : ℝ) ^ 2 / (2 * ((2 : ℝ) ^ r * r.factorial) * M) ≤
      (n.choose r : ℝ) / ↑(M * n ^ (r - 2)) -
        (B : ℝ) / (↑(M * n ^ (r - 2)) : ℝ) ^ e := by
  let A : ℝ := 2 ^ r * r.factorial
  have hA : 0 < A := by positivity
  have hm : (M : ℝ) = 2 * A * ((K : ℝ) + 1) := by
    rw [hM]
    push_cast
    rfl
  have hmpos : (0 : ℝ) < M := by rw [hm]; positivity
  have hmone : 1 ≤ (M : ℝ) := by
    have hmnat : 0 < M := by exact_mod_cast hmpos
    exact_mod_cast hmnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ r = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hchoose := choose_lower hnr
  change (n : ℝ) ^ r ≤ A * (n.choose r : ℝ) at hchoose
  rw [Nat.cast_mul, Nat.cast_pow]
  have hD : 0 < (M : ℝ) * (n : ℝ) ^ (r - 2) := by positivity
  have hedge : (n : ℝ) ^ 2 / (A * M) ≤
      (n.choose r : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) := by
    apply (div_le_div_iff₀ (mul_pos hA hmpos) hD).mpr
    calc
      _ = M * (n : ℝ) ^ r := by rw [hrpow]; ring
      _ ≤ M * (A * (n.choose r : ℝ)) := mul_le_mul_of_nonneg_left hchoose hmpos.le
      _ = _ := by ring
  have hbad : (B : ℝ) / ((M : ℝ) * (n : ℝ) ^ (r - 2)) ^ e ≤
      ((K : ℝ) / (M : ℝ) ^ e) * (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hD e)).mpr
    calc
      (B : ℝ) ≤ (n : ℝ) ^ ((r - 2) * e + 2) * K := by exact_mod_cast hB
      _ = _ := by
        rw [pow_add, pow_mul, mul_pow]
        field_simp
  have hsmall : (K : ℝ) / (M : ℝ) ^ e ≤ 1 / (2 * A * M) := by
    apply (div_le_div_iff₀ (pow_pos hmpos _) (by positivity)).mpr
    simp only [one_mul]
    have hkm : (K : ℝ) * (2 * A) ≤ M := by
      rw [hm]
      nlinarith only [hA]
    calc
      (K : ℝ) * (2 * A * M) = ((K : ℝ) * (2 * A)) * M := by ring
      _ ≤ (M : ℝ) * M := mul_le_mul_of_nonneg_right hkm hmpos.le
      _ = (M : ℝ) ^ 2 := (pow_two _).symm
      _ ≤ (M : ℝ) ^ e := pow_le_pow_right₀ hmone he
  have hbad' := hbad.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n : ℝ)))
  have hdbl : (n : ℝ) ^ 2 / (A * M) = 2 * ((n : ℝ) ^ 2 / (2 * A * M)) := by
    field_simp
  change (n : ℝ) ^ 2 / (2 * A * M) ≤ _
  rw [hdbl] at hedge
  rw [one_div, mul_comm ((2 * A * (M : ℝ))⁻¹), ← div_eq_mul_inv] at hbad'
  linarith only [hedge, hbad']

private theorem extremal_lower {r e v : ℕ}
    (hr : 3 ≤ r) (he : 3 ≤ e) (hv : v ≤ (r - 2) * e + 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ 2 ≤ Hypergraph.configurationExtremalNumber n r v e := by
  let w := (r - 2) * e + 2
  let K := (w.choose r).choose e
  let M := 2 * (2 ^ r * r.factorial) * (K + 1)
  let c : ℝ := 1 / (2 * ((2 : ℝ) ^ r * r.factorial) * M)
  have hm : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (max w (2 * r))] with n hn
  have hnw : w ≤ n := (le_max_left _ _).trans hn
  have hnr : 2 * r ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  let A := (univ : Finset (Fin n)).powersetCard r
  let inside (S : Finset (Fin n)) : Finset A := univ.filter fun a ↦ a.val ⊆ S
  let support := (univ : Finset (Fin n)).powersetCard w
  let bad := support.biUnion fun S ↦ (inside S).powersetCard e
  have hbad {F : Finset A} (hF : F ∈ bad) : F.card = e := by
    obtain ⟨S, _, hS⟩ := mem_biUnion.mp hF
    exact (mem_powersetCard.mp hS).2
  have hinside {S : Finset (Fin n)} (hS : S ∈ support) :
      (inside S).card ≤ w.choose r := by
    have hcard : S.card = w := (mem_powersetCard.mp hS).2
    rw [← hcard, ← card_powersetCard]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro a ha
    have haS : a.val ⊆ S := (mem_filter.mp (show a ∈ inside S from ha)).2
    exact mem_powersetCard.mpr ⟨haS, (mem_powersetCard.mp a.property).2⟩
  have hcount : bad.card ≤ n ^ w * K := by
    refine (card_biUnion_le_card_mul support (fun S ↦ (inside S).powersetCard e) K ?_).trans ?_
    · intro S hS
      rw [card_powersetCard]
      exact Nat.choose_le_choose e (hinside hS)
    · apply Nat.mul_le_mul_right
      simpa [support, card_powersetCard] using Nat.choose_le_pow n w
  let D := M * n ^ (r - 2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨H, hH, hfree⟩ := alteration bad (show 0 < e by omega) hD (fun _ ↦ hbad)
  have hCardA : Fintype.card A = n.choose r := by simp [A]
  rw [hCardA] at hH
  have hnum := numerical_bound (show 2 ≤ r by omega) (show 2 ≤ e by omega)
    hn0 hnr hcount (M := M) rfl
  have hsize : c * (n : ℝ) ^ 2 ≤ (H.card : ℝ) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, one_mul]
    exact hnum.trans hH
  let emb : A ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  let G := H.map emb
  have hG : ¬ G.ContainsSubgraph v e := by
    rintro ⟨S, hS, hSedges⟩
    obtain ⟨U, hSU, hU⟩ := exists_superset_card_eq (hS ▸ hv : S.card ≤ w)
      (by simpa using hnw)
    have hGedges : e ≤ (G.filter (· ⊆ U)).card :=
      hSedges.trans (card_le_card fun a ha ↦
        mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hSU⟩)
    have hHedges : e ≤ (H.filter fun a : A ↦ a.val ⊆ U).card := by
      simpa [G, filter_map, Function.comp_def, emb] using hGedges
    obtain ⟨F, hF, hFe⟩ := exists_subset_card_eq hHedges
    have hFin : F ∈ bad := mem_biUnion.mpr
      ⟨U, mem_powersetCard.mpr ⟨subset_univ U, hU⟩,
        mem_powersetCard.mpr ⟨fun a ha ↦ mem_filter.mpr ⟨mem_univ a, (mem_filter.mp (hF ha)).2⟩, hFe⟩⟩
    exact hfree F hFin (hF.trans (filter_subset _ _))
  have hle : G.card ≤ Hypergraph.configurationExtremalNumber n r v e := by
    unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup
    simp only [mem_filter, mem_powerset]
    exact ⟨fun a ha ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp ha
      exact x.property, hG⟩
  exact hsize.trans (by exact_mod_cast (show H.card ≤ _ from (card_map emb).symm ▸ hle))

private theorem not_littleO_below {r e v : ℕ} (hr : 3 ≤ r) (he : 3 ≤ e)
    (hv : v ≤ (r - 2) * e + 2) :
    ¬ (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  intro ho
  obtain ⟨c, hc, hlower⟩ := extremal_lower hr he hv
  have hupper := Asymptotics.isLittleO_iff.mp ho (c := c / 2) (by positivity)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hlower, hupper, eventually_ge_atTop 1] with n hn hn' hn0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn'
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hn, hn', mul_pos hc (sq_pos_of_pos hnpos)]
  exact (eventually_atTop.mp hfalse).elim fun n hn ↦ hn n le_rfl

/-- A finite threshold belongs to the set over which its infimum is taken. -/
lemma threshold_attained {r e v : ℕ}
    (h : Hypergraph.sparseConfigurationThreshold r e = (v : ℕ∞)) :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  let P (w : ℕ) := (fun n ↦ (Hypergraph.configurationExtremalNumber n r w e : ℝ))
    =o[atTop] (fun n ↦ (n : ℝ) ^ 2)
  let S : Set ℕ∞ := {x | ∃ w : ℕ, P w ∧ (w : ℕ∞) = x}
  have hs : Hypergraph.sparseConfigurationThreshold r e = sInf S := by
    unfold Hypergraph.sparseConfigurationThreshold
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨w, hw, rfl⟩
      exact iInf₂_le (f := fun (w : ℕ) (_ : P w) => (w : ℕ∞)) w hw
    · exact le_iInf₂ fun w hw ↦ sInf_le ⟨w, hw, rfl⟩
  have hn : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, sInf_empty] at hs
    exact ENat.natCast_ne_top v (h.symm.trans hs)
  have hm : (v : ℕ∞) ∈ S := (hs.symm.trans h) ▸ csInf_mem hn
  obtain ⟨w, hw, heq⟩ := hm
  have hwv : w = v := by exact_mod_cast heq
  simpa [hwv] using hw

/-- The quadratic lower bound identifies the threshold once the upper bound holds. -/
lemma threshold_of_upper {r e : ℕ} (hr : 3 ≤ r) (he : 3 ≤ e)
    (hu : (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)) :
    Hypergraph.sparseConfigurationThreshold r e = ((r - 2) * e + 3 : ℕ) := by
  unfold Hypergraph.sparseConfigurationThreshold
  apply le_antisymm
  · exact iInf₂_le (f := fun (w : ℕ) (_ : (fun n ↦
      (Hypergraph.configurationExtremalNumber n r w e : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ 2)) => (w : ℕ∞)) ((r - 2) * e + 3) hu
  · refine le_iInf₂ fun w hw ↦ ?_
    exact_mod_cast (show (r - 2) * e + 3 ≤ w by
      by_contra! hlt
      exact not_littleO_below hr he (by omega) hw)

end BESIncrement

end

section

open Asymptotics Filter Finset BESIncrement

namespace OMA.R_Erdos1178_erdos_1178_R2_H2_R1

/-- Blocks using fewer than the critical number of vertices account for only linearly many edges. -/
def H1 : Prop :=
  ∀ r e n : ℕ, 3 ≤ r → 3 ≤ e →
    let v := (r-2)*e+3
    v+(r-2) ≤ n → ∀ G : Finset (Finset (Fin n)), G.IsUniform r →
    ¬ G.ContainsSubgraph (v+(r-2)) (e+1) →
    ∀ B : Finset (Finset (Finset (Fin n))), (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint →
    B.biUnion id ⊆ G → (∀ t ∈ B, t.card=e ∧ (t.biUnion id).card < v) →
    (B.biUnion id).card ≤ e*n

/-- It suffices to bound the number of copies of one fixed configuration. Each copy
uses exactly the critical vertex count, and every outside edge meets it in at most one vertex. -/
def H2 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 3 ≤ e →
    let v := (r-2)*e+3
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ)^2) →
    ∀ F : Finset (Finset (Fin v)), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ B : Finset (Finset (Finset (Fin n))),
        let G := B.biUnion id
        G.IsUniform r → ¬ G.ContainsSubgraph (v+(r-2)) (e+1) →
        (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint →
        (∀ t ∈ B, t.card=e ∧ (t.biUnion id).card=v ∧
          ∃ f : Fin v ↪ Fin n, t=F.image (fun a => a.map f)) →
        (∀ t ∈ B, ∀ a ∈ G, a ∉ t → (a ∩ t.biUnion id).card ≤ 1) →
        (B.card : ℝ) ≤ ε*(n : ℝ)^2

theorem union_subset_of_blocks {V : Type*} [DecidableEq V]
    {U T : Finset (Finset V)} (h : U ⊆ T) : U.biUnion id ⊆ T.biUnion id := by
  intro a ha
  obtain ⟨t, ht, hat⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨t,h ht,hat⟩

private theorem union_card_of_blocks {V : Type*} [DecidableEq V]
    {T : Finset (Finset V)} {e : ℕ} (hd : (T : Set (Finset V)).Pairwise Disjoint)
    (hc : ∀ t ∈ T, t.card=e) : (T.biUnion id).card = e*T.card := by
  calc
    (T.biUnion id).card = ∑ t ∈ T, t.card := card_biUnion hd
    _ = ∑ _t ∈ T, e := Finset.sum_congr rfl hc
    _ = _ := by simp [mul_comm]

-- The extremal supremum argument adapts linear_bound in
-- https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/Erdos1178.erdos_1178.R1.H3.R1.lean
private theorem upper (small : H1) (packed : H2) (r e : ℕ) (hr : 3≤r) (he : 3≤e)
    (prev : (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ)^2)) :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r (((r-2)*e+3)+(r-2)) (e+1) : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ)^2) := by
  classical
  let v := (r-2)*e+3
  let C := Fintype.card (Finset (Finset (Fin v)))
  let K := e*C
  have hK : (0 : ℝ) < K := by
    have hc : 0 < C := Fintype.card_pos
    exact_mod_cast Nat.mul_pos (show 0 < e by omega) hc
  rw [isLittleO_iff]
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((e : ℝ)/δ)
  have hprev := isLittleO_iff.mp prev (c := δ) hδ
  have hpack := Filter.eventually_all.2 (fun F => packed r e hr he prev F (δ/K) (div_pos hδ hK))
  filter_upwards [hprev,hpack,eventually_ge_atTop (v+(r-2)),eventually_ge_atTop N] with n hrem hp hn hnN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hrem ⊢
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply (Nat.cast_le.mpr (Finset.sup_le fun G hG => Nat.le_floor ?_)).trans (Nat.floor_le (by positivity))
  simp only [mem_filter] at hG
  obtain ⟨hadm,hfree⟩ := hG
  have hu : G.IsUniform r := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  obtain ⟨B,hBG,hd,hb,hrest⟩ := BESIncrement.pack (v := v) G hu (by omega : 0 < e)
  let S := B.filter (fun t => (t.biUnion id).card < v)
  let T := B.filter (fun t => (t.biUnion id).card = v)
  have hSB : S ⊆ B := filter_subset _ _
  have hTB : T ⊆ B := filter_subset _ _
  have hTS (t) (ht : t ∈ T) : (t.biUnion id).card=v := (mem_filter.mp ht).2
  have hsubS := (union_subset_of_blocks hSB).trans hBG
  have hsmall := small r e n hr he hn G hu hfree S (hd.mono hSB) hsubS
    (fun t ht => ⟨(hb t (hSB ht)).1,(mem_filter.mp ht).2⟩)
  obtain ⟨U,hUT,F,htype,hcount⟩ := template_slice T hTS
  have hUB := hUT.trans hTB
  have hUG := (union_subset_of_blocks hUB).trans hBG
  have huB := hp F U (fun a ha => hu a (hUG ha))
    (fun hc => hfree (contains_mono_edges hUG hc)) (hd.mono hUB)
    (fun t ht => ⟨(hb t (hUB ht)).1,hTS t (hUT ht),htype t ht⟩)
    (by
      intro t ht a ha hat
      have htG : t ⊆ G := fun x hx => hBG (mem_biUnion.mpr ⟨t,hUB ht,hx⟩)
      exact tight_thin hr hn hu hfree htG (hb t (hUB ht)).1 (hb t (hUB ht)).2 (hUG ha) hat)
  have hTcard := union_card_of_blocks (hd.mono hTB) (fun t ht => (hb t (hTB ht)).1)
  have hTle : (T.biUnion id).card ≤ K*U.card := by
    rw [hTcard]
    simpa only [K,Nat.mul_assoc] using Nat.mul_le_mul_left e hcount
  have htReal : ((T.biUnion id).card : ℝ) ≤ δ*(n:ℝ)^2 := by
    calc
      _ ≤ (K : ℝ)*(U.card : ℝ) := by exact_mod_cast hTle
      _ ≤ (K : ℝ)*((δ/K)*(n:ℝ)^2) := mul_le_mul_of_nonneg_left huB hK.le
      _ = _ := by field_simp [ne_of_gt hK]
  have hsize : (e : ℝ) ≤ δ*n := by
    have h := hN.trans (show (N : ℝ) ≤ n by exact_mod_cast hnN)
    simpa [mul_comm] using (div_le_iff₀ hδ).mp h
  have hsReal : ((S.biUnion id).card : ℝ) ≤ δ*(n:ℝ)^2 := by
    calc
      _ ≤ (e : ℝ)*n := by exact_mod_cast hsmall
      _ ≤ (δ*n)*n := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := by ring
  let R := G \ B.biUnion id
  have hRsub : R ⊆ G := sdiff_subset
  have hR := ex_bound (fun a ha => hu a (hRsub ha) : R.IsUniform r) hrest
  have hRreal : (R.card : ℝ) ≤ δ*(n:ℝ)^2 :=
    (show (R.card : ℝ) ≤ (Hypergraph.configurationExtremalNumber n r v e : ℝ) by exact_mod_cast hR).trans hrem
  have hsplit : B.biUnion id ⊆ S.biUnion id ∪ T.biUnion id := by
    intro a ha
    obtain ⟨t,ht,hat⟩ := mem_biUnion.mp ha
    rcases lt_or_eq_of_le (hb t ht).2 with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩,hat⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩,hat⟩)
  have hp0 := (card_le_card hsplit).trans (card_union_le _ _)
  have hp1 : R.card+(B.biUnion id).card=G.card := card_sdiff_add_card_eq_card hBG
  have hp2 : G.card ≤ R.card+(S.biUnion id).card+(T.biUnion id).card := by omega
  have hx : (G.card : ℝ) ≤ (R.card : ℝ)+((S.biUnion id).card : ℝ)+((T.biUnion id).card : ℝ) := by exact_mod_cast hp2
  dsimp [δ] at htReal hsReal hRreal
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R2.H2 := by
  intro h₁ h₂ r e hr he hprev
  apply threshold_of_upper hr (by omega : 3 ≤ e+1)
  have heq : (r-2)*(e+1)+3=((r-2)*e+3)+(r-2) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [heq]
  exact upper h₁ h₂ r e hr he (threshold_attained hprev)

/-- Conversely the edge-increment assertion gives exactly the required fixed-template
density estimate, since all of the packed edges belong to an avoiding hypergraph. -/
theorem packed_of_increment (hstep : OMA.R_Erdos1178_erdos_1178_R2.H2) : H2 := by
  intro r e hr he
  dsimp only
  intro hprev F ε hε
  have hold := threshold_of_upper hr he hprev
  have hnext := threshold_attained (hstep r e hr he hold)
  have heq : (r-2)*(e+1)+3=((r-2)*e+3)+(r-2) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [heq] at hnext
  filter_upwards [isLittleO_iff.mp hnext (c := ε) hε] with n hn
  intro B
  intro hu hfree hd hblocks _
  have hcard := union_card_of_blocks hd (fun t ht => (hblocks t ht).1)
  have hcount : B.card ≤ (B.biUnion id).card := by
    rw [hcard]
    simpa using Nat.mul_le_mul_right B.card (show 1 ≤ e by omega)
  have hb := hcount.trans (ex_bound hu hfree)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn
  exact (show (B.card : ℝ) ≤ (Hypergraph.configurationExtremalNumber n r
    (((r-2)*e+3)+(r-2)) (e+1) : ℝ) by exact_mod_cast hb).trans hn

end OMA.R_Erdos1178_erdos_1178_R2_H2_R1

end
