import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib.Tactic

/-!
Split the large-union sparse-remainder core into three cases by the structure
of the remainder outside the maximum-degree-sum edge neighborhoods: an
independent remainder giving an explicit three-coloring with cross-capacity and
gap-product bounds, a bipartite remainder with edges giving a four-coloring and
pointwise remainder degree bounds, and a non-bipartite remainder with at least
five internal edges and order at least twenty-eight.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1

private lemma remainder_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (ht : G.CliqueFree 3) (huv : G.Adj u v)
    (hp : ∀ x y, ¬ G.Adj x y → 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V) :
    let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
    ∀ x ∈ R, (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < R.ncard := by
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  intro _ x hx
  change x ∈ R at hx
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    exact ht {u, v, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hzA, hzB⟩)
  let X := G.neighborSet x
  have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
  have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
  have ha : 2 * (X ∪ A).ncard < Fintype.card V := hp x u hxu
  have hb : 2 * (X ∪ B).ncard < Fintype.card V := hp x v hxv
  rw [← Set.ncard_sdiff_add_ncard X A (Set.toFinite X) (Set.toFinite A)] at ha
  rw [← Set.ncard_sdiff_add_ncard X B (Set.toFinite X) (Set.toFinite B)] at hb
  have hUnion : (X \ A) ∪ (X \ B) = X := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      by_cases hzA : z ∈ A
      · exact Or.inr ⟨hz, fun hzB => Set.disjoint_left.mp hd hzA hzB⟩
      · exact Or.inl ⟨hz, hzA⟩
  have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
    ext z
    simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
    tauto
  have hadd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
  rw [hUnion, hInter] at hadd
  have hsize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hd] at h
  change X.ncard + (X ∩ R).ncard < R.ncard
  omega

private lemma cross_cap {V : Type} [Fintype V] (G : SimpleGraph V)
    (z x : V) (S : Set V) (hS : Disjoint S (G.neighborSet z))
    (hpair : ∀ x y, ¬ G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V)
    (hx : ¬ G.Adj x z) :
    2 * (G.neighborSet x ∩ S).ncard + 2 * (G.neighborSet z).ncard < Fintype.card V := by
  have hc := hpair x z hx
  rw [← Set.ncard_sdiff_add_ncard (G.neighborSet x) (G.neighborSet z)
    (Set.toFinite _) (Set.toFinite _)] at hc
  have hm : (G.neighborSet x ∩ S).ncard ≤ (G.neighborSet x \ G.neighborSet z).ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨hy.1, fun hz => Set.disjoint_left.mp hS hy.2 hz⟩)
  omega

private lemma gap_product {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Set V) (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) (hST : Disjoint S T)
    (hcover : Fintype.card V ≤ 2 * (S.ncard + T.ncard))
    (hs : 2 * S.ncard < Fintype.card V)
    (m : ℕ) (hm : 2 * m < Fintype.card V)
    (hcap : ∀ x ∈ T, 2 * (G.neighborSet x ∩ S).ncard + 2 * m ≤ Fintype.card V)
    (hcut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (Fintype.card V : ℚ) / 2 ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) :
    2 * (Fintype.card V : ℚ)^2 <
      25 * ((Fintype.card V : ℚ) - 2 * S.ncard) * ((Fintype.card V : ℚ) - 2 * m) := by
  classical
  let A := S.toFinset
  let B := T.toFinset
  have hA : (#A : ℚ) = S.ncard := by simp [A, Set.ncard_eq_toFinset_card']
  have hB : (#B : ℚ) = T.ncard := by simp [B, Set.ncard_eq_toFinset_card']
  have hdis : Disjoint A B := by simpa [A, B] using hST
  let n : ℚ := Fintype.card V
  have hsQ : 2 * (S.ncard : ℚ) < n := by dsimp only [n]; exact_mod_cast hs
  have hmQ : 2 * (m : ℚ) < n := by dsimp only [n]; exact_mod_cast hm
  have hcovQ : n ≤ 2 * ((S.ncard : ℚ) + T.ncard) := by dsimp only [n]; exact_mod_cast hcover
  have hbQ : 0 < (#B : ℚ) := by linarith
  let t : ℚ := (n - 2 * (#A : ℚ)) / (2 * (#B : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht_eq : 2 * (#B : ℚ) * t = n - 2 * (#A : ℚ) := by
    dsimp only [t]
    field_simp [ne_of_gt hbQ]
  let w : V → ℚ := fun x => if x ∈ A then 1 else if x ∈ B then t else 0
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    dsimp only [w]
    split_ifs <;> constructor <;> linarith
  have hwa (x : V) (hx : x ∈ A) : w x = 1 := by simp [w, hx]
  have hwb (x : V) (hx : x ∈ B) : w x = t := by
    simp [w, hx, Finset.disjoint_left.mp hdis.symm hx]
  have hw_out (x : V) (hx : x ∉ A ∪ B) : w x = 0 := by
    simp only [Finset.mem_union, not_or] at hx
    simp [w, hx.1, hx.2]
  have hmass : n / 2 ≤ ∑ x, w x := by
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun x _ hx => hw_out x hx),
      Finset.sum_union hdis]
    rw [Finset.sum_congr rfl hwa, Finset.sum_congr rfl hwb]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  let f : V → V → ℚ := fun x y => if G.Adj x y then w x * w y else 0
  have hf_sym (x y : V) : f x y = f y x := by simp [f, G.adj_comm, mul_comm]
  have hf_out_l (x y : V) (hx : x ∉ A ∪ B) : f x y = 0 := by simp [f, hw_out x hx]
  have hf_out_r (x y : V) (hy : y ∉ A ∪ B) : f x y = 0 := by
    rw [hf_sym]
    exact hf_out_l y x hy
  have hfA : ∑ x ∈ A, ∑ y ∈ A, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := by
      by_cases hxy : x = y
      · simp [hxy]
      · exact hS (by simpa [A] using hx) (by simpa [A] using hy) hxy
    simp [f, hna]
  have hfB : ∑ x ∈ B, ∑ y ∈ B, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := by
      by_cases hxy : x = y
      · simp [hxy]
      · exact hT (by simpa [B] using hx) (by simpa [B] using hy) hxy
    simp [f, hna]
  have hfAB : (∑ x ∈ A, ∑ y ∈ B, f x y) = ∑ y ∈ B, ∑ x ∈ A, f y x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hf_sym x y
  have hcost : (∑ x, ∑ y, f x y) = 2 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by
    have hrestrict : (∑ x, ∑ y, f x y) = ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, f x y := by
      rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B))]
      · exact Finset.sum_congr rfl fun x _ =>
          (Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun y _ hy => hf_out_r x y hy)).symm
      · exact fun x _ hx => Finset.sum_eq_zero fun y _ => hf_out_l x y hx
    rw [hrestrict, Finset.sum_union hdis]
    simp_rw [Finset.sum_union hdis, Finset.sum_add_distrib]
    rw [hfA, hfB, hfAB]
    ring
  have hrow (x : V) (hx : x ∈ B) : (∑ y ∈ A, f x y) ≤ t * ((n - 2 * m) / 2) := by
    have hexact : (∑ y ∈ A, f x y) = t * (G.neighborSet x ∩ S).ncard := by
      have hfilter : A.filter (G.Adj x) = (G.neighborSet x ∩ S).toFinset := by
        ext y
        simp [A, SimpleGraph.mem_neighborSet, and_comm]
      calc
        (∑ y ∈ A, f x y) = ∑ y ∈ A, if G.Adj x y then t else 0 := by
          exact Finset.sum_congr rfl fun y hy => by simp [f, hwb x hx, hwa y hy]
        _ = ∑ _y ∈ A.filter (G.Adj x), t := by rw [Finset.sum_filter]
        _ = _ := by rw [hfilter]; simp [Set.ncard_eq_toFinset_card', mul_comm]
    have hdeg := hcap x (by simpa [B] using hx)
    have hdegQ : 2 * ((G.neighborSet x ∩ S).ncard : ℚ) + 2 * m ≤ n := by
      dsimp only [n]
      exact_mod_cast hdeg
    rw [hexact]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0
  have htotal : (∑ x ∈ B, ∑ y ∈ A, f x y) ≤ (#B : ℚ) * (t * ((n - 2 * m) / 2)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hrow)
  have hl := hcut w hw hmass
  change n^2 < 25 * (∑ x, ∑ y, f x y) at hl
  rw [hcost] at hl
  calc
    2 * n^2 < 100 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by linarith
    _ ≤ 100 * ((#B : ℚ) * (t * ((n - 2 * m) / 2))) := by gcongr
    _ = _ := by
      rw [← hA]
      calc
        _ = 25 * (2 * (#B : ℚ) * t) * (n - 2 * m) := by ring
        _ = _ := by rw [ht_eq]

private lemma split_nonpath {W : Type} {K : SimpleGraph W} {x u : W}
    (q : K.Walk x u) (hq : ¬ q.IsPath) :
    ∃ (z : W) (c : K.Walk z z) (q' : K.Walk x u),
      0 < c.length ∧ c.length + q'.length = q.length := by
  classical
  induction q with
  | nil => exact absurd SimpleGraph.Walk.IsPath.nil hq
  | @cons x y u h q1 ih =>
    by_cases hx : x ∈ q1.support
    · refine ⟨x, SimpleGraph.Walk.cons h (q1.takeUntil x hx), q1.dropUntil x hx, ?_, ?_⟩
      · simp
      · have hlen := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q1 hx)
        rw [SimpleGraph.Walk.length_append] at hlen
        simp only [SimpleGraph.Walk.length_cons]
        omega
    · have hq1 : ¬ q1.IsPath := fun hp => by
        apply hq
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨hx, hp.support_nodup⟩
      obtain ⟨z, c, q1', hpos, hlen⟩ := ih hq1
      refine ⟨z, c, SimpleGraph.Walk.cons h q1', hpos, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma exists_odd_cycle_of_odd_walk {W : Type} (K : SimpleGraph W) :
    ∀ n : ℕ, ∀ (u : W) (w : K.Walk u u), w.length = n → Odd n →
      ∃ (v : W) (p : K.Walk v v), p.IsCycle ∧ Odd p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u w hw hodd
    cases w with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hw
      subst hw
      exact absurd hodd (by decide)
    | @cons _ x _ h q =>
      simp only [SimpleGraph.Walk.length_cons] at hw
      have hq_even : Even q.length := by
        rcases (hw ▸ hodd) with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      by_cases hq : q.IsPath
      · refine ⟨u, SimpleGraph.Walk.cons h q, ?_, by rw [SimpleGraph.Walk.length_cons, hw]; exact hodd⟩
        have hnotmem : s(u, x) ∉ q.edges := by
          intro hm
          have h1 := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hm)
          rw [h1] at hq_even
          exact absurd hq_even (by decide)
        rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_cons]
        exact ⟨⟨hq.isTrail, hnotmem⟩, by simp, hq.support_nodup⟩
      · obtain ⟨z, c, q', hcpos, hlen⟩ := split_nonpath q hq
        by_cases hc : Odd c.length
        · have hclt : c.length < n := by omega
          exact ih c.length hclt z c rfl hc
        · have hceven : Even c.length := Nat.not_odd_iff_even.mp hc
          have hq'odd : Odd (SimpleGraph.Walk.cons h q').length := by
            simp only [SimpleGraph.Walk.length_cons]
            rcases hq_even with ⟨a, ha⟩
            rcases hceven with ⟨b, hb⟩
            exact ⟨a - b, by omega⟩
          have hq'lt : (SimpleGraph.Walk.cons h q').length < n := by
            simp only [SimpleGraph.Walk.length_cons]
            omega
          exact ih _ hq'lt u (SimpleGraph.Walk.cons h q') rfl hq'odd

private lemma five_edges_of_not_colorable2 {V : Type} [Fintype V]
    (G : SimpleGraph V) (R : Set V) (hTF : G.CliqueFree 3)
    (hnb : ¬ (G.induce R).Colorable 2) :
    5 ≤ (G.induce R).edgeSet.ncard := by
  classical
  let K := G.induce R
  have hKTF : K.CliqueFree 3 := by
    intro s hs
    refine hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩) ?_
    refine ⟨fun x hx y hy hxy => ?_, by simpa using hs.2⟩
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact hs.1 hx' hy' (fun h => hxy (congrArg Subtype.val h))
  have hodd : ∃ u : R, ∃ w : K.Walk u u, Odd w.length := by
    by_contra! hall
    have hev : ∀ u : R, ∀ w : K.Walk u u, Even w.length := fun u w =>
      Nat.not_odd_iff_even.mp (hall u w)
    exact hnb (SimpleGraph.two_colorable_iff_forall_loop_even.mpr hev)
  obtain ⟨u, w, hw⟩ := hodd
  obtain ⟨v, p, hp, hp_odd⟩ := exists_odd_cycle_of_odd_walk K w.length u w rfl hw
  have hne1 : p.length ≠ 1 := by
    intro h1
    cases p with
    | nil => simp at h1
    | @cons _ x _ h q =>
      simp only [SimpleGraph.Walk.length_cons] at h1
      have hq0 : q.length = 0 := by omega
      cases q with
      | nil => exact K.ne_of_adj h rfl
      | cons _ _ => simp at hq0
  have hne3 : p.length ≠ 3 := by
    intro h3
    cases p with
    | nil => simp at h3
    | @cons _ x _ h1 q1 =>
      cases q1 with
      | nil => simp at h3
      | @cons _ y _ h2 q2 =>
        cases q2 with
        | nil => simp at h3
        | @cons _ z _ h3' q3 =>
          simp only [SimpleGraph.Walk.length_cons] at h3
          have hq0 : q3.length = 0 := by omega
          cases q3 with
          | nil => exact not_adj_of_cliqueFree_three hKTF h1 h2 h3'.symm
          | cons _ _ => simp at hq0
  have hp5 : 5 ≤ p.length := by
    rcases hp_odd with ⟨m, hm⟩
    omega
  have hcard : 5 ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
    exact hp5
  have hsub : p.edges.toFinset ⊆ K.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_toFinset.mp he)
  have hle : p.edges.toFinset.card ≤ K.edgeSet.ncard := by
    have h1 : K.edgeSet.ncard = K.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    exact (Finset.card_le_card hsub).trans h1.symm.le
  exact hcard.trans hle

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    let q := fun m : ℕ => (n : ℚ) - 2 * m
    G.CliqueFree 3 → 16 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    13 * S.ncard < 9 * n → 200 * E S < 9 * n^2 → 2 * n < 3 * S.ncard →
    d u + d v + R.ncard = n → G.IsIndepSet R → (∀ x ∈ R, d x < R.ncard) →
    (∀ x ∈ R, 2 * (N x ∩ N u).ncard + 2 * d v < n ∧ 2 * (N x ∩ N v).ncard + 2 * d u < n) →
    (∀ x ∈ N u, 2 * (N x ∩ R).ncard + 2 * d v < n) →
    (∀ x ∈ N v, 2 * (N x ∩ R).ncard + 2 * d u < n) →
    2 * (n : ℚ)^2 < 25 * q (d u) * q (d v) →
    2 * (n : ℚ)^2 < 25 * q R.ncard * q (d u) →
    2 * (n : ℚ)^2 < 25 * q R.ncard * q (d v) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v a b c : V) (P : Set V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 16 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    13 * S.ncard < 9 * n → 200 * E S < 9 * n^2 →
    2 * n^2 + 75 * E R < 25 * R.ncard^2 → 2 * n < 3 * S.ncard → 675 * E R < 7 * n^2 →
    d u + d v + R.ncard = n → (∃ x ∈ R, ∃ y ∈ R, G.Adj x y) →
    P ⊆ R → G.IsIndepSet P → G.IsIndepSet (R \ P) →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n + 2 * ((N x ∩ R).ncard + (N y ∩ R).ncard) < 4 * R.ncard) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v a b c : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let S := N u ∪ N v
    let R := Set.univ \ S
    let T := N a ∪ N b ∪ N c
    G.CliqueFree 3 → 28 ≤ n → 3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    n * e ≤ 2 * (∑ x, d x ^ 2) →
    11240 * (∑ x, d x ^ 2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n^3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n-1-d x) * (n-2 * d x)) →
    (∀ x, 87 * n < 500 * d x) → (∃ x, 4 * d x ≤ n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 100 * (d x + d y) < 71 * n) →
    G.Adj u v → (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → n ≤ 2 * T.ncard →
    2 * T.ncard^2 < 25 * E T → 2 * S.ncard^2 < 25 * E S →
    (∃ x y z w, x ≠ z ∧ y ≠ w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x) →
    13 * S.ncard < 9 * n → 200 * E S < 9 * n^2 →
    2 * n^2 + 75 * E R < 25 * R.ncard^2 → 2 * n < 3 * S.ncard → 675 * E R < 7 * n^2 →
    d u + d v + R.ncard = n → 9 ≤ R.ncard → 5 ≤ E R → ¬ (G.induce R).Colorable 2 →
    (∀ x ∈ R, d x + (N x ∩ R).ncard < R.ncard) →
    (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → n + 2 * ((N x ∩ R).ncard + (N y ∩ R).ncard) < 4 * R.ncard) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n^2

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 V _ G _ u v a b c
  dsimp only
  intro hTF _hn heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl hdeg hmin hheavy
    huv hmax hab hac hbc hT hDT hDS hC4 _hhi hcap hEScap hERcap hSbig hERtiny F
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u
  let B := N v
  let S := A ∪ B
  let R := Set.univ \ S
  have hn16 : 16 ≤ n := by omega
  have hC4' := hC4 hn16
  have hdAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun z hzA hzB => ?_
    exact not_adj_of_cliqueFree_three hTF huv hzB hzA
  have hSnum : S.ncard = A.ncard + B.ncard := Set.ncard_union_eq hdAB
  have hpart : A.ncard + B.ncard + R.ncard = n := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hSnum] at h
    change R.ncard + (A.ncard + B.ncard) = n at h
    omega
  have hlocal := remainder_bound G u v hTF huv hpair
  have hinside (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
      n + 2 * ((N x ∩ R).ncard + (N y ∩ R).ncard) < 4 * R.ncard := by
    have hx' : (N x).ncard + (N x ∩ R).ncard < R.ncard := hlocal x hx
    have hy' : (N y).ncard + (N y ∩ R).ncard < R.ncard := hlocal y hy
    have he : n ≤ 2 * ((N x).ncard + (N y).ncard) := (hheavy x y hxy).1
    omega
  by_cases hRind : G.IsIndepSet R
  · have hiA : G.IsIndepSet A := fun x hx y hy _ hxy =>
      not_adj_of_cliqueFree_three hTF hx hxy hy
    have hiB : G.IsIndepSet B := fun x hx y hy _ hxy =>
      not_adj_of_cliqueFree_three hTF hx hxy hy
    have hdRA : Disjoint R A := Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inl hy)
    have hdRB : Disjoint R B := Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inr hy)
    have ha : 8 * A.ncard < 3 * n := hind A hiA
    have hb : 8 * B.ncard < 3 * n := hind B hiB
    have hr : 8 * R.ncard < 3 * n := hind R hRind
    have haCap (x : V) (hx : x ∈ R) : 2 * (N x ∩ A).ncard + 2 * B.ncard < n :=
      cross_cap G v x A hdAB hpair (fun h => hx.2 (Or.inr h.symm))
    have hbCap (x : V) (hx : x ∈ R) : 2 * (N x ∩ B).ncard + 2 * A.ncard < n :=
      cross_cap G u x B hdAB.symm hpair (fun h => hx.2 (Or.inl h.symm))
    have hRaCap (x : V) (hx : x ∈ A) : 2 * (N x ∩ R).ncard + 2 * B.ncard < n :=
      cross_cap G v x R hdRB hpair (fun h => Set.disjoint_left.mp hdAB hx h.symm)
    have hRbCap (x : V) (hx : x ∈ B) : 2 * (N x ∩ R).ncard + 2 * A.ncard < n :=
      cross_cap G u x R hdRA hpair (fun h => Set.disjoint_left.mp hdAB h.symm hx)
    have hABprod : 2 * (n : ℚ)^2 < 25 * ((n : ℚ) - 2 * A.ncard) * ((n : ℚ) - 2 * B.ncard) :=
      gap_product G A R hiA hRind hdRA.symm (by omega) (by omega) B.ncard (by omega)
        (fun x hx => le_of_lt (haCap x hx)) F
    have hARprod : 2 * (n : ℚ)^2 < 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * A.ncard) :=
      gap_product G R B hRind hiB hdRB (by omega) (by omega) A.ncard (by omega)
        (fun x hx => le_of_lt (hRbCap x hx)) F
    have hBRprod : 2 * (n : ℚ)^2 < 25 * ((n : ℚ) - 2 * R.ncard) * ((n : ℚ) - 2 * B.ncard) :=
      gap_product G R A hRind hiA hdRA (by omega) (by omega) B.ncard (by omega)
        (fun x hx => le_of_lt (hRaCap x hx)) F
    have hRdeg (x : V) (hx : x ∈ R) : (N x).ncard < R.ncard := by
      have hh := hlocal x hx
      change (N x).ncard + (N x ∩ R).ncard < R.ncard at hh
      omega
    exact h1 V G u v a b c hTF hn16 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl
      hdeg hmin hheavy huv hmax hab hac hbc hT hDT hDS hC4' hcap hEScap hSbig hpart hRind hRdeg
      (fun x hx => ⟨haCap x hx, hbCap x hx⟩) hRaCap hRbCap hABprod hARprod hBRprod F
  · by_cases hRbip : (G.induce R).Colorable 2
    · have hexR : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y := by
        by_contra! hno
        exact hRind (fun x hx y hy _ => hno x hx y hy)
      obtain ⟨col⟩ := hRbip
      let P : Set V := {x | ∃ h : x ∈ R, col ⟨x, h⟩ = 0}
      have hsub : P ⊆ R := fun _ ⟨h, _⟩ => h
      have hp : G.IsIndepSet P := by
        rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ _ hxy
        exact col.valid (show (G.induce R).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (hx0.trans hy0.symm)
      have hc (x : V) (hx : x ∈ R \ P) : col ⟨x, hx.1⟩ = 1 := by
        have hne : col ⟨x, hx.1⟩ ≠ 0 := fun h => hx.2 ⟨hx.1, h⟩
        have hval : (col ⟨x, hx.1⟩).val < 2 := (col ⟨x, hx.1⟩).isLt
        apply Fin.ext
        change (col ⟨x, hx.1⟩).val = 1
        have hnonzero : (col ⟨x, hx.1⟩).val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hq : G.IsIndepSet (R \ P) := by
        intro x hx y hy _ hxy
        exact col.valid (show (G.induce R).Adj ⟨x, hx.1⟩ ⟨y, hy.1⟩ from hxy)
          ((hc x hx).trans (hc y hy).symm)
      exact h2 V G u v a b c P hTF hn16 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl
        hdeg hmin hheavy huv hmax hab hac hbc hT hDT hDS hC4' hcap hEScap hERcap hSbig hERtiny
        hpart hexR hsub hp hq hlocal hinside F
    · have hER5 : 5 ≤ (G.induce R).edgeSet.ncard := five_edges_of_not_colorable2 G R hTF hRbip
      have hR3 : 3 * R.ncard + 1 ≤ n := by
        have hs' : 2 * n < 3 * (A.ncard + B.ncard) := hSnum ▸ hSbig
        omega
      have hR9 : 9 ≤ R.ncard := by
        by_contra! hRlt
        have h1' : 2 * (3 * R.ncard + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith only [hR3]
        have h2' : 2 * (3 * R.ncard + 1) ^ 2 + 75 * 5 ≤ 2 * n ^ 2 + 75 * (G.induce R).edgeSet.ncard := by
          linarith only [h1', hER5]
        have h3' : 2 * (3 * R.ncard + 1) ^ 2 + 375 < 25 * R.ncard ^ 2 := by
          linarith only [h2', hERcap]
        have hle8 : R.ncard ≤ 8 := by omega
        interval_cases hRval : R.ncard <;> linarith only [h3']
      have hn28 : 28 ≤ n := by omega
      exact h3 V G u v a b c hTF hn28 heLo heHi hmom hmom' hind hC5 hpair hquad hcub hcompl
        hdeg hmin hheavy huv hmax hab hac hbc hT hDT hDS hC4' hcap hEScap hERcap hSbig hERtiny
        hpart hR9 hER5 hRbip hlocal hinside F

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
