import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R8

-- Reduction aist-loebl-komlos-sos-conjecture.R8.H2.R1 of step aist-loebl-komlos-sos-conjecture.R8.H2
-- Genuine 3-hypothesis reduction of the Odd-k Loebl-Komlos-Sos conjecture.

/-
Genuine 3-hypothesis reduction of the Odd-k Loebl-Komlos-Sos conjecture (`R8.H2`).

We prove unconditionally (0 sorry) six structural and extremal theorems:
1. Connected-component averaging reduction (`ConnReduce.lks_reduce_connected`), eliminating all
   disconnected host graphs while preserving `Odd k` and the half-degree-threshold condition
   (adapted from merged `reductions/aist-loebl-komlos-sos-conjecture.R1.lean`).
2. Full Piguet-Stein (2008, arXiv:0712.3382) diameter <= 5 theorem (`DiameterFive.Axis.embed`)
   combined with `diam_le_edges` (`T.diam <= k`), completely discharging all trees of diameter
   at most 5 and all odd `k in {1, 3, 5}`, forcing `7 <= k` (`Odd k`) and `not (T.diam <= 5)`
   (reused from merged `proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean`).
3. Full near-spanning and 2-spare elimination (`Cut.two_spare`), discharging all `n <= k + 3`
   and forcing `k + 4 <= n`
   (reused from merged `reductions/aist-loebl-komlos-sos-conjecture.R2.H2.R1.lean`).
4. Full Erdos-Sos conjecture (`ErdosSos.erdos_sos`: `(k - 1) * n < sum deg -> Nonempty (T.Copy G)`),
   formalized via the Riordan-Scott (arXiv:2609.15893, Theorem 7) jumping-edge permutation-involution
   method in pure `Nat` arithmetic, unconditionally forcing `sum v, G.degree v <= (k - 1) * n`.
5. Sharp `(S, S^c)` handshaking internal-edge lower bound (`internal_S_deg_ge_n`), unconditionally
   forcing `n <= sum u in S, (G.neighborFinset u cap S).card` (ruling out all independent-S graphs).
6. Greedy `k`-core / `(k - 1)`-degeneracy elimination (`k_minus_one_degenerate`), unconditionally
   forcing every nonempty `U : Finset (Fin n)` to contain a vertex of internal degree `< k`.

The remaining connected `(k - 1)`-degenerate low-average-degree `Odd k >= 7`, `k + 4 <= n`,
`diam(T) >= 6` core splits orthogonally into three pairwise-disjoint, strictly-implied regimes:
* H1: exact Loebl line `n = 2 * k` (Zhao regime);
* H2: strict dense interior `k + 4 <= n < 2 * k`;
* H3: open sparse core `2 * k < n`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/aist-loebl-komlos-sos-conjecture.R1.lean (credit: @Jakeybakeypants)
namespace ConnReduce
open SimpleGraph
lemma lks_reduce_connected {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (_hm : 1 ≤ m) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_le : n ≤ 2 * S.card := by convert hS
  have hsum_univ :
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ G.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  have hsum_S :
      ∑ c : G.ConnectedComponent,
        (S.filter fun v : Fin n => G.connectedComponentMk v = c).card = S.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter S Finset.univ G.connectedComponentMk
    simpa using h1
  have hex_c : ∃ c : G.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card ≤
        2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
    by_contra hno
    push Not at hno
    have hlt_sum :
        ∑ c : G.ConnectedComponent,
          2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card <
        ∑ c : G.ConnectedComponent,
          (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
      have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum_S, hsum_univ] at hlt_sum
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let m : ℕ := Fintype.card c₀.supp
  let e : c₀.supp ≃ Fin m := Fintype.equivFin c₀.supp
  let G' : SimpleGraph (Fin m) := c₀.toSimpleGraph.comap e.symm
  have hm1 : 1 ≤ m := by
    obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let heIso : c₀.toSimpleGraph ≃g G' :=
    ⟨e, fun {u v} => by simp [G', Equiv.symm_apply_apply]⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hconn' : G'.Connected := by
    refine Connected.mk fun x y => ?_
    have hreach := c₀.connected_toSimpleGraph (e.symm x) (e.symm y)
    let hhom : c₀.toSimpleGraph →g G' :=
      ⟨e, fun {u v} h => by simpa [G', Equiv.symm_apply_apply] using h⟩
    have hmapped := hreach.map hhom
    dsimp only [hhom] at hmapped
    change G'.Reachable (e (e.symm x)) (e (e.symm y)) at hmapped
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hmapped
  have hdeg_supp : ∀ v : c₀.supp, c₀.toSimpleGraph.degree v = G.degree v.1 := by
    intro v
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hvc : G.connectedComponentMk v.1 = c₀ := (ConnectedComponent.mem_supp_iff _ _).mp v.2
        rw [← hvc]
        exact (ConnectedComponent.sound hw.reachable).symm
      refine ⟨⟨w, hwc⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw
  have hdeg' : ∀ u : Fin m, G'.degree u = G.degree (e.symm u).1 := by
    intro u
    have h1 : G'.degree u = c₀.toSimpleGraph.degree (e.symm u) := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [mem_neighborFinset]
        simpa [G', Equiv.symm_apply_apply] using hw
    rw [h1, hdeg_supp]
  have hm_card :
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩,
      fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
      fun v => rfl, fun v => rfl⟩
  have hS'_card :
      (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card =
        (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu
      have hku : k ≤ G.degree (e.symm u).1 := by
        rw [← hdeg']
        exact (Finset.mem_filter.mp hu).2
      have hcu : G.connectedComponentMk (e.symm u).1 = c₀ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (e.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hcu⟩
    · intro a _ b _ hab
      exact e.symm.injective (Subtype.ext hab)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvc⟩
      have hv_deg : k ≤ G.degree v := (Finset.mem_filter.mp hvS).2
      have hv_supp : v ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hvc
      refine ⟨e ⟨v, hv_supp⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg', e.symm_apply_apply]
      exact hv_deg
  have hS' : m ≤ 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by
    calc
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hm_card
      _ ≤ 2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hc₀
      _ = 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by rw [hS'_card]
  have hcopy : Copy G' G :=
    (c₀.toSimpleGraph_hom.toCopy Subtype.val_injective).comp heIso.symm.toCopy
  exact ⟨m, hm1, G', inferInstance, hconn', hS', ⟨hcopy⟩⟩
end ConnReduce

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean (credit: @longvvy)
namespace DiameterFive

open SimpleGraph Finset

section Host

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def into (s : Finset (Fin n)) (x : Fin n) : ℕ := (s.filter (G.Adj x)).card

lemma transpose (s t : Finset (Fin n)) :
    ∑ x ∈ s, into G t x = ∑ y ∈ t, into G s y := by
  simp only [into, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · simp [h, mt Adj.symm h]

lemma splitDegree (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    into G (s.filter P) x + into G (s.filter fun y => ¬ P y) x = into G s x := by
  unfold into
  rw [filter_comm P, filter_comm (fun y => ¬ P y)]
  exact card_filter_add_card_filter_not ..

lemma into_univ (x : Fin n) : into G univ x = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext; simp)

lemma into_mono {s t : Finset (Fin n)} (h : s ⊆ t) (x : Fin n) :
    into G s x ≤ into G t x := card_le_card (filter_subset_filter _ h)

lemma into_pos {s : Finset (Fin n)} {x : Fin n} (h : 0 < into G s x) :
    ∃ y ∈ s, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp h
  exact ⟨y, mem_filter.mp hy⟩

/- Either both ends are large, with a quarter and a half of k large
neighbors respectively, or the first end can also use small neighbors
that themselves have at least half of k large neighbors. -/
set_option maxHeartbeats 800000 in
lemma hostEdge (hk : 0 < k) (hn : 0 < n) (L : Finset (Fin n))
    (hsize : n ≤ 2 * L.card) (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) :
    (∃ u ∈ L, ∃ v ∈ L, G.Adj u v ∧ k ≤ 4 * into G L u ∧ k ≤ 2 * into G L v) ∨
    (∃ (R : Finset (Fin n)), L ⊆ R ∧ (∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x) ∧
      ∃ u ∈ L, ∃ v ∈ R, v ∉ L ∧ G.Adj u v ∧ k ≤ 2 * into G R u) := by
  classical
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  let S := univ.filter fun x : Fin n => x ∉ L
  let P := fun x => k ≤ 2 * into G L x
  let B := L.filter P
  let C := S.filter P
  let D := S.filter fun x => ¬ P x
  let R := L ∪ C
  have rprop : ∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x := by
    intro x hx hx'
    exact (mem_filter.mp ((mem_union.mp hx).resolve_left hx')).2
  have split (x : Fin n) : into G L x + into G C x + into G D x = G.degree x := by
    rw [add_assoc, show into G C x + into G D x = into G S x from splitDegree G S P x]
    have e := splitDegree G univ (fun y => y ∈ L) x
    rw [show univ.filter (fun y => y ∈ L) = L by ext; simp, into_univ] at e
    exact e
  have plus (x : Fin n) : into G R x = into G L x + into G C x := by
    have hd : Disjoint L C := disjoint_left.mpr fun y hy hc =>
      (mem_filter.mp (mem_filter.mp hc).1).2 hy
    unfold into R
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]
  have bounds (x : Fin n) (hx : x ∈ L) :
      (0 < into G B x → 4 * into G L x < k) ∧
      (0 < into G C x → 2 * (into G L x + into G C x) < k) := by
    constructor
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      obtain ⟨yl, yp⟩ := mem_filter.mp hy
      exact lt_of_not_ge fun he => h₁ ⟨x, hx, y, yl, xy, he, yp⟩
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      rw [← plus]
      exact lt_of_not_ge fun he => h₂ ⟨R, subset_union_left, rprop, x, hx, y,
        mem_union_right _ hy, (mem_filter.mp (mem_filter.mp hy).1).2, xy, he⟩
  -- A vertex outside B sends strictly more than k plus its B-degree
  -- to the small class, counting edges to D twice and edges to C once.
  have localBound (x : Fin n) (hx : x ∈ L) :
      k + into G B x ≤ 2 * into G D x + into G C x + (if P x then into G L x else 0) ∧
      (¬ P x → k + into G B x < 2 * into G D x + into G C x) := by
    have hd := (hl x).mp hx
    have hs := split x
    obtain ⟨hb, hc⟩ := bounds x hx
    have hm : into G B x ≤ into G L x := into_mono G (filter_subset ..) x
    by_cases hp : P x
    · rw [if_pos hp]
      refine ⟨?_, fun hnp => False.elim (hnp hp)⟩
      unfold P at hp
      omega
    · rw [if_neg hp]
      unfold P at hp
      constructor <;> omega
  have witness : ∃ x ∈ L, ¬ P x := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by omega)
    by_cases hp : P x
    · have he : 0 < into G L x := by unfold P at hp; omega
      obtain ⟨y, hy, xy⟩ := into_pos G he
      refine ⟨y, hy, fun hyp => h₁ ⟨y, hy, x, hx, xy.symm, ?_, hp⟩⟩
      unfold P at hyp
      omega
    · exact ⟨x, hx, hp⟩
  have strict :
      ∑ x ∈ L, (k + into G B x) <
      ∑ x ∈ L, (2 * into G D x + into G C x + if P x then into G L x else 0) := by
    refine sum_lt_sum (fun x hx => (localBound x hx).1) ?_
    obtain ⟨x, hx, hp⟩ := witness
    exact ⟨x, hx, by rw [if_neg hp, add_zero]; exact (localBound x hx).2 hp⟩
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← sum_filter, transpose G L B, transpose G L D, transpose G L C] at strict
  change L.card * k + ∑ x ∈ B, into G L x <
    2 * (∑ x ∈ D, into G L x) + (∑ x ∈ C, into G L x) + ∑ x ∈ B, into G L x at strict
  have dBound : 2 * (∑ x ∈ D, into G L x) ≤ D.card * k := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => le_of_not_ge (show ¬ k ≤ 2 * into G L x from (mem_filter.mp hx).2)
  have cBound : (∑ x ∈ C, into G L x) ≤ C.card * k := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have low : ¬ k ≤ G.degree x := mt (hl x).mpr (mem_filter.mp (mem_filter.mp hx).1).2
    have := split x
    omega
  have cs : C.card + D.card = S.card := card_filter_add_card_filter_not ..
  have ls : L.card + S.card = n := by
    have he : (univ.filter (fun x => x ∈ L)).card + S.card = (univ : Finset (Fin n)).card :=
      card_filter_add_card_filter_not ..
    rw [show univ.filter (fun x => x ∈ L) = L by ext; simp, card_univ, Fintype.card_fin] at he
    exact he
  have total := Nat.mul_le_mul_right k (show C.card + D.card ≤ L.card by omega)
  rw [add_mul] at total
  omega

end Host

section Tree

variable {α : Type} {T : SimpleGraph α}

lemma descend (ht : T.IsTree) {x a : α} (h : 0 < T.dist x a) :
    ∃ y, T.Adj x y ∧ T.dist x a = T.dist y a + 1 := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x a
  cases p with
  | nil => simp at h
  | @cons _ y _ e q =>
    have le := dist_le q
    have tr := ht.connected.dist_triangle (u := x) (v := y) (w := a)
    rw [dist_eq_one_iff_adj.mpr e] at tr
    rw [Walk.length_cons] at hp
    exact ⟨y, e, by omega⟩

lemma uniqueStep (ht : T.IsTree) {a x y z : α} (e : T.Adj x y) (f : T.Adj x z)
    (hy : T.dist x a = T.dist y a + 1) (hz : T.dist x a = T.dist z a + 1) : y = z := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist y a
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist z a
  have h₁ := (p.cons e).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, hy])
  have h₂ := (q.cons f).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hz])
  have eq := (ht.existsUnique_path x a).unique h₁ h₂
  simpa only [Walk.snd_cons] using congrArg Walk.snd eq

lemma step (ht : T.IsTree) (r : α) {x y : α} (h : T.Adj x y) :
    T.dist x r = T.dist y r + 1 ∨ T.dist y r = T.dist x r + 1 := by
  rw [dist_comm (u := x), dist_comm (u := y) (v := r)]
  exact ht.dist_eq_dist_add_one_of_adj r h

/-- Opposite sides of an edge. The path to y must move away from x at each step. -/
lemma across (ht : T.IsTree) {a b x y : α} (ab : T.Adj a b)
    (hx : T.dist b x = T.dist a x + 1) (hy : T.dist a y = T.dist b y + 1) :
    T.dist y x = T.dist a x + T.dist a y := by
  by_cases h : T.dist b y = 0
  · have e := ht.connected.dist_eq_zero_iff.mp h
    subst y
    omega
  obtain ⟨c, bc, hc⟩ := descend ht (Nat.pos_of_ne_zero h)
  have cx : T.dist c x = T.dist b x + 1 := by
    refine (step ht x bc).resolve_left fun bad => ?_
    have eq := uniqueStep ht ab.symm bc hx bad
    subst c
    omega
  have ih := across ht bc cx hc
  omega
termination_by T.dist a y
decreasing_by omega

lemma central [Fintype α] [Nontrivial α] (ht : T.IsTree) (hd : T.diam ≤ 5) :
    ∃ a b, T.Adj a b ∧ ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2 := by
  classical
  have bound (x y : α) : T.dist x y ≤ 5 :=
    (T.dist_le_diam (T.connected_iff_ediam_ne_top.mp ht.connected)).trans hd
  have ex : ∃ r : ℕ, ∃ a, ∀ x, T.dist a x ≤ r :=
    ⟨5, Classical.arbitrary α, fun _ => bound _ _⟩
  let r := Nat.find ex
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  change ∀ x, T.dist a x ≤ r at ha
  have minimal (c : α) (d : ℕ) (h : ∀ x, T.dist c x ≤ d) : r ≤ d :=
    Nat.find_min' ex ⟨c, h⟩
  obtain ⟨z, hz⟩ := exists_ne a
  have rp : 0 < r := (ht.connected.pos_dist_of_ne hz.symm).trans_le (ha z)
  have far : ∃ y, T.dist a y = r := by
    by_contra! h
    have hh := minimal a (r - 1) fun x => by have := h x; have := ha x; omega
    omega
  obtain ⟨y, hy⟩ := far
  obtain ⟨b, ab, by'⟩ := descend ht (show 0 < T.dist a y by omega)
  have side (x : α) (hx : T.dist b x = T.dist a x + 1) : T.dist a x + r ≤ 5 := by
    have := across ht ab hx by'
    have := bound y x
    omega
  have small : r ≤ 3 := by
    by_contra! bad
    have hh := minimal b (r - 1) fun x => by
      have := ha x
      rcases step ht x ab with h | h
      · omega
      · have := side x h
        omega
    omega
  refine ⟨a, b, ab, fun x => ?_⟩
  rw [dist_comm (u := x), dist_comm (u := x) (v := b)]
  have := ha x
  rcases step ht x ab with h | h
  · omega
  · have := side x h
    omega

/- Orient every noncentral edge towards the central pair. Both distances
decrease along such an edge, so exchanging the two roots keeps the same map. -/
private structure Axis (T : SimpleGraph α) where
  a : α
  b : α
  p : α → α
  ab : T.Adj a b
  pa : p a = b
  pb : p b = a
  radius : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2
  down : ∀ x, x ≠ a → x ≠ b →
    T.Adj x (p x) ∧ T.dist x a = T.dist (p x) a + 1 ∧ T.dist x b = T.dist (p x) b + 1

lemma makeAxis (ht : T.IsTree) {a b : α} (ab : T.Adj a b)
    (rad : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2) : Nonempty (Axis T) := by
  classical
  have toward {u v x : α} (uv : T.Adj u v) (xu : x ≠ u)
      (h : T.dist x v = T.dist x u + 1) :
      ∃ y, T.Adj x y ∧ T.dist x u = T.dist y u + 1 ∧ T.dist x v = T.dist y v + 1 := by
    obtain ⟨y, xy, hy⟩ := descend ht (ht.connected.pos_dist_of_ne xu)
    have := ht.dist_eq_dist_add_one_of_adj y uv
    have := step ht v xy
    exact ⟨y, xy, hy, by omega⟩
  have ex (x : α) : ∃ y, (x = a → y = b) ∧ (x = b → y = a) ∧
      (x ≠ a → x ≠ b → T.Adj x y ∧ T.dist x a = T.dist y a + 1 ∧
        T.dist x b = T.dist y b + 1) := by
    by_cases ha : x = a
    · subst x
      exact ⟨b, by simp [ab.ne]⟩
    by_cases hb : x = b
    · subst x
      exact ⟨a, by simp [ha]⟩
    rcases ht.dist_eq_dist_add_one_of_adj x ab with h | h
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab.symm hb h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab ha h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
  choose p hp using ex
  exact ⟨a, b, p, ab, (hp a).1 rfl, (hp b).2.1 rfl, rad, fun x => (hp x).2.2⟩

namespace Axis

variable (F : Axis T)

private def flip : Axis T where
  a := F.b
  b := F.a
  p := F.p
  ab := F.ab.symm
  pa := F.pb
  pb := F.pa
  radius x := (F.radius x).symm
  down x hx hy := ⟨(F.down x hy hx).1, (F.down x hy hx).2.symm⟩

lemma edge (ht : T.IsTree) {x y : α} (xy : T.Adj x y) : F.p x = y ∨ F.p y = x := by
  have toward (z : α) (hz : z ≠ F.a) :
      T.Adj z (F.p z) ∧ T.dist z F.a = T.dist (F.p z) F.a + 1 := by
    by_cases hb : z = F.b
    · rw [hb, F.pb, dist_self, dist_eq_one_iff_adj.mpr F.ab.symm]
      exact ⟨F.ab.symm, rfl⟩
    exact ⟨(F.down z hz hb).1, (F.down z hz hb).2.1⟩
  rcases step ht F.a xy with h | h
  · obtain ⟨e, he⟩ := toward x (fun hx => by rw [hx, dist_self] at h; omega)
    exact .inl (uniqueStep ht e xy he h)
  · obtain ⟨e, he⟩ := toward y (fun hy => by rw [hy, dist_self] at h; omega)
    exact .inr (uniqueStep ht e xy.symm he h)

variable [Fintype α]

private noncomputable def layer (i : ℕ) : Finset α := univ.filter fun x => T.dist x F.a = i ∧ T.dist x F.b = i + 1

lemma mem {i : ℕ} {x : α} : x ∈ F.layer i ↔ T.dist x F.a = i ∧ T.dist x F.b = i + 1 := by
  simp [layer]

lemma outside {i : ℕ} {x : α} (hi : 0 < i) (hx : x ∈ F.layer i) : x ≠ F.a ∧ x ≠ F.b := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  constructor
  · intro h
    rw [h, dist_self] at ha
    omega
  · intro h
    rw [h, dist_self] at hb
    omega

lemma separate {i j : ℕ} {x : α} (hx : x ∈ F.layer i) (hy : x ∈ F.flip.layer j) : False := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  obtain ⟨hc, hd⟩ := F.flip.mem.mp hy
  simp only [flip] at hc hd
  omega

lemma different {x : α} (hx : x ∈ F.layer 1) (hy : x ∈ F.layer 2) : False :=
  absurd ((F.mem.mp hx).1.symm.trans (F.mem.mp hy).1) (by decide)

lemma parent₁ (ht : T.IsTree) {x : α} (hx : x ∈ F.layer 1) : F.p x = F.a := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  have h := (F.down x ha hb).2.1
  have := (F.mem.mp hx).1
  exact ht.connected.dist_eq_zero_iff.mp (by omega)

lemma parent₂ {x : α} (hx : x ∈ F.layer 2) : F.p x ∈ F.layer 1 := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  obtain ⟨_, h₁, h₂⟩ := F.down x ha hb
  obtain ⟨h₃, h₄⟩ := F.mem.mp hx
  exact F.mem.mpr ⟨by omega, by omega⟩

variable [DecidableEq α]

private noncomputable def hubs : Finset α := (F.layer 2).image F.p

lemma inner : F.hubs ⊆ F.layer 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact F.parent₂ hy

lemma hub_le : F.hubs.card ≤ (F.layer 2).card := card_image_le

omit [DecidableEq α] in
lemma locate (ht : T.IsTree) (x : α) (ha : x ≠ F.a) (hb : x ≠ F.b) :
    x ∈ F.layer 1 ∨ x ∈ F.layer 2 ∨ x ∈ F.flip.layer 1 ∨ x ∈ F.flip.layer 2 := by
  have := ht.connected.pos_dist_of_ne ha
  have := ht.connected.pos_dist_of_ne hb
  have := ht.dist_eq_dist_add_one_of_adj x F.ab
  have := F.radius x
  simp only [mem, flip]
  omega

lemma budget {k : ℕ} (hcard : Fintype.card α = k + 1) :
    (F.layer 1).card + (F.layer 2).card + ((F.flip.layer 1).card + (F.flip.layer 2).card) < k := by
  let side (E : Axis T) := E.layer 1 ∪ E.layer 2
  have size (E : Axis T) : (E.layer 1).card + (E.layer 2).card = (side E).card :=
    (card_union_of_disjoint (disjoint_left.mpr fun _ => E.different)).symm
  have sep : Disjoint (side F) (side F.flip) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g <;>
      exact F.separate h g
  have out (E : Axis T) (x : α) (hx : x ∈ side E) : x ≠ E.a ∧ x ≠ E.b := by
    rcases mem_union.mp hx with h | h <;> exact E.outside (by decide) h
  have sub : side F ∪ side F.flip ⊆ univ \ {F.a, F.b} := by
    intro x hx
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and]
    rcases mem_union.mp hx with h | h
    · exact out F x h
    · exact (out F.flip x h).symm
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_pair F.ab.ne, card_univ, hcard] at le
  rw [size, size, ← card_union_of_disjoint sep]
  have lower : 2 ≤ k + 1 := by
    have h := card_le_univ ({F.a, F.b} : Finset α)
    rwa [card_pair F.ab.ne, hcard] at h
  omega

end Axis

end Tree

section Placement

variable {α : Type} [DecidableEq α] {n k : ℕ} {G : SimpleGraph (Fin n)}
  [DecidableRel G.Adj] {p : α → α} {s : Finset α} {f : α → Fin n}

/-- The occupied domain is closed under taking parents. -/
private structure Placed (G : SimpleGraph (Fin n)) (p : α → α) (s : Finset α) (f : α → Fin n) : Prop where
  inj : Set.InjOn f ↑s
  closed : ∀ x ∈ s, p x ∈ s
  link : ∀ x ∈ s, G.Adj (f (p x)) (f x)

omit [DecidableEq α] in
/-- Count the occupied vertices in the allowed set. If the parent is
counted too, it cannot block a neighbor of itself. -/
lemma room (R : Finset (Fin n)) (y : Fin n) (hy : y ∈ s.image f) (q : ℕ)
    (h : (s.image f ∩ R).card + q ≤ into G R y + if y ∈ R then 1 else 0) :
    q ≤ (R.filter (G.Adj y) \ s.image f).card := by
  rw [card_sdiff]
  unfold into at h
  have sub : s.image f ∩ R.filter (G.Adj y) ⊆ (s.image f ∩ R).erase y := by
    intro z hz
    obtain ⟨hz', hz''⟩ := mem_inter.mp hz
    obtain ⟨zr, yz⟩ := mem_filter.mp hz''
    exact mem_erase.mpr ⟨yz.ne.symm, mem_inter.mpr ⟨hz', zr⟩⟩
  have le := card_le_card sub
  by_cases hr : y ∈ R
  · rw [if_pos hr] at h
    have hm := mem_inter.mpr ⟨hy, hr⟩
    have := card_pos.mpr ⟨y, hm⟩
    rw [card_erase_of_mem hm] at le
    omega
  · rw [if_neg hr] at h
    have := card_le_card (erase_subset y (s.image f ∩ R))
    omega

/-- Give each new vertex a distinct unused neighbor of its parent. -/
lemma Placed.extend (hf : Placed G p s f) (t : Finset α) (R : Finset (Fin n))
    (out : ∀ x ∈ t, x ∉ s) (par : ∀ x ∈ t, p x ∈ s)
    (space : ∀ x ∈ t, t.card ≤ (R.filter (G.Adj (f (p x))) \ s.image f).card) :
    ∃ g, Placed G p (s ∪ t) g ∧ (∀ x ∈ s, g x = f x) ∧ ∀ x ∈ t, g x ∈ R := by
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, fun _ _ => rfl, by simp⟩
  | @insert x t hx ih =>
    have xt := mem_insert_self x t
    have xs := out x xt
    have xp := par x xt
    have sub : t ⊆ insert x t := subset_insert ..
    obtain ⟨g, hg, old, new⟩ := ih (fun z hz => out z (sub hz)) (fun z hz => par z (sub hz))
      (fun z hz => (card_le_card sub).trans (space z (sub hz)))
    have lt : (t.image g).card < (R.filter (G.Adj (f (p x))) \ s.image f).card := by
      have le := space x xt
      rw [card_insert_of_notMem hx] at le
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨yr, ys⟩ := mem_sdiff.mp hy
    obtain ⟨yr', adj⟩ := mem_filter.mp yr
    let j := fun z => if z = x then y else g z
    have jx : j x = y := if_pos rfl
    have other (z) (hz : z ∈ s ∪ t) : j z = g z := by
      refine if_neg fun e => ?_
      subst z
      exact (mem_union.mp hz).elim xs hx
    rw [union_insert]
    refine ⟨j, ⟨?_, ?_, ?_⟩, fun z hz => (other z (mem_union_left _ hz)).trans (old z hz), ?_⟩
    · rw [coe_insert, Set.injOn_insert (show x ∉ (↑(s ∪ t) : Set α) by simp [xs, hx])]
      constructor
      · intro z hz w hw eq
        apply hg.inj hz hw
        rwa [other z hz, other w hw] at eq
      · rintro ⟨z, hz, eq⟩
        rw [other z hz, jx] at eq
        rcases mem_union.mp hz with h | h
        · exact ys (mem_image.mpr ⟨z, h, (old z h).symm.trans eq⟩)
        · exact fresh (mem_image.mpr ⟨z, h, eq⟩)
    · intro z hz
      apply mem_insert_of_mem
      rcases mem_insert.mp hz with rfl | h
      · exact mem_union_left _ xp
      · exact hg.closed z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rw [jx, other _ (mem_union_left _ xp), old _ xp]
        exact adj
      · rw [other _ (hg.closed z h), other z h]
        exact hg.link z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rwa [jx]
      · rw [other z (mem_union_right _ h)]
        exact new z h

variable [Fintype α] {T : SimpleGraph α} {F : Axis T}

lemma complete (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    {L : Finset (Fin n)} (large : ∀ y ∈ L, k ≤ G.degree y)
    (hf : Placed G F.p s f) (ha : F.a ∈ s) (hb : F.b ∈ s)
    (left : ∀ x ∈ F.layer 1, x ∉ s → f F.a ∈ L)
    (right : ∀ x ∈ F.flip.layer 1, x ∉ s → f F.b ∈ L)
    (left₂ : ∀ x ∈ F.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L)
    (right₂ : ∀ x ∈ F.flip.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L) :
    Nonempty (T.Copy G) := by
  let t := univ \ s
  have ready (x) (hx : x ∈ t) : F.p x ∈ s ∧ f (F.p x) ∈ L := by
    have h := (mem_sdiff.mp hx).2
    rcases F.locate ht x (fun e => h (e.symm ▸ ha)) (fun e => h (e.symm ▸ hb)) with
      h₁ | h₂ | h₃ | h₄
    · rw [F.parent₁ ht h₁]
      exact ⟨ha, left x h₁ h⟩
    · exact left₂ x h₂ h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h₃]
      exact ⟨hb, right x h₃ h⟩
    · exact right₂ x h₄ h
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (univ.filter (G.Adj (f (F.p x))) \ s.image f).card := by
    obtain ⟨hp, hl⟩ := ready x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [inter_univ, into_univ, if_pos (mem_univ _)]
    have hh : t.card + s.card = k + 1 := by
      rw [show t = univ \ s from rfl, card_sdiff_add_card_eq_card (subset_univ s), card_univ, hc]
    have le : (s.image f).card ≤ s.card := card_image_le
    have := large _ hl
    omega
  obtain ⟨g, hg, _, _⟩ := hf.extend t univ (fun _ h => (mem_sdiff.mp h).2)
    (fun x h => (ready x h).1) supply
  rw [show s ∪ t = univ from union_sdiff_of_subset (subset_univ s)] at hg
  refine ⟨⟨⟨g, ?_⟩, fun x y h => hg.inj (mem_univ x) (mem_univ y) h⟩⟩
  intro x y xy
  rcases F.edge ht xy with h | h
  · simpa only [h] using (hg.link x (mem_univ x)).symm
  · simpa only [h] using hg.link y (mem_univ y)

end Placement

section Embeddings

variable {α : Type} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
  {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {L R : Finset (Fin n)} {u v : Fin n}

namespace Axis

variable (F : Axis T)

private noncomputable def core : Finset α := {F.a, F.b} ∪ F.hubs

lemma a_core : F.a ∈ F.core := by simp [core]

lemma b_core : F.b ∈ F.core := by simp [core]

lemma hub_core : F.hubs ⊆ F.core := subset_union_right

lemma opposite {x : α} (hx : x ∈ F.flip.layer 1) : x ∉ F.core := by
  obtain ⟨hb, ha⟩ := F.flip.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.separate (F.inner h) hx

lemma outer {x : α} (hx : x ∈ F.layer 2) : x ∉ F.core := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.different (F.inner h) hx

/-- Place the two roots and the hubs on the first side. -/
lemma start (ht : T.IsTree) (uv : G.Adj u v) (hu : u ∈ R)
    (enough : F.hubs.card < into G R u) :
    ∃ f, Placed G F.p F.core f ∧ f F.a = u ∧ f F.b = v ∧ ∀ x ∈ F.hubs, f x ∈ R := by
  let s : Finset α := {F.a, F.b}
  let j := fun x => if x = F.a then u else v
  have ja : j F.a = u := if_pos rfl
  have jb : j F.b = v := if_neg F.ab.ne.symm
  have hj : Placed G F.p s j := by
    constructor
    · intro x hx y hy eq
      change x ∈ s at hx
      change y ∈ s at hy
      simp only [s, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · rw [ja, jb] at eq
        exact (uv.ne eq).elim
      · rw [jb, ja] at eq
        exact (uv.ne.symm eq).elim
      · rfl
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [s, F.pa, F.pb]
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [F.pa, ja, jb]
        exact uv.symm
      · rw [F.pb, ja, jb]
        exact uv
  have ha : F.a ∈ s := by simp [s]
  have hb : F.b ∈ s := by simp [s]
  have out (x) (hx : x ∈ F.hubs) : x ∉ s := by
    obtain ⟨h₁, h₂⟩ := F.outside (by decide) (F.inner hx)
    simp [s, h₁, h₂]
  have par (x) (hx : x ∈ F.hubs) : F.p x ∈ s := by rwa [F.parent₁ ht (F.inner hx)]
  have supply (x) (hx : x ∈ F.hubs) :
      F.hubs.card ≤ (R.filter (G.Adj (j (F.p x))) \ s.image j).card := by
    apply room _ _ (mem_image_of_mem j (par x hx))
    rw [F.parent₁ ht (F.inner hx), ja, if_pos hu]
    have le : (s.image j ∩ R).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (card_image_le.trans (card_pair F.ab.ne).le)
    omega
  obtain ⟨f, hf, old, new⟩ := hj.extend F.hubs R out par supply
  exact ⟨f, hf, (old _ ha).trans ja, (old _ hb).trans jb, new⟩

/-- Large endpoints. Orient the smaller hub set towards u. -/
lemma both (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ L)
    (one : F.hubs.card < into G L u)
    (two : F.hubs.card + F.flip.hubs.card < into G L v) : Nonempty (T.Copy G) := by
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv hu one
  have par (x) (hx : x ∈ F.flip.hubs) : F.p x = F.b := F.flip.parent₁ ht (F.flip.inner hx)
  have supply (x) (hx : x ∈ F.flip.hubs) :
      F.flip.hubs.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    rw [par x hx]
    apply room _ _ (mem_image_of_mem f F.b_core)
    rw [fb, if_pos hv]
    have sz : F.core.card ≤ 2 + F.hubs.card := by
      unfold core
      exact (card_union_le ..).trans (by rw [card_pair F.ab.ne])
    have le : (F.core.image f ∩ L).card ≤ 2 + F.hubs.card :=
      (card_le_card inter_subset_left).trans (card_image_le.trans sz)
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend F.flip.hubs L
    (fun _ h => F.opposite (F.flip.inner h))
    (fun x h => by rw [par x h]; exact F.b_core) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x _ _
    rwa [old _ F.b_core, fb]
  · intro x hx _
    have h : F.p x ∈ F.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_left _ (F.hub_core h), by rw [old _ (F.hub_core h)]; exact fh _ h⟩
  · intro x hx _
    have h : F.p x ∈ F.flip.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_right _ h, new _ h⟩

/- Mixed endpoints. Charge each first-side hub placed in L to one of
its children. The remaining children whose parents are outside L are
placed at once, together with the whole first layer on the other side. -/
set_option maxHeartbeats 600000 in
lemma mixed (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ R) (small : v ∉ L)
    (sub : L ⊆ R) (rich : ∀ y ∈ R, y ∉ L → k ≤ 2 * into G L y)
    (many : k ≤ 2 * into G R u)
    (budget : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k) :
    Nonempty (T.Copy G) := by
  have := F.hub_le
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv (sub hu) (by omega)
  let P := fun x => f (F.p x) ∈ L
  let W := (F.layer 2).filter P
  let Z := (F.layer 2).filter fun x => ¬ P x
  let t := F.flip.layer 1 ∪ Z
  have charge : (F.core.image f ∩ L).card ≤ 1 + W.card := by
    have inc : F.core.image f ∩ L ⊆ insert u (W.image (fun x => f (F.p x))) := by
      intro y hy
      obtain ⟨hy, yl⟩ := mem_inter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hx with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact mem_insert.mpr (.inl fa)
        · exact False.elim (small (fb ▸ yl))
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact mem_insert_of_mem (mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, yl⟩, rfl⟩)
    have le := (card_le_card inc).trans (card_insert_le ..)
    have hle : (W.image (fun x => f (F.p x))).card ≤ W.card := card_image_le
    omega
  have out (x) (hx : x ∈ t) : x ∉ F.core := by
    rcases mem_union.mp hx with h | h
    · exact F.opposite h
    · exact F.outer (mem_filter.mp h).1
  have par (x) (hx : x ∈ t) : F.p x ∈ F.core ∧ f (F.p x) ∈ R ∧ f (F.p x) ∉ L := by
    rcases mem_union.mp hx with h | h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h, fb]
      exact ⟨F.b_core, hv, small⟩
    · obtain ⟨hx', bad⟩ := mem_filter.mp h
      have hh : F.p x ∈ F.hubs := mem_image_of_mem F.p hx'
      exact ⟨F.hub_core hh, fh _ hh, bad⟩
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    obtain ⟨hp, hr, hl⟩ := par x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [if_neg hl]
    have hdeg := rich _ hr hl
    have split : W.card + Z.card = (F.layer 2).card := card_filter_add_card_filter_not ..
    have ts : t.card ≤ (F.flip.layer 1).card + Z.card := card_union_le ..
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend t L out (fun x h => (par x h).1) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x hx h
    exact False.elim (h (mem_union_right _ (mem_union_left _ hx)))
  · intro x hx h
    have hp := F.hub_core (show F.p x ∈ F.hubs from mem_image_of_mem F.p hx)
    refine ⟨mem_union_left _ hp, ?_⟩
    rw [old _ hp]
    by_contra bad
    have hz : x ∈ Z := mem_filter.mpr ⟨hx, bad⟩
    exact h (mem_union_right _ (mem_union_right _ hz))
  · intro x hx _
    have hp : F.p x ∈ t := mem_union_left _ (F.flip.parent₂ hx)
    exact ⟨mem_union_right _ hp, new _ hp⟩

include F in
lemma embed (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    (hk : 0 < k) (hn : 0 < n) (hsize : n ≤ 2 * L.card)
    (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) : Nonempty (T.Copy G) := by
  have large : ∀ y ∈ L, k ≤ G.degree y := fun y h => (hl y).mp h
  have budget := F.budget hc
  rcases hostEdge G hk hn L hsize hl with
    ⟨u, hu, v, hv, uv, h₁, h₂⟩ | ⟨R, sub, rich, u, hu, v, hv, small, uv, many⟩
  · have := card_le_card F.inner
    have := card_le_card F.flip.inner
    have := F.hub_le
    have := F.flip.hub_le
    by_cases low : F.hubs.card ≤ F.flip.hubs.card
    · exact F.both ht hc large uv hu hv (by omega) (by omega)
    · exact F.flip.both ht hc large uv hu hv (by omega)
        (show F.flip.hubs.card + F.hubs.card < into G L v by omega)
  · by_cases low : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k
    · exact F.mixed ht hc large uv hu hv small sub rich many low
    · exact F.flip.mixed ht hc large uv hu hv small sub rich many
        (show 2 * ((F.flip.layer 2).card + (F.layer 1).card) < k by omega)

end Axis

end Embeddings

end DiameterFive

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/aist-loebl-komlos-sos-conjecture.R2.H2.R1.lean (credit: @rafajero)
section CutSection
open Finset SimpleGraph
namespace Cut
variable {W V : Type*}

/-- A total parent function, pointing to itself at the root. -/
theorem parents {T : SimpleGraph W} (ht : T.IsTree) (r : W) :
    ∃ p : W → W, p r = r ∧ ∀ x y, T.Adj x y → p x = y ∨ p y = x := by
  classical
  choose q hq hu using fun x => ht.existsUnique_path x r
  have down (x y : W) (e : T.Adj x y) (h : x ∉ (q y).support) :
      (q x).snd = y := by
    rw [← hu x _ ((hq y).cons (h := e) h)]
    exact Walk.snd_cons _ _
  refine ⟨fun x => (q x).snd, ?_, fun x y e => ?_⟩
  · change (q r).snd = r
    rw [← hu r _ Walk.IsPath.nil]
    rfl
  by_cases h : x ∈ (q y).support
  · have k := ht.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (hq y).reverse (hq x).reverse e.symm (by simpa using h)
    exact Or.inr (down y x e.symm (by simpa using k))
  exact Or.inl (down x y e h)

/-- The smallest total loss compatible with a Hall defect on a set of
size s is s times (b+1-s), which is at least b. -/
theorem loss_floor {b s : ℕ} (hs : 0 < s) (hb : s ≤ b) :
    b ≤ s * (b + 1 - s) := by
  have h : 1 * (b-s) ≤ s * (b-s) := Nat.mul_le_mul_right (b-s) hs
  rw [one_mul] at h
  rw [show b + 1 - s = (b-s) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- The numerical criterion only uses list sizes, not disjointness. -/
theorem match_loss [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (small : ∑ y ∈ B, cost y < B.card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have size := card_le_card sub
  have bad (y) (hy : y ∈ J) : B.card+1-J.card ≤ cost y := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hl := card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)
    have := avail z.val z.property
    omega
  have he : J.card * (B.card+1-J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card+1-J.card) (fun _ _ => rfl)]
    exact sum_le_sum bad
  exact small.not_ge (((loss_floor (by omega) size).trans he).trans (sum_le_sum_of_subset sub))

variable [Fintype W] [DecidableEq W] [DecidableEq V]

/-- Partial copy on a cover and an independent complement. -/
theorem glue {T : SimpleGraph W} {G : SimpleGraph V}
    (A : Finset W) (f : W → V) (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (g : ↥(Aᶜ) → V) (gi : Function.Injective g)
    (free : ∀ y, g y ∉ A.image f)
    (compat : ∀ (y : ↥(Aᶜ)) (x : W), x ∈ A → T.Adj y.val x → G.Adj (g y) (f x)) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  let h (x : W) := if hx : x ∈ A then f x else g ⟨x, mem_compl.mpr hx⟩
  have old (x) (hx : x ∈ A) : h x = f x := dif_pos hx
  have new (x) (hx : x ∉ A) : h x = g ⟨x, mem_compl.mpr hx⟩ := dif_neg hx
  have sep (x y) (hx : x ∈ A) (hy : y ∉ A) : h x ≠ h y := by
    rw [old x hx, new y hy]
    exact fun e => free ⟨y, mem_compl.mpr hy⟩ (mem_image.mpr ⟨x,hx,e⟩)
  have hi : Function.Injective h := by
    intro x y e
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [old x hx, old y hy] at e
      exact inj hx hy e
    · exact (sep x y hx hy e).elim
    · exact (sep y x hy hx e.symm).elim
    · rw [new x hx, new y hy] at e
      exact congrArg Subtype.val (gi e)
  refine ⟨⟨⟨h,?_⟩,hi⟩,old⟩
  intro x y e
  by_cases hx : x ∈ A
  · rw [old x hx]
    by_cases hy : y ∈ A
    · rw [old y hy]
      exact edge x hx y hy e
    rw [new y hy]
    exact (compat _ x hx e.symm).symm
  have hy := (cov x y e).resolve_left hx
  rw [new x hx,old y hy]
  exact compat _ y hy e

variable [Fintype V]

/-- A parent's neighbours occupy at most all other vertices in the image.
This lemma also works with more free positions than the degree requires. -/
theorem outside_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (x : V) (hx : x ∈ U) (b : ℕ)
    (deg : U.card + b ≤ G.degree x + 1) :
    b + (Uᶜ \ G.neighborFinset x).card ≤ Uᶜ.card := by
  have sub : G.neighborFinset x ⊆ (U.erase x) ∪ (Uᶜ ∩ G.neighborFinset x) := by
    intro y hy
    by_cases h : y ∈ U
    · exact mem_union_left _ (mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr h,hy⟩)
  have k := (card_le_card sub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, card_erase_of_mem hx] at k
  have m : 0 < U.card := card_pos.mpr ⟨_,hx⟩
  have z := card_sdiff_add_card_inter Uᶜ (G.neighborFinset x)
  omega

/-- A cut criterion with nonuniform losses. The given partial copy can be
preserved. For each x in the cover, the missing set counts only vertices
outside its current image. There is no charge for the chosen root. -/
theorem cover_extend {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W) (f : W → V) (r : W)
    (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (space : Fintype.card W ≤ Fintype.card V)
    (deg : ∀ x ∈ A, Fintype.card W ≤ G.degree (f x) + 1)
    (budget : ∑ x ∈ A.erase r, ((A.image f)ᶜ \ G.neighborFinset (f x)).card < Aᶜ.card) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  classical
  obtain ⟨p,pr,adj⟩ := parents ht r
  let U := A.image f
  let B := Aᶜ
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let C (y : W) := (A.erase r).filter fun x => p x = y
  let cost (y : W) := ∑ x ∈ C y, (D x).card
  let P (y : W) := if p y ∈ A then D (p y) else ∅
  let F (y : W) := Uᶜ \ (P y ∪ (C y).biUnion D)
  have his : U.card = A.card := card_image_iff.mpr inj
  have htotal : U.card + B.card = Fintype.card W := by
    rw [his]
    exact card_add_card_compl A
  have hbase (y : W) : B.card + (P y).card ≤ Uᶜ.card := by
    unfold P
    split
    next hy =>
      exact outside_bound (G := G) U (f (p y)) (mem_image_of_mem f hy) B.card
        (htotal.le.trans (deg _ hy))
    next =>
      rw [card_empty]
      have := card_add_card_compl U
      omega
  have avail (y : W) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have h : (P y ∪ (C y).biUnion D).card ≤ (P y).card + cost y :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h' : Uᶜ ⊆ F y ∪ (P y ∪ (C y).biUnion D) := by
      intro z hz
      by_cases e : z ∈ P y ∪ (C y).biUnion D
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,e⟩)
    have := (card_le_card h').trans (card_union_le _ _)
    have := hbase y
    omega
  have small : ∑ y ∈ B, cost y < B.card := by
    have hu : ∑ y, cost y = ∑ x ∈ A.erase r, (D x).card :=
      sum_fiberwise _ p (fun x => (D x).card)
    exact lt_of_le_of_lt (sum_le_sum_of_subset (f := cost) (subset_univ B))
      (hu.trans_lt budget)
  obtain ⟨g, gi, ga⟩ := match_loss B F cost avail small
  refine glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ga y)).1) ?_
  intro y x hx e
  obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ga y)
  by_contra h
  have hdx : g y ∈ D x := mem_sdiff.mpr ⟨hu,fun t => h ((G.mem_neighborFinset _ _).mp t).symm⟩
  apply hnot
  rw [mem_union]
  rcases adj y.val x e with hxy | hxy
  · left
    simpa [P,hxy,hx] using hdx
  right
  have ne : x ≠ r := by
    rintro rfl
    exact (mem_compl.mp y.property) ((pr.symm.trans hxy) ▸ hx)
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hx⟩, hxy⟩,hdx⟩

/-- A two-colour class with at most half the vertices. -/
theorem small_side {T : SimpleGraph W} (ht : T.IsTree) :
    ∃ A : Finset W, A.card ≤ Aᶜ.card ∧ ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A) := by
  classical
  let c := ht.coloringTwo
  let A := univ.filter fun x => c x = 0
  have part (x y : W) (h : T.Adj x y) : x ∈ A ↔ y ∉ A := by
    have e := c.valid h
    have ne : (c x).val ≠ (c y).val := fun u => e (Fin.ext u)
    simp only [A, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  by_cases l : A.card ≤ Aᶜ.card
  · exact ⟨A,l,part⟩
  refine ⟨Aᶜ,by rw [compl_compl]; omega,fun x y h => ?_⟩
  simp only [mem_compl, part x y h]

/-- A certificate for every order. Only a chosen set of high positions
are used, and no condition is imposed on the remaining host degrees. -/
theorem side_of_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (space : Fintype.card W ≤ Fintype.card V)
    (many : A.card ≤ (univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card - 1) * (Fintype.card V - Fintype.card W) < Aᶜ.card) :
    Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥H)
    (by simpa only [Fintype.card_coe] using many)
  obtain ⟨w⟩ := ht.connected.nonempty
  have : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨w⟩) space)
  let f (x : W) := if hx : x ∈ A then (j ⟨x,hx⟩).val else Classical.choice this
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f,dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  have deg (x : W) (hx : x ∈ A) : Fintype.card W ≤ G.degree (f x) + 1 := by
    rw [show f x = (j ⟨x,hx⟩).val from dif_pos hx]
    exact (mem_filter.mp (j ⟨x,hx⟩).property).2
  have root : ∃ r : W, (A.erase r).card = A.card - 1 := by
    by_cases a : A.Nonempty
    · obtain ⟨r,hr⟩ := a
      exact ⟨r,card_erase_of_mem hr⟩
    exact ⟨w,by simp [not_nonempty_iff_eq_empty.mp a]⟩
  obtain ⟨r,hr⟩ := root
  have hcost (x : W) (hx : x ∈ A.erase r) :
      ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ Fintype.card V - Fintype.card W := by
    have he := (mem_erase.mp hx).2
    have hcard := card_image_iff.mpr inj
    have ua := card_add_card_compl A
    have uv := card_add_card_compl (A.image f)
    have := outside_bound (G := G) (A.image f) (f x) (mem_image_of_mem f he)
      Aᶜ.card (by rw [hcard,ua]; exact deg x he)
    omega
  have sum := sum_le_card_nsmul (A.erase r)
    (fun x => ((A.image f)ᶜ \ G.neighborFinset (f x)).card) _ hcost
  rw [smul_eq_mul,hr] at sum
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  obtain ⟨c,_⟩ := cover_extend ht A f r inj edge cov space deg (sum.trans_lt slack)
  exact ⟨c⟩

/-- Exact LKS for all hosts with at most one spare position. -/
theorem near_spanning (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have ex : (univ.filter fun v => k ≤ G.degree v).Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := ex
  have hkv := (mem_filter.mp hv).2
  have hx := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hx
  obtain ⟨A,small,part⟩ := small_side ht
  have count := card_add_card_compl A
  rw [Fintype.card_fin] at count
  apply side_of_slack ht A part
  · simp only [Fintype.card_fin]
    omega
  · simp only [Fintype.card_fin, Nat.succ_le_succ_iff]
    omega
  · simp only [Fintype.card_fin]
    have h : n - (k+1) ≤ 1 := by omega
    have h' := Nat.mul_le_mul_left (A.card - 1) h
    rw [Nat.mul_one] at h'
    omega

end Cut

namespace Cut
variable {W V : Type*}

/-- Excluding singleton and full-set obstructions doubles the loss threshold. -/
theorem match_profile [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (ban : ∀ J ⊆ B, 2 ≤ J.card → J.card < B.card →
      2*(B.card-1) ≤ J.card*(B.card+1-J.card) →
      J.card*(B.card+1-J.card) ≤ ∑ y ∈ B, cost y →
      (∀ y ∈ J, B.card+1-J.card ≤ cost y) → False)
    (ne : ∀ y ∈ B, (F y).Nonempty) (full : ∃ y ∈ B, B.card ≤ (F y).card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have bad (y) (hy : y ∈ J) : (F y).card < J.card := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [eq]
    exact (card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)).trans_lt h
  have hJ : 2 ≤ J.card := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < J.card by omega)
    have := card_pos.mpr (ne y (sub hy))
    have := bad y hy
    omega
  have hB : J.card < B.card := by
    by_contra! hl
    obtain ⟨y,hy,he⟩ := full
    have e := eq_of_subset_of_card_le sub hl
    have := bad y (e.symm ▸ hy)
    have := card_le_card sub
    omega
  have lo : 2 * (B.card-1) ≤ J.card * (B.card+1-J.card) := by
    have u := Nat.mul_le_mul_right (B.card-1-J.card) hJ
    rw [show B.card+1-J.card = B.card-1-J.card+2 by omega, Nat.mul_add]
    omega
  have he : J.card * (B.card+1-J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card+1-J.card) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    have := bad y hy
    have := avail y (sub hy)
    omega
  apply ban J sub hJ hB lo (he.trans (sum_le_sum_of_subset sub))
  intro y hy
  have := bad y hy
  have := avail y (sub hy)
  omega

variable [DecidableEq W] [DecidableEq V]

/-- If the union bound is strict, it is already strict on a pair,
assuming at least two sets. -/
theorem saving_pair (A : Finset W) (D : W → Finset V) (d : ℕ)
    (many : 1 < A.card) (cap : ∀ x ∈ A, (D x).card ≤ d)
    (save : (A.biUnion D).card < A.card*d) :
    ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ (D x ∪ D z).card < 2*d := by
  classical
  by_contra! h
  have tight (x) (hx : x ∈ A) : (D x).card = d := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp many
    obtain ⟨z,hz,ne⟩ : ∃ z ∈ A, x ≠ z := by
      by_cases hx' : x = u
      · exact ⟨v,hv,hx' ▸ uv⟩
      exact ⟨u,hu,hx'⟩
    have := h x hx z hz ne
    have := card_union_le (D x) (D z)
    have := cap x hx
    have := cap z hz
    omega
  have pair : (↑A : Set W).PairwiseDisjoint D := by
    intro x hx y hy n
    have := h x hx y hy n
    have := card_union_add_card_inter (D x) (D y)
    have := cap x hx
    have := cap y hy
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [card_biUnion pair, sum_const_nat tight] at save
  exact save.false

theorem saving_union (A : Finset W) (D : W → Finset V) (d : ℕ)
    (cap : ∀ x ∈ A, (D x).card ≤ d)
    {x z : W} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (pair : (D x ∪ D z).card < 2*d) : (A.biUnion D).card < A.card*d := by
  let B := (A.erase x).erase z
  have sz : B.card + 2 = A.card := by
    have h := card_erase_add_one hx
    have h' := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hz⟩ : z ∈ A.erase x)
    unfold B
    omega
  have sub : A.biUnion D ⊆ (D x ∪ D z) ∪ B.biUnion D := by
    intro t ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    by_cases a : i = x
    · exact mem_union_left _ (mem_union_left _ (a ▸ hit))
    by_cases b : i = z
    · exact mem_union_left _ (mem_union_right _ (b ▸ hit))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hi⟩⟩, hit⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_biUnion_le_card_mul B D d
    (fun i hi => cap i (mem_of_mem_erase (mem_of_mem_erase hi)))
  rw [← sz, Nat.add_mul]
  omega

end Cut
namespace Cut
variable {W V : Type*} [Fintype V]
/-- Some vertex sees the entire selected high side, by double counting. -/
theorem common_pivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Finset V) (a k : ℕ) (pos : 0 < Fintype.card V)
    (med : Fintype.card V ≤ 2*H.card) (hi : ∀ x ∈ H, k ≤ G.degree x)
    (room : 2*a ≤ k+1) :
    ∃ v : V, a ≤ (H.filter fun x => G.Adj x v).card := by
  by_contra! h
  have ha : 1 ≤ a := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
    have := h v
    omega
  have e : H.card * k ≤ (univ : Finset V).card * (a-1) := by
    apply card_mul_le_card_mul G.Adj
    · intro x hx
      have he : bipartiteAbove G.Adj univ x = G.neighborFinset x := by
        ext y
        simp [mem_bipartiteAbove]
      rw [he,card_neighborFinset_eq_degree]
      exact hi x hx
    intro v _
    exact Nat.le_sub_one_of_lt (h v)
  rw [card_univ] at e
  have hp : 0 < H.card := by omega
  have f := e.trans (Nat.mul_le_mul_right _ med)
  rw [Nat.mul_comm 2, Nat.mul_assoc] at f
  have := Nat.le_of_mul_le_mul_left f hp
  omega

variable [DecidableEq W]

lemma swap_mem {A : Finset W} {u v t : W} (hu : u ∈ A) (hv : v ∈ A) (ht : t ∈ A) :
    Equiv.swap u v t ∈ A := by
  by_cases a : t = u
  · rw [a,Equiv.swap_apply_left]
    exact hv
  by_cases b : t = v
  · rw [b,Equiv.swap_apply_right]
    exact hu
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

lemma swap_two {A : Finset W} {x z i j : W}
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    ∃ σ : Equiv.Perm W, (∀ u ∈ A, σ u ∈ A) ∧ σ x = i ∧ σ z = j := by
  let τ := Equiv.swap x i
  have tx : τ x = i := Equiv.swap_apply_left _ _
  have ti : i ≠ τ z := tx ▸ (τ.injective.ne ne)
  refine ⟨τ.trans (Equiv.swap (τ z) j),fun u hu =>
    swap_mem (swap_mem hx hi hz) hj (swap_mem hx hi hu),?_,?_⟩
  · rw [Equiv.trans_apply,tx,Equiv.swap_apply_of_ne_of_ne ti ij]
  exact Equiv.swap_apply_left _ _

end Cut
namespace Cut
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
/-- Relabel the chosen high positions to save at least one unit of
loss at a prescribed vertex with two or more neighbours. -/
theorem align {A C : Finset W} (sub : C ⊆ A) (hc : 1 < C.card)
    (f : W → V) (inj : Set.InjOn f ↑A) (D : V → Finset V) (d : ℕ)
    (cap : ∀ i ∈ A, (D (f i)).card ≤ d)
    (save : (A.biUnion fun i => D (f i)).card < A.card*d) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = A.image f ∧
      (C.biUnion fun x => D (g x)).card < C.card*d := by
  obtain ⟨i,hi,j,hj,ij,pair⟩ := saving_pair A _ d
    (hc.trans_le (card_le_card sub)) cap save
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp hc
  obtain ⟨σ,mem,si,sj⟩ := swap_two (sub hx) (sub hz) xz hi hj ij
  let g (u : W) := f (σ u)
  have gi : Set.InjOn g ↑A := fun u hu v hv e =>
    σ.injective (inj (mem u hu) (mem v hv) e)
  have eq : A.image g = A.image f := by
    apply eq_of_subset_of_card_le
    · intro v h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ u,mem u hu,rfl⟩
    rw [card_image_of_injOn gi, card_image_of_injOn inj]
  refine ⟨g,gi,eq,saving_union _ _ d (fun u hu => cap _ (mem u (sub hu))) hx hz xz ?_⟩
  simpa only [g,si,sj] using pair

/-- Fill a prescribed block first and extend to a bijection of the two whole blocks. -/
theorem place_block {A C : Finset W} {U L : Finset V}
    (fallback : V) (sub : C ⊆ A) (good : L ⊆ U)
    (eq : U.card = A.card) (enough : C.card ≤ L.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ ∀ x ∈ C, g x ∈ L := by
  obtain ⟨K,kl,kc⟩ := exists_subset_card_eq enough
  have ku : K ⊆ U := kl.trans good
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := ↥C) (β := ↥K)
    (by simpa only [Fintype.card_coe] using kc.ge)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(A \ C)) (β := ↥(U \ K))
    (by rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset sub,card_sdiff_of_subset ku,eq,kc])
  let g (x : W) := if h : x ∈ C then (i ⟨x,h⟩).val
    else if t : x ∈ A \ C then (j ⟨x,t⟩).val else fallback
  have gi (x) (hx : x ∈ C) : g x = (i ⟨x,hx⟩).val := dif_pos hx
  have gj (x) (hx : x ∈ A \ C) : g x = (j ⟨x,hx⟩).val :=
    (dif_neg (mem_sdiff.mp hx).2).trans (dif_pos hx)
  have ki (x) (hx : x ∈ C) : g x ∈ K := by rw [gi x hx]; exact (i ⟨x,hx⟩).property
  have kj (x) (hx : x ∈ A \ C) : g x ∈ U ∧ g x ∉ K := by
    rw [gj x hx]
    exact mem_sdiff.mp (j ⟨x,hx⟩).property
  have inj : Set.InjOn g ↑A := by
    intro x hx y hy h
    by_cases cx : x ∈ C
    · by_cases cy : y ∈ C
      · rw [gi x cx,gi y cy] at h
        exact congrArg Subtype.val (i.injective (Subtype.ext h))
      exact ((kj y (mem_sdiff.mpr ⟨hy,cy⟩)).2 (h ▸ ki x cx)).elim
    have ax := mem_sdiff.mpr (show x ∈ A ∧ x ∉ C from ⟨hx,cx⟩)
    by_cases cy : y ∈ C
    · exact ((kj x ax).2 (h.symm ▸ ki y cy)).elim
    have ay := mem_sdiff.mpr (show y ∈ A ∧ y ∉ C from ⟨hy,cy⟩)
    rw [gj x ax,gj y ay] at h
    exact congrArg Subtype.val (j.injective (Subtype.ext h))
  refine ⟨g,inj,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,eq]),
    fun x hx => kl (ki x hx)⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  by_cases cx : x ∈ C
  · exact ku (ki x cx)
  exact (kj x (mem_sdiff.mpr ⟨hx,cx⟩)).1

variable [Fintype V]

/-- Keep the common vertex v, but arrange for a second option for any
specified block of at most half (rounded up) of the smaller side. -/
theorem second_pivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (A C : Finset W) (sub : C ⊆ A) (sz : 2*C.card ≤ A.card+1) (pos : 1 < C.card)
    (U : Finset V) (eq : U.card = A.card) (v : V) (hv : v ∉ U)
    (b d : ℕ) (vb : 2 ≤ b) (room : d < b) (cv : Uᶜ.card = b+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (common : ∀ u ∈ U, G.Adj u v) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (C.biUnion fun x => Uᶜ \ G.neighborFinset (g x)).card + 2 ≤ b+d := by
  let X := Uᶜ.erase v
  have cx : X.card + 1 = b+d := (card_erase_add_one (mem_compl.mpr hv)).trans cv
  have many : ∃ w ∈ X, C.card ≤ (U.filter fun u => G.Adj u w).card := by
    by_contra! bad
    have cnt : U.card * (b-1) ≤ X.card * (C.card-1) := by
      apply card_mul_le_card_mul G.Adj
      · intro u hu
        have me : X \ G.neighborFinset u ⊆ Uᶜ \ G.neighborFinset u :=
          sdiff_subset_sdiff (erase_subset v _) (Subset.refl _)
        have co := (card_le_card me).trans (cap u hu)
        have e : bipartiteAbove G.Adj X u = X ∩ G.neighborFinset u := by
          ext z
          simp [mem_bipartiteAbove]
        rw [e]
        have := card_sdiff_add_card_inter X (G.neighborFinset u)
        omega
      intro w hw
      exact Nat.le_sub_one_of_lt (bad w hw)
    have p := cnt.trans (Nat.mul_le_mul_right _ (show X.card ≤ 2*(b-1) by omega))
    rw [Nat.mul_comm 2,Nat.mul_assoc] at p
    rw [Nat.mul_comm U.card] at p
    have := Nat.le_of_mul_le_mul_left p (by omega)
    omega
  obtain ⟨w,hw,hc⟩ := many
  obtain ⟨g,gi,gu,gw⟩ := place_block v sub (filter_subset (fun u => G.Adj u w) U) eq hc
  refine ⟨g,gi,gu,?_⟩
  have s : (C.biUnion fun x => Uᶜ \ G.neighborFinset (g x)) ⊆ X.erase w := by
    intro t ht
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp ht
    obtain ⟨ht,ne⟩ := mem_sdiff.mp ht
    obtain ⟨hu,hw'⟩ := mem_filter.mp (gw x hx)
    exact mem_erase.mpr ⟨fun h => ne ((G.mem_neighborFinset _ _).mpr (h.symm ▸ hw')),
      mem_erase.mpr ⟨fun h => ne ((G.mem_neighborFinset _ _).mpr (h.symm ▸ common _ hu)),ht⟩⟩
  have := card_le_card s
  have := card_erase_add_one hw
  omega

variable [Fintype W]
/-- For each place on the second side, form the union of the forbidden
sets of its neighbours. A strict bound at one vertex suffices at equality. -/
theorem finish_side {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj] (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (f : W → V) (inj : Set.InjOn f ↑A)
    (v : V) (common : ∀ x ∈ A, G.Adj (f x) v)
    (d : ℕ) (hs : Fintype.card V = Fintype.card W + d)
    (miss : ∀ x ∈ A, ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ d)
    (leaf : ∃ y ∈ Aᶜ, T.degree y = 1)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card →
      J.card * (Aᶜ.card+1-J.card) < (∑ y ∈ Aᶜ, (T.degree y - 1)) * d →
      (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*d) →
      (∀ y ∈ J, Aᶜ.card+1-J.card+d ≤
        ((T.neighborFinset y).biUnion fun x => (A.image f)ᶜ \ G.neighborFinset (f x)).card) →
      False)
    (save : 2 * (Aᶜ.card - 1) ≤ (∑ y ∈ Aᶜ, (T.degree y - 1)) * d →
      ∃ y ∈ Aᶜ, 1 < T.degree y ∧
        ((T.neighborFinset y).biUnion fun x => (A.image f)ᶜ \ G.neighborFinset (f x)).card
          < T.degree y * d) :
    Nonempty (T.Copy G) := by
  let B := Aᶜ
  let U := A.image f
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let M (y : W) := (T.neighborFinset y).biUnion D
  let F (y : W) := Uᶜ \ M y
  let cost (y : W) := (M y).card - d
  have outside : Uᶜ.card = B.card + d := by
    have := card_add_card_compl U
    have : U.card = A.card := card_image_of_injOn inj
    have : A.card + B.card = Fintype.card W := card_add_card_compl A
    omega
  have comp (y : W) (hy : y ∈ B) (x : W) (hx : x ∈ T.neighborFinset y) : x ∈ A :=
    (part x y ((T.mem_neighborFinset _ _).mp hx).symm).mpr (mem_compl.mp hy)
  have avail (y) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have m : M y ⊆ Uᶜ := by
      intro u hu
      obtain ⟨x,_,e⟩ := mem_biUnion.mp hu
      exact (mem_sdiff.mp e).1
    have e : (F y).card + (M y).card = Uᶜ.card := card_sdiff_add_card_eq_card m
    unfold cost
    omega
  have cap (y) (hy : y ∈ B) : cost y ≤ (T.degree y - 1)*d := by
    have e := card_biUnion_le_card_mul (T.neighborFinset y) D d
      (fun x hx => miss x (comp y hy x hx))
    rw [card_neighborFinset_eq_degree] at e
    change (M y).card ≤ T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul,one_mul]
    omega
  have small (h : 2*(B.card-1) ≤ (∑ y ∈ B, (T.degree y-1))*d) :
      ∑ y ∈ B, cost y < (∑ y ∈ B, (T.degree y-1))*d := by
    rw [sum_mul]
    refine sum_lt_sum cap ?_
    obtain ⟨y,hy,hd,e⟩ := save h
    refine ⟨y,hy,?_⟩
    change (M y).card < T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul,one_mul]
    have hk := Nat.mul_le_mul_right d (show 2 ≤ T.degree y from hd)
    omega
  have all : ∀ y ∈ B, (F y).Nonempty := by
    intro y hy
    refine ⟨v,mem_sdiff.mpr ⟨mem_compl.mpr ?_,?_⟩⟩
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact (common x hx).ne e
    intro h
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hv).2 ((G.mem_neighborFinset _ _).mpr (common x (comp y hy x hx)))
  have full : ∃ y ∈ B, B.card ≤ (F y).card := by
    obtain ⟨y,hy,h⟩ := leaf
    have e := cap y hy
    rw [h] at e
    simp only [Nat.sub_self,zero_mul] at e
    exact ⟨y,hy, by have := avail y hy; omega⟩
  have rule (J : Finset W) (sub : J ⊆ B) (sj : 2 ≤ J.card) (lj : J.card < B.card)
      (lo : 2*(B.card-1) ≤ J.card*(B.card+1-J.card))
      (hi : J.card*(B.card+1-J.card) ≤ ∑ y ∈ B, cost y)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ cost y) : False := by
    have weak : (∑ y ∈ B, cost y) ≤ (∑ y ∈ B, (T.degree y-1))*d := by
      rw [sum_mul]
      exact sum_le_sum cap
    apply ban J sub sj lj (hi.trans_lt (small (lo.trans (hi.trans weak))))
      (fun y hy => (bad y hy).trans (cap y (sub hy)))
    intro y hy
    have e := bad y hy
    change B.card+1-J.card ≤ (M y).card-d at e
    change B.card+1-J.card+d ≤ (M y).card
    omega
  obtain ⟨g,gi,ok⟩ := match_profile B F cost avail rule all full
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (y : ↥B) (x : W) (_ : x ∈ A) (h : T.Adj y.val x) : G.Adj (g y) (f x) := by
    obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ok y)
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨x, (T.mem_neighborFinset _ _).mpr h,
      mem_sdiff.mpr ⟨hu,fun t => hn ((G.mem_neighborFinset _ _).mp t).symm⟩⟩
  obtain ⟨c,_⟩ := glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ok y)).1) compat
  exact ⟨c⟩

/-- The degree sequence on the large side alone can rule out a Hall defect.
The only edge-count input for the obstruction is the tree degree sum. -/
theorem of_no_profile {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    (space : Fintype.card W ≤ Fintype.card V)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card →
      J.card*(Aᶜ.card+1-J.card) < (A.card-1)*(Fintype.card V-Fintype.card W) →
      (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(Fintype.card V-Fintype.card W)) →
      J.card ≤ A.card-1 →
      (J.card = 2 → Aᶜ.card ≤ Fintype.card V-Fintype.card W ∨
        3*(Aᶜ.card-1) ≤ (A.card-1)*(Fintype.card V-Fintype.card W)) → False) : Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  let d := Fintype.card V - Fintype.card W
  let B := Aᶜ
  change A.card ≤ B.card at small
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have hs : Fintype.card V = Fintype.card W + d := by unfold d; omega
  have pos := Fintype.card_pos_iff.mpr ht.connected.nonempty
  by_cases large : 1 < A.card
  swap
  · apply side_of_slack ht A part space (by omega)
    rw [show A.card - 1 = 0 by omega,zero_mul]
    change 0 < B.card
    omega
  have bt : 1 < B.card := large.trans_le small
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (pos.trans_le space) med hi (by omega)
  let K := H.filter fun x => G.Adj x v
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥K)
    (by simpa only [Fintype.card_coe] using hv)
  let f (x : W) := if hx : x ∈ A then (j ⟨x,hx⟩).val else v
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f,dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  let U := A.image f
  have haveK : U ⊆ K := by
    intro t ht'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    rw [show f x = (j ⟨x,hx⟩).val from dif_pos hx]
    exact (j ⟨x,hx⟩).property
  have cU : U.card = A.card := card_image_of_injOn inj
  have cV : Uᶜ.card = B.card + d := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ d := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have e := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y e
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y e).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x e.symm).mpr hx⟩
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
  have excess : (∑ y ∈ B, (T.degree y - 1)) = A.card - 1 := by
    rw [sum_tsub_distrib B one,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
    omega
  have leaf : ∃ y ∈ B, T.degree y = 1 := by
    by_contra! bad
    have e : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, T.degree y :=
      sum_le_sum fun y hy => by have := one y hy; have := bad y hy; omega
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at e
    omega
  have bound (J : Finset W) (sub : J ⊆ B) (q : ℕ)
      (big : ∀ y ∈ J, q ≤ T.degree y - 1) : J.card * q ≤ A.card - 1 := by
    calc
      _ = ∑ _y ∈ J, q := (sum_const_nat (m := q) (fun _ _ => rfl)).symm
      _ ≤ ∑ y ∈ J, (T.degree y - 1) := sum_le_sum big
      _ ≤ ∑ y ∈ B, (T.degree y - 1) := sum_le_sum_of_subset sub
      _ = _ := excess
  have nonleaves (J : Finset W) (sub : J ⊆ B) (lj : J.card < B.card)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ (T.degree y-1)*d) : J.card ≤ A.card-1 := by
    rw [← Nat.mul_one J.card]
    apply bound J sub
    intro y hy
    have e := bad y hy
    by_contra! h
    rw [show T.degree y-1 = 0 by omega,zero_mul] at e
    omega
  let C := B.filter fun y => B.card-1 ≤ (T.degree y-1)*d
  have contained (J : Finset W) (sub : J ⊆ B) (two : J.card = 2)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ (T.degree y-1)*d) : J ⊆ C := by
    intro y hy
    exact mem_filter.mpr ⟨sub hy,by have := bad y hy; omega⟩
  by_cases special : d < B.card ∧ (A.card-1)*d < 3*(B.card-1) ∧ 2 ≤ C.card
  · obtain ⟨room,budget,many⟩ := special
    obtain ⟨y,hy,mi⟩ := exists_min_image C (fun z => T.degree z) (card_pos.mp (by omega))
    obtain ⟨yb,big⟩ := mem_filter.mp hy
    have q : 1 < T.degree y := by
      by_contra! h
      rw [show T.degree y-1 = 0 by omega,zero_mul] at big
      omega
    have low := bound C (filter_subset _ _) (T.degree y-1)
      (fun z hz => Nat.sub_le_sub_right (mi z hz) 1)
    have two : C.card = 2 := by
      by_contra! no
      have a := Nat.mul_le_mul_right (T.degree y-1) (show 3 ≤ C.card by omega)
      have b := Nat.mul_le_mul_right d (a.trans low)
      rw [Nat.mul_assoc] at b
      have := Nat.mul_le_mul_left 3 big
      omega
    rw [two] at low
    have nv : v ∉ U := fun h => (common v h).ne rfl
    have sub : T.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset bi yb
    obtain ⟨g,gi,ge,save⟩ := second_pivot (G := G) A (T.neighborFinset y) sub
      (by rw [card_neighborFinset_eq_degree]; omega) (by rwa [card_neighborFinset_eq_degree])
      U cU v nv B.card d bt room cV cap common
    have mem (x : W) (hx : x ∈ A) : g x ∈ U := ge ▸ mem_image_of_mem g hx
    apply finish_side A part g gi v (fun x hx => common _ (mem x hx)) d hs _ leaf
    · rw [excess,ge]
      intro J sj tj lj e bad miss
      apply ban J sj tj lj e bad (nonleaves J sj lj bad)
      intro pair
      have eq : J = C := eq_of_subset_of_card_le (contained J sj pair bad) (by omega)
      have yj : y ∈ J := eq.symm ▸ hy
      have key := miss y yj
      change ((T.neighborFinset y).biUnion fun x => Uᶜ \ G.neighborFinset (g x)).card + 2 ≤ Aᶜ.card+d at save
      omega
    · rw [ge]
      intro _
      refine ⟨y,yb,q,?_⟩
      rw [Nat.sub_mul,one_mul] at big
      omega
    rw [ge]
    exact fun x hx => cap _ (mem x hx)
  have choose : ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (2*(B.card-1) ≤ (A.card-1)*d →
        ∃ y ∈ B, 1 < T.degree y ∧
          ((T.neighborFinset y).biUnion fun x => D (g x)).card < T.degree y*d) := by
    by_cases eq : 2*(B.card-1) ≤ (A.card-1)*d
    swap
    · exact ⟨f,inj,rfl,fun h => (eq h).elim⟩
    obtain ⟨y,hy,deg⟩ : ∃ y ∈ B, 1 < T.degree y := by
      by_contra! bad
      have := sum_le_card_nsmul B (fun y => T.degree y) 1 bad
      rw [smul_eq_mul,mul_one] at this
      omega
    have sub : T.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset bi hy
    have sv : (A.biUnion fun x => D (f x)).card < A.card*d := by
      have hv' : v ∉ U := fun h => (common v h).ne rfl
      have sub' : (A.biUnion fun x => D (f x)) ⊆ Uᶜ.erase v := by
        intro t ht'
        obtain ⟨x,hx,h⟩ := mem_biUnion.mp ht'
        have a : G.Adj (f x) v := common _ (mem_image_of_mem f hx)
        exact mem_erase.mpr ⟨fun et => (mem_sdiff.mp h).2
          ((G.mem_neighborFinset _ _).mpr (et.symm ▸ a)),(mem_sdiff.mp h).1⟩
      have u := card_le_card sub'
      rw [card_erase_of_mem (mem_compl.mpr hv'),cV] at u
      rw [Nat.sub_mul,one_mul] at eq
      omega
    have big : 1 < (T.neighborFinset y).card := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨g,gi,ge,gs⟩ := align sub big f inj D d
      (fun x hx => cap (f x) (mem_image_of_mem f hx)) sv
    rw [card_neighborFinset_eq_degree] at gs
    exact ⟨g,gi,ge,fun _ => ⟨y,hy,deg,gs⟩⟩
  obtain ⟨g,gi,ge,gs⟩ := choose
  have mem (x : W) (hx : x ∈ A) : g x ∈ U := ge ▸ mem_image_of_mem g hx
  apply finish_side A part g gi v (fun x hx => common _ (mem x hx)) d hs _ leaf
  · rw [excess]
    intro J sj tj lj e bad _
    apply ban J sj tj lj e bad (nonleaves J sj lj bad)
    intro pair
    have many := card_le_card (contained J sj pair bad)
    change Aᶜ.card ≤ d ∨ 3*(Aᶜ.card-1) ≤ (A.card-1)*d
    change ¬ (d < Aᶜ.card ∧ (A.card-1)*d < 3*(Aᶜ.card-1) ∧ 2 ≤ C.card) at special
    omega
  · rw [excess, ge]
    exact gs
  · rw [ge]
    exact fun x hx => cap _ (mem x hx)

/-- Double the admissible product of side size minus one and spare positions.
At equality, align one fork of the tree with a saving pair of images. -/
theorem double_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    (space : Fintype.card W ≤ Fintype.card V)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card-1) * (Fintype.card V - Fintype.card W) ≤ 2*(Aᶜ.card-1)) :
    Nonempty (T.Copy G) := by
  classical
  apply of_no_profile ht A part small space med
  intro J _ hJ hj h _ _ _
  have u := Nat.mul_le_mul_right (Aᶜ.card-1-J.card) hJ
  rw [show Aᶜ.card+1-J.card = Aᶜ.card-1-J.card+2 by omega,Nat.mul_add] at h
  omega

/-- Three spare places suffice whenever the two colour classes differ in size. -/
theorem three_spare {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (smaller : A.card < Aᶜ.card)
    (space : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  classical
  apply of_no_profile ht A part smaller.le (by omega) med
  rw [show Fintype.card V - Fintype.card W = 3 by omega]
  intro J _ two lt mass _ few pair
  have many : 3 ≤ J.card := by
    by_contra! h
    have := pair (by omega)
    omega
  have u := Nat.mul_le_mul_right (Aᶜ.card-2-J.card) many
  rw [show Aᶜ.card+1-J.card = Aᶜ.card-2-J.card+3 by omega,Nat.mul_add] at mass
  omega

/-- The exact target restricted only by n ≤ k+3. -/
theorem two_spare (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases hn' : n ≤ k + 2
  · exact near_spanning n k hn hn' G med T ht
  obtain ⟨A,small,part⟩ := small_side ht
  apply double_slack ht A part small
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using med
  · simp only [Fintype.card_fin]
    rw [show n - (k+1) = 2 by omega]
    omega

end Cut
end CutSection

namespace ErdosSosCore

open SimpleGraph Finset

section TreeUtil

open Classical

lemma isTree_dist_eq_path_length {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {u v : W} {p : T.Walk u v} (hp : p.IsPath) : T.dist u v = p.length := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hle1 : q.bypass.length ≤ q.length := Walk.length_bypass_le_length q
  have hle2 : T.dist u v ≤ q.bypass.length := SimpleGraph.dist_le q.bypass
  have heq : q.bypass = p := (hT.existsUnique_path u v).unique q.bypass_isPath hp
  rw [heq] at hle1 hle2
  omega

lemma diam_le_edges {k : ℕ} (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    T.diam ≤ k := by
  have hediam : T.ediam ≤ (k : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
    have hlen : p.support.length ≤ Fintype.card (Fin (k + 1)) :=
      hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hlen
    calc T.edist u v ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
      _ ≤ (k : ℕ∞) := by exact_mod_cast (show p.length ≤ k by omega)
  have h := ENat.toNat_le_toNat hediam (by simp)
  simpa [SimpleGraph.diam] using h

lemma lift_walk_induce {W : Type*} {T : SimpleGraph W} {U : Set W}
    {u v : W} (p : T.Walk u v) (hp : ∀ z ∈ p.support, z ∈ U) :
    Nonempty ((T.induce U).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩) := by
  induction p with
  | nil => exact ⟨Walk.nil⟩
  | @cons a b c hab q ih =>
    have hq : ∀ z ∈ q.support, z ∈ U := fun z hz => hp z (List.mem_cons_of_mem a hz)
    obtain ⟨q'⟩ := ih hq
    exact ⟨Walk.cons (G := T.induce U) (v := ⟨b, hq b q.start_mem_support⟩) hab q'⟩

lemma isAcyclic_induce {W : Type*} {T : SimpleGraph W} (hA : T.IsAcyclic) (U : Set W) :
    (T.induce U).IsAcyclic := by
  intro u c hc
  let emb : (T.induce U) ↪g T := Embedding.induce U
  exact hA (c.map emb.toHom) (hc.map emb.injective)

lemma exists_leaf {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    ∃ l s : W, T.Adj l s ∧ ∀ w : W, T.Adj l w → w = s := by
  have hne : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨r0, _⟩ := hne
  have hne2 : (Finset.univ : Finset W).Nonempty := ⟨r0, Finset.mem_univ r0⟩
  obtain ⟨l, _, hl_max⟩ := Finset.exists_max_image Finset.univ (fun x => T.dist r0 x) hne2
  have hl_ne : l ≠ r0 := by
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne r0
    have hy_pos : 0 < T.dist r0 y := by
      have h0 : T.dist r0 y ≠ 0 := by
        intro h0
        exact hy ((hT.connected.dist_eq_zero_iff.mp h0).symm)
      omega
    have hl_pos : 0 < T.dist r0 l := lt_of_lt_of_le hy_pos (hl_max y (Finset.mem_univ y))
    intro hEq
    subst hEq
    simp at hl_pos
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r0 l
  have hpr : p.reverse.IsPath := hp.reverse
  cases hrev : p.reverse with
  | nil => exact False.elim (hl_ne rfl)
  | @cons _ s _ hls q =>
    have hq_path : q.IsPath := by
      rw [hrev] at hpr
      exact hpr.of_cons
    have hl_not_q : l ∉ q.support := by
      rw [hrev] at hpr
      exact (Walk.cons_isPath_iff hls q).mp hpr |>.2
    refine ⟨l, s, hls, fun w hlw => ?_⟩
    by_contra hws
    obtain ⟨qw, hqw, _⟩ := hT.existsUnique_path r0 w
    by_cases hmem : l ∈ qw.support
    · have htake : (qw.takeUntil l hmem).IsPath := hqw.takeUntil hmem
      have heq_take : qw.takeUntil l hmem = p :=
        (hT.existsUnique_path r0 l).unique htake hp
      have hlen_split := congrArg Walk.length (Walk.take_spec qw hmem)
      rw [Walk.length_append, heq_take] at hlen_split
      have hdrop_pos : 0 < (qw.dropUntil l hmem).length := by
        cases hdrop : qw.dropUntil l hmem with
        | nil => exact False.elim (T.ne_of_adj hlw rfl)
        | cons _ _ => simp
      have hdist_l : T.dist r0 l = p.length := isTree_dist_eq_path_length hT hp
      have hdist_w : T.dist r0 w = qw.length := isTree_dist_eq_path_length hT hqw
      have hle : T.dist r0 w ≤ T.dist r0 l := hl_max w (Finset.mem_univ w)
      omega
    · have hpath2 : (Walk.cons hlw qw.reverse).IsPath :=
        (Walk.cons_isPath_iff hlw qw.reverse).mpr ⟨hqw.reverse, by simpa [Walk.support_reverse] using hmem⟩
      have hpath2_rev : (Walk.cons hlw qw.reverse).reverse.IsPath := hpath2.reverse
      have heq_p : (Walk.cons hlw qw.reverse).reverse = p :=
        (hT.existsUnique_path r0 l).unique hpath2_rev hp
      have heq_rev : Walk.cons hlw qw.reverse = p.reverse := by
        rw [← heq_p, Walk.reverse_reverse]
      rw [hrev] at heq_rev
      have hsnd := congrArg Walk.snd heq_rev
      simp at hsnd
      exact hws hsnd

lemma walk_start_adj_of_ne {W : Type*} {T : SimpleGraph W} {u v : W}
    (q : T.Walk u v) (hne : u ≠ v) : ∃ w, T.Adj u w ∧ w ∈ q.support.tail := by
  cases q with
  | nil => exact False.elim (hne rfl)
  | @cons _ w _ huw q' => exact ⟨w, huw, by simp [Walk.support_cons, q'.start_mem_support]⟩

lemma induce_ne_leaf_isTree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {l s : W} (hls : T.Adj l s) (huniq : ∀ w, T.Adj l w → w = s) :
    (T.induce {x : W | x ≠ l}).IsTree := by
  let U : Set W := {x : W | x ≠ l}
  have : Nonempty U := ⟨⟨s, (T.ne_of_adj hls).symm⟩⟩
  refine ⟨⟨?_⟩, isAcyclic_induce hT.isAcyclic _⟩
  intro u v
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u.1 v.1
  have hnot : l ∉ p.support := by
    intro hmem
    have hspec := Walk.take_spec p hmem
    have hnodup : p.support.Nodup := hp.support_nodup
    rw [← hspec, Walk.support_append] at hnodup
    have hdisj := (List.nodup_append.mp hnodup).2.2
    have h1 : s ∈ (p.takeUntil l hmem).support := by
      obtain ⟨w1, hlw1, hw1m⟩ := walk_start_adj_of_ne (p.takeUntil l hmem).reverse (Ne.symm u.2)
      have hw1 : w1 = s := huniq w1 hlw1
      subst w1
      have : s ∈ (p.takeUntil l hmem).reverse.support := List.mem_of_mem_tail hw1m
      simpa [Walk.support_reverse] using this
    have h2 : s ∈ (p.dropUntil l hmem).support.tail := by
      obtain ⟨w2, hlw2, hw2m⟩ := walk_start_adj_of_ne (p.dropUntil l hmem) (Ne.symm v.2)
      have hw2 : w2 = s := huniq w2 hlw2
      subst w2
      exact hw2m
    exact hdisj s h1 s h2 rfl
  obtain ⟨p'⟩ := lift_walk_induce (U := {x : W | x ≠ l}) p (fun z hz hzl => hnot (hzl ▸ hz))
  exact ⟨p'⟩

lemma split_at_root {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    (hdeg : 2 ≤ (T.neighborFinset r).card) :
    ∃ (VA VB : Set W),
      r ∈ VA ∧ r ∈ VB ∧
      (∀ x, x ∈ VA ∨ x ∈ VB) ∧
      (∀ x, x ∈ VA → x ∈ VB → x = r) ∧
      (∀ x y, T.Adj x y → (x ∈ VA ∧ y ∈ VA) ∨ (x ∈ VB ∧ y ∈ VB)) ∧
      (T.induce VA).IsTree ∧ (T.induce VB).IsTree ∧
      2 ≤ Nat.card VA ∧ 2 ≤ Nat.card VB := by
  classical
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.neighborFinset r).card)
  have hrs : T.Adj r s := (T.mem_neighborFinset r s).mp hs
  have hrt : T.Adj r t := (T.mem_neighborFinset r t).mp ht
  let VA : Set W := {x | x = r ∨ ∃ p : T.Walk s x, r ∉ p.support}
  let VB : Set W := {x | x = r ∨ ¬ ∃ p : T.Walk s x, r ∉ p.support}
  have hrA : r ∈ VA := Or.inl rfl
  have hrB : r ∈ VB := Or.inl rfl
  have hsA : s ∈ VA := Or.inr ⟨Walk.nil, by simp [(T.ne_of_adj hrs)]⟩
  have ht_not_A : ¬ ∃ p : T.Walk s t, r ∉ p.support := by
    rintro ⟨p, hp⟩
    have hq_not : r ∉ p.toPath.1.support := fun hm => hp (Walk.support_toPath_subset_support p hm)
    have hpath1 : (Walk.cons hrs p.toPath.1).IsPath :=
      (Walk.cons_isPath_iff hrs p.toPath.1).mpr ⟨p.toPath.2, hq_not⟩
    have hpath2 : (Walk.cons hrt Walk.nil).IsPath :=
      (Walk.cons_isPath_iff hrt Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hrt]⟩
    have heq := (hT.existsUnique_path r t).unique hpath1 hpath2
    have hsnd := congrArg Walk.snd heq
    simp at hsnd
    exact hst hsnd
  have htB : t ∈ VB := Or.inr ht_not_A
  have hunion : ∀ x, x ∈ VA ∨ x ∈ VB := fun x => by
    by_cases h : ∃ p : T.Walk s x, r ∉ p.support
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hinter : ∀ x, x ∈ VA → x ∈ VB → x = r := fun x hxA hxB => by
    rcases hxA with rfl | h1
    · rfl
    · rcases hxB with rfl | h2
      · rfl
      · exact False.elim (h2 h1)
  have hedge : ∀ x y, T.Adj x y → (x ∈ VA ∧ y ∈ VA) ∨ (x ∈ VB ∧ y ∈ VB) := by
    intro x y hxy
    by_cases hxr : x = r
    · subst hxr
      rcases hunion y with hyA | hyB
      · exact Or.inl ⟨hrA, hyA⟩
      · exact Or.inr ⟨hrB, hyB⟩
    · by_cases hyr : y = r
      · subst hyr
        rcases hunion x with hxA | hxB
        · exact Or.inl ⟨hxA, hrA⟩
        · exact Or.inr ⟨hxB, hrB⟩
      · by_cases hx : ∃ p : T.Walk s x, r ∉ p.support
        · obtain ⟨p, hp⟩ := hx
          have hy : ∃ q : T.Walk s y, r ∉ q.support :=
            ⟨p.concat hxy, by
              rw [Walk.support_concat]
              intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hp h1
              · simp [Ne.symm hyr] at h2⟩
          exact Or.inl ⟨Or.inr ⟨p, hp⟩, Or.inr hy⟩
        · have hy : ¬ ∃ q : T.Walk s y, r ∉ q.support := by
            rintro ⟨q, hq⟩
            apply hx
            refine ⟨q.concat hxy.symm, ?_⟩
            rw [Walk.support_concat]
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hq h1
            · simp [Ne.symm hxr] at h2
          exact Or.inr ⟨Or.inr hx, Or.inr hy⟩
  have hATree : (T.induce VA).IsTree := by
    have : Nonempty VA := ⟨⟨r, hrA⟩⟩
    refine ⟨⟨?_⟩, isAcyclic_induce hT.isAcyclic VA⟩
    have hreach_r : ∀ x : VA, (T.induce VA).Reachable ⟨r, hrA⟩ x := by
      intro ⟨x, hx⟩
      rcases hx with rfl | ⟨p, hp⟩
      · exact Reachable.refl _
      · have hpA : ∀ z ∈ p.support, z ∈ VA := by
          intro z hz
          exact Or.inr ⟨p.takeUntil z hz, fun hm => hp (Walk.support_takeUntil_subset_support p hz hm)⟩
        obtain ⟨p'⟩ := lift_walk_induce p hpA
        exact ⟨Walk.cons (G := T.induce VA) (v := ⟨s, hsA⟩) hrs p'⟩
    intro u v
    exact (hreach_r u).symm.trans (hreach_r v)
  have hBTree : (T.induce VB).IsTree := by
    have : Nonempty VB := ⟨⟨r, hrB⟩⟩
    refine ⟨⟨?_⟩, isAcyclic_induce hT.isAcyclic VB⟩
    have hreach_r : ∀ x : VB, (T.induce VB).Reachable ⟨r, hrB⟩ x := by
      intro ⟨x, hx⟩
      rcases hx with rfl | hx_not
      · exact Reachable.refl _
      · obtain ⟨p, hp, _⟩ := hT.existsUnique_path r x
        have hpB : ∀ z ∈ p.support, z ∈ VB := by
          intro z hz
          by_cases hzr : z = r
          · exact Or.inl hzr
          · right
            rintro ⟨q, hq⟩
            apply hx_not
            have hdrop_not : r ∉ (p.dropUntil z hz).support := by
              intro hrm
              have hspec := Walk.take_spec p hz
              have hnodup := hp.support_nodup
              rw [← hspec, Walk.support_append] at hnodup
              have hdisj := (List.nodup_append.mp hnodup).2.2
              have hr_tail : r ∈ (p.dropUntil z hz).support.tail := by
                cases hd : p.dropUntil z hz with
                | nil =>
                  rw [hd] at hrm
                  simp [Ne.symm hzr] at hrm
                | cons _ q2 =>
                  rw [hd] at hrm
                  rcases List.mem_cons.mp hrm with hrz | h2
                  · exact False.elim (hzr hrz.symm)
                  · simpa [Walk.support_cons] using h2
              exact hdisj r (p.takeUntil z hz).start_mem_support r hr_tail rfl
            refine ⟨q.append (p.dropUntil z hz), ?_⟩
            rw [Walk.support_append]
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hq h1
            · exact hdrop_not (List.mem_of_mem_tail h2)
        obtain ⟨p'⟩ := lift_walk_induce p hpB
        exact ⟨p'⟩
    intro u v
    exact (hreach_r u).symm.trans (hreach_r v)
  have hcardA : 2 ≤ Nat.card VA := by
    have hnt : Nontrivial VA := ⟨⟨r, hrA⟩, ⟨s, hsA⟩, fun h => T.ne_of_adj hrs (congrArg Subtype.val h)⟩
    have : 1 < Fintype.card VA := Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card]
    omega
  have hcardB : 2 ≤ Nat.card VB := by
    have hnt : Nontrivial VB := ⟨⟨r, hrB⟩, ⟨t, htB⟩, fun h => T.ne_of_adj hrt (congrArg Subtype.val h)⟩
    have : 1 < Fintype.card VB := Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card]
    omega
  exact ⟨VA, VB, hrA, hrB, hunion, hinter, hedge, hATree, hBTree, hcardA, hcardB⟩

end TreeUtil

namespace ErdosSos

open Classical

private def IsJumping {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  G.Adj (π ⟨0, hn⟩) (π j) ∧
    ∃ f : T.Copy G, f r = π ⟨0, hn⟩ ∧ ∀ x : W, x ≠ r → (π.symm (f x)).val < j.val

private def IsSpanning {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  G.Adj (π ⟨0, hn⟩) (π j) ∧
    ∃ f : T.Copy G, f r = π j ∧ ∀ x : W, x ≠ r → 0 < (π.symm (f x)).val ∧ (π.symm (f x)).val < j.val

private noncomputable def jumpCount {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => IsJumping hn G T r π j).card

private noncomputable def spanCount {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => IsSpanning hn G T r π j).card

lemma isJumping_swap_iff {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    IsJumping hn G T r (π * Equiv.swap ⟨0, hn⟩ j) j ↔ IsSpanning hn G T r π j := by
  let v0 : Fin n := ⟨0, hn⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap v0 j
  have h0 : (π * sw) v0 = π j := by simp [sw, v0]
  have hj : (π * sw) j = π v0 := by simp [sw, v0]
  have hsymm : ∀ u, (π * sw).symm u = sw (π.symm u) := by
    intro u
    simp [sw, Equiv.Perm.mul_def]
  constructor
  · rintro ⟨hadj, f, hfr, hbound⟩
    rw [h0, hj] at hadj
    rw [h0] at hfr
    refine ⟨hadj.symm, f, hfr, fun x hxr => ?_⟩
    have hlt := hbound x hxr
    rw [hsymm] at hlt
    have hne_j : π.symm (f x) ≠ j := by
      intro heq
      have : f x = π j := by rw [← heq, Equiv.apply_symm_apply]
      exact hxr (f.injective (this.trans hfr.symm))
    have hne_0 : π.symm (f x) ≠ v0 := by
      intro heq
      rw [heq] at hlt
      simp [sw] at hlt
    have hfix : sw (π.symm (f x)) = π.symm (f x) :=
      Equiv.swap_apply_of_ne_of_ne hne_0 hne_j
    rw [hfix] at hlt
    exact ⟨Nat.pos_of_ne_zero (fun hz => hne_0 (Fin.ext hz)), hlt⟩
  · rintro ⟨hadj, f, hfr, hbound⟩
    refine ⟨by rw [h0, hj]; exact hadj.symm, f, by rw [h0]; exact hfr, fun x hxr => ?_⟩
    obtain ⟨hpos, hlt⟩ := hbound x hxr
    rw [hsymm]
    have hne_0 : π.symm (f x) ≠ v0 := fun heq => by simp [v0, heq] at hpos
    have hne_j : π.symm (f x) ≠ j := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    rw [Equiv.swap_apply_of_ne_of_ne hne_0 hne_j]
    exact hlt

lemma sum_spanCount_eq_sum_jumpCount {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    {W : Type} (T : SimpleGraph W) (r : W) :
    ∑ π : Equiv.Perm (Fin n), spanCount hn G T r π =
      ∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π := by
  simp only [spanCount, jumpCount, Finset.card_filter]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun j _ => ?_
  have hstep :
      ∑ π : Equiv.Perm (Fin n), (if IsSpanning hn G T r π j then 1 else 0) =
      ∑ π : Equiv.Perm (Fin n), (if IsJumping hn G T r (π * Equiv.swap ⟨0, hn⟩ j) j then 1 else 0) :=
    Finset.sum_congr rfl fun π _ => by simp only [isJumping_swap_iff]
  rw [hstep]
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap ⟨0, hn⟩ j))
    (fun π => if IsJumping hn G T r π j then 1 else 0)

lemma sum_deg_perm {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ π : Equiv.Perm (Fin n), G.degree (π ⟨0, hn⟩) =
      (n - 1).factorial * ∑ v : Fin n, G.degree v := by
  let v0 : Fin n := ⟨0, hn⟩
  have hfib_eq : ∀ v : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v0).card := by
    intro v
    refine Finset.card_bij (fun π _ => Equiv.swap v0 v * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨Equiv.swap v0 v * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.Perm.mul_apply, hπ]
  have hcard0 :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v0).card = (n - 1).factorial := by
    have htot :
        ∑ v : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v).card =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := (Finset.univ : Finset (Fin n))) (g := fun π : Equiv.Perm (Fin n) => π v0)
      simpa using this
    have hconst :
        ∑ v : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v).card =
          n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v0).card := by
      calc ∑ v : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v).card
          = ∑ _v : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v0).card :=
            Finset.sum_congr rfl fun v _ => hfib_eq v
        _ = n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π v0 = v0).card := by
            simp
    rw [hconst, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
    have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
    exact Nat.mul_left_cancel (by omega : 0 < n) (htot.trans hfac.symm)
  have hdecomp :
      ∑ π : Equiv.Perm (Fin n), G.degree (π v0) =
        ∑ v : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v0 = v),
          G.degree (π v0) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hdecomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcongr :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v0 = v), G.degree (π v0) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π v0 = v), G.degree v :=
    Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, hfib_eq v, hcard0]

private def revPerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun x := if h : x.val = 0 then ⟨0, by omega⟩ else ⟨n - x.val, by omega⟩
  invFun x := if h : x.val = 0 then ⟨0, by omega⟩ else ⟨n - x.val, by omega⟩
  left_inv x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · ext; simp [h0]
    · have h1 : n - x.val ≠ 0 := by omega
      ext; simp [h0, h1]; omega
  right_inv x := by
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · ext; simp [h0]
    · have h1 : n - x.val ≠ 0 := by omega
      ext; simp [h0, h1]; omega

lemma revPerm_zero {n : ℕ} (hn : 2 ≤ n) :
    revPerm hn ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [revPerm]

lemma revPerm_pos {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : 0 < x.val) :
    (revPerm hn x).val = n - x.val := by
  have h0 : x.val ≠ 0 := by omega
  simp [revPerm, h0]

private def cutFlip {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (_hin : i ≤ n - 1) : Equiv.Perm (Fin n) where
  toFun a :=
    if h0 : a.val = 0 then ⟨0, by omega⟩
    else if h1 : a.val ≤ n - i then ⟨n - a.val, by omega⟩
    else ⟨a.val - (n - i), by omega⟩
  invFun b :=
    if h0 : b.val = 0 then ⟨0, by omega⟩
    else if h1 : b.val < i then ⟨b.val + (n - i), by omega⟩
    else ⟨n - b.val, by omega⟩
  left_inv a := by
    have ha := a.isLt
    by_cases h0 : a.val = 0
    · ext; simp [h0]
    · by_cases h1 : a.val ≤ n - i
      · have h2 : n - a.val ≠ 0 := by omega
        have h3 : ¬ (n - a.val < i) := by omega
        ext; simp [h0, h1, h2, h3]; omega
      · have h2 : a.val - (n - i) ≠ 0 := by omega
        have h3 : a.val - (n - i) < i := by omega
        ext; simp [h0, h1, h2, h3]; omega
  right_inv b := by
    have hb := b.isLt
    by_cases h0 : b.val = 0
    · ext; simp [h0]
    · by_cases h1 : b.val < i
      · have h3 : ¬ (b.val + (n - i) ≤ n - i) := by omega
        ext; simp [h0, h1, h3]
      · have h2 : n - b.val ≠ 0 := by omega
        have h3 : n - b.val ≤ n - i := by omega
        ext; simp [h0, h1, h2, h3]; omega

lemma cutFlip_zero {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    cutFlip hn i hi1 hin ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [cutFlip]

lemma cutFlip_symm_zero {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (cutFlip hn i hi1 hin).symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [cutFlip]

lemma cutFlip_symm_lt {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {b : Fin n} (hb0 : 0 < b.val) (hbi : b.val < i) :
    ((cutFlip hn i hi1 hin).symm b).val = b.val + (n - i) := by
  have h0 : b.val ≠ 0 := by omega
  simp [cutFlip, h0, hbi]

lemma cutFlip_symm_ge {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {b : Fin n} (hbi : i ≤ b.val) :
    ((cutFlip hn i hi1 hin).symm b).val = n - b.val := by
  have h0 : b.val ≠ 0 := by omega
  have hlt : ¬ (b.val < i) := by omega
  simp [cutFlip, h0, hlt]

lemma cutFlip_le {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {a : Fin n} (ha0 : 0 < a.val) (ha1 : a.val ≤ n - i) :
    (cutFlip hn i hi1 hin a).val = n - a.val := by
  have h0 : a.val ≠ 0 := by omega
  simp [cutFlip, h0, ha1]

theorem sum_jumpCount_ge {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (_hm : Fintype.card W = m)
      (T : SimpleGraph W) (_hT : T.IsTree) (r : W),
      (n - 1).factorial * (∑ v : Fin n, G.degree v) ≤
        (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) + (m - 1) * n.factorial := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ hm T hT r
    by_cases hn1 : n = 1
    · subst hn1
      have hdeg0 : ∀ v : Fin 1, G.degree v = 0 := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact G.ne_of_adj ((G.mem_neighborFinset v w).mp hw) (Subsingleton.elim v w)
      simp
    have hn2 : 2 ≤ n := by omega
    have hm_pos : 1 ≤ m := by
      have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    by_cases hm1 : m = 1
    · subst hm1
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hcnt : ∀ π : Equiv.Perm (Fin n), jumpCount hn G T r π = G.degree (π ⟨0, hn⟩) := by
        intro π
        unfold jumpCount
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
        · intro j hj
          have hJ := (Finset.mem_filter.mp hj).2
          exact (G.mem_neighborFinset _ _).mpr hJ.1
        · intro j₁ _ j₂ _ h
          exact π.injective h
        · intro u hu
          have hadj : G.Adj (π ⟨0, hn⟩) u := (G.mem_neighborFinset _ _).mp hu
          refine ⟨π.symm u, ?_, Equiv.apply_symm_apply π u⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rwa [Equiv.apply_symm_apply]
          · refine ⟨⟨⟨fun _ => π ⟨0, hn⟩, fun {a b} hab =>
              False.elim (T.ne_of_adj hab (Subsingleton.elim a b))⟩,
              fun _ _ _ => Subsingleton.elim _ _⟩, rfl, fun x hxr =>
              False.elim (hxr (Subsingleton.elim x r))⟩
      simp only [hcnt, Nat.sub_self, zero_mul, add_zero]
      exact (sum_deg_perm hn G).symm.le
    have hm2 : 2 ≤ m := by omega
    have hdeg_pos : 0 < (T.neighborFinset r).card := by
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne r
      obtain ⟨p, _, _⟩ := hT.existsUnique_path r y
      cases p with
      | nil => exact False.elim (hy rfl)
      | @cons _ s _ hrs _ =>
        exact Finset.card_pos.mpr ⟨s, (T.mem_neighborFinset r s).mpr hrs⟩
    by_cases hdeg1 : (T.neighborFinset r).card = 1
    · obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hdeg1
      have hrs : T.Adj r s := (T.mem_neighborFinset r s).mp (by rw [hs_eq]; simp)
      have huniq : ∀ w, T.Adj r w → w = s := by
        intro w hrw
        have hw : w ∈ ({s} : Finset W) := by rw [← hs_eq]; exact (T.mem_neighborFinset r w).mpr hrw
        exact Finset.mem_singleton.mp hw
      let U : Set W := {x | x ≠ r}
      let A := T.induce U
      have hATree : A.IsTree := induce_ne_leaf_isTree hT hrs huniq
      let s' : U := ⟨s, (T.ne_of_adj hrs).symm⟩
      have hcardU : Fintype.card U = m - 1 := by
        rw [Fintype.card_subtype]
        have h2 : (Finset.univ.filter fun x : W => x ∈ U) = Finset.univ.erase r := by
          ext x; simp [U, Finset.mem_erase]
        rw [h2, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hm]
      have hIH := ih (m - 1) (by omega) hcardU A hATree s'
      rw [← sum_spanCount_eq_sum_jumpCount hn G A s'] at hIH
      have hpt : ∀ π : Equiv.Perm (Fin n),
          spanCount hn G A s' π ≤ jumpCount hn G T r π + 1 := by
        intro π
        let Sπ := Finset.univ.filter fun j : Fin n => IsSpanning hn G A s' π j
        by_cases hne : Sπ.Nonempty
        · let j0 := Sπ.min' hne
          have hj0_mem : j0 ∈ Sπ := Finset.min'_mem Sπ hne
          obtain ⟨hadj0, f0, hf0s, hf0b⟩ := (Finset.mem_filter.mp hj0_mem).2
          have hsub : Sπ.erase j0 ⊆ Finset.univ.filter (fun j : Fin n => IsJumping hn G T r π j) := by
            intro j hj
            rcases Finset.mem_erase.mp hj with ⟨hjj0, hjS⟩
            have hj0_le : j0 ≤ j := Finset.min'_le Sπ j hjS
            have hj0_lt : j0.val < j.val := lt_of_le_of_ne hj0_le (fun heq => hjj0 (Fin.ext heq.symm))
            obtain ⟨hadj_j, _⟩ := (Finset.mem_filter.mp hjS).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, hadj_j, ?_⟩
            let f' : W → Fin n := fun x => if hx : x = r then π ⟨0, hn⟩ else f0 ⟨x, hx⟩
            have hf'_inj : Function.Injective f' := by
              intro x y hxy
              by_cases hxr : x = r <;> by_cases hyr : y = r
              · exact hxr.trans hyr.symm
              · simp only [f', hxr, hyr, dite_true, dite_false] at hxy
                by_cases hys : y = s
                · subst hys
                  have heq0 : π ⟨0, hn⟩ = π j0 := hxy.trans hf0s
                  have hj00 : ⟨0, hn⟩ = j0 := π.injective heq0
                  rw [← hj00] at hadj0
                  exact False.elim (G.ne_of_adj hadj0 rfl)
                · have hpos := (hf0b ⟨y, hyr⟩ (fun h => hys (congrArg Subtype.val h))).1
                  rw [← hxy, Equiv.symm_apply_apply] at hpos
                  simp at hpos
              · simp only [f', hxr, hyr, dite_true, dite_false] at hxy
                by_cases hxs : x = s
                · subst hxs
                  have heq0 : π j0 = π ⟨0, hn⟩ := hf0s.symm.trans hxy
                  have hj00 : j0 = ⟨0, hn⟩ := π.injective heq0
                  rw [hj00] at hadj0
                  exact False.elim (G.ne_of_adj hadj0 rfl)
                · have hpos := (hf0b ⟨x, hxr⟩ (fun h => hxs (congrArg Subtype.val h))).1
                  rw [hxy, Equiv.symm_apply_apply] at hpos
                  simp at hpos
              · simp only [f', hxr, hyr, dite_false] at hxy
                exact congrArg Subtype.val (f0.injective hxy)
            have hf'_map : ∀ {x y : W}, T.Adj x y → G.Adj (f' x) (f' y) := by
              intro x y hxy
              by_cases hxr : x = r
              · subst hxr
                have hys : y = s := huniq y hxy
                subst hys
                simp only [f', dite_true, (T.ne_of_adj hrs).symm, dite_false]
                change G.Adj (π ⟨0, hn⟩) (f0 s')
                rwa [hf0s]
              · by_cases hyr : y = r
                · subst hyr
                  have hxs : x = s := huniq x hxy.symm
                  subst hxs
                  simp only [f', dite_true, (T.ne_of_adj hrs).symm, dite_false]
                  change G.Adj (f0 s') (π ⟨0, hn⟩)
                  rw [hf0s]
                  exact hadj0.symm
                · simp only [f', hxr, hyr, dite_false]
                  exact f0.toHom.map_rel hxy
            refine ⟨⟨⟨f', hf'_map⟩, hf'_inj⟩, by simp [f'], fun x hxr => ?_⟩
            change (π.symm (f' x)).val < j.val
            simp only [f', hxr, dite_false]
            by_cases hxs : x = s
            · subst hxs
              change (π.symm (f0 s')).val < j.val
              rw [hf0s, Equiv.symm_apply_apply]
              exact hj0_lt
            · have hlt0 := (hf0b ⟨x, hxr⟩ (fun h => hxs (congrArg Subtype.val h))).2
              omega
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hj0_mem] at hcard_le
          have hposS : 1 ≤ Sπ.card := Finset.card_pos.mpr hne
          change Sπ.card ≤ jumpCount hn G T r π + 1
          unfold jumpCount
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          change Sπ.card ≤ jumpCount hn G T r π + 1
          rw [hne, Finset.card_empty]
          omega
      have hsum_le :
          ∑ π : Equiv.Perm (Fin n), spanCount hn G A s' π ≤
            (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) + n.factorial := by
        calc ∑ π : Equiv.Perm (Fin n), spanCount hn G A s' π
            ≤ ∑ π : Equiv.Perm (Fin n), (jumpCount hn G T r π + 1) :=
              Finset.sum_le_sum fun π _ => hpt π
          _ = (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) + n.factorial := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hm_eq : (m - 1 - 1) + 1 = m - 1 := by omega
      calc (n - 1).factorial * ∑ v : Fin n, G.degree v
          ≤ (∑ π : Equiv.Perm (Fin n), spanCount hn G A s' π) + (m - 1 - 1) * n.factorial := hIH
        _ ≤ ((∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) + n.factorial) +
              (m - 1 - 1) * n.factorial := Nat.add_le_add_right hsum_le _
        _ = (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) + (m - 1) * n.factorial := by
              have : n.factorial + (m - 1 - 1) * n.factorial = (m - 1) * n.factorial := by
                calc n.factorial + (m - 1 - 1) * n.factorial
                    = 1 * n.factorial + (m - 1 - 1) * n.factorial := by rw [one_mul]
                  _ = ((m - 1 - 1) + 1) * n.factorial := by ring
                  _ = (m - 1) * n.factorial := by rw [hm_eq]
              omega
    · have hdeg2 : 2 ≤ (T.neighborFinset r).card := by omega
      obtain ⟨VA, VB, hrA, hrB, hunion, hinter, hedge, hATree, hBTree, hcardA2, hcardB2⟩ :=
        split_at_root hT r hdeg2
      let A := T.induce VA
      let B := T.induce VB
      let rA : VA := ⟨r, hrA⟩
      let rB : VB := ⟨r, hrB⟩
      have hcardAB : Fintype.card VA + Fintype.card VB = m + 1 := by
        let fA := Finset.univ.filter fun x : W => x ∈ VA
        let fB := Finset.univ.filter fun x : W => x ∈ VB
        have hAeq : Fintype.card VA = fA.card := Fintype.card_subtype _
        have hBeq : Fintype.card VB = fB.card := Fintype.card_subtype _
        rw [hAeq, hBeq, ← Finset.card_union_add_card_inter]
        have hu : fA ∪ fB = Finset.univ := by
          ext x; simp [fA, fB, hunion x]
        have hi : fA ∩ fB = {r} := by
          ext x
          simp only [fA, fB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => hinter x h1 h2, fun h => h ▸ ⟨hrA, hrB⟩⟩
        rw [hu, hi, Finset.card_univ, Finset.card_singleton, hm]
      have hcA_ge : 2 ≤ Fintype.card VA := by simpa [Nat.card_eq_fintype_card] using hcardA2
      have hcB_ge : 2 ≤ Fintype.card VB := by simpa [Nat.card_eq_fintype_card] using hcardB2
      have hIHA := ih (Fintype.card VA) (by omega) rfl A hATree rA
      have hIHB := ih (Fintype.card VB) (by omega) rfl B hBTree rB
      let rev := revPerm hn2
      let Lset (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
        Finset.univ.filter fun j : Fin n => IsJumping hn G A rA π j
      let Rset (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
        Finset.univ.filter fun j : Fin n => IsJumping hn G B rB (π * rev) (rev j)
      have hRcard : ∀ π : Equiv.Perm (Fin n), (Rset π).card = jumpCount hn G B rB (π * rev) := by
        intro π
        unfold jumpCount Rset
        refine Finset.card_bij (fun j _ => rev j) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h
          exact rev.injective h
        · intro j hj
          refine ⟨rev.symm j, ?_, Equiv.apply_symm_apply rev j⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2
      have hsumR : ∑ π : Equiv.Perm (Fin n), (Rset π).card =
          ∑ π : Equiv.Perm (Fin n), jumpCount hn G B rB π := by
        simp only [hRcard]
        exact Equiv.sum_comp (Equiv.mulRight rev) (jumpCount hn G B rB)
      have hLR_pt : ∀ π : Equiv.Perm (Fin n),
          (Lset π).card + (Rset π).card ≤ (Lset π ∩ Rset π).card + G.degree (π ⟨0, hn⟩) := by
        intro π
        rw [← Finset.card_inter_add_card_union]
        have hun_sub : (Lset π ∪ Rset π).card ≤ G.degree (π ⟨0, hn⟩) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : (Lset π ∪ Rset π).image π ⊆ G.neighborFinset (π ⟨0, hn⟩) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
            rw [G.mem_neighborFinset]
            rcases Finset.mem_union.mp hj with hL | hR
            · exact (Finset.mem_filter.mp hL).2.1
            · have h1 := (Finset.mem_filter.mp hR).2.1
              have hrev0 : rev ⟨0, hn⟩ = ⟨0, hn⟩ := revPerm_zero hn2
              have hrev_inv : rev (rev j) = j := by
                have h2 : rev.symm = rev := rfl
                exact Equiv.apply_symm_apply rev j
              simpa [Equiv.Perm.mul_apply, hrev0, hrev_inv] using h1
          calc (Lset π ∪ Rset π).card
              = ((Lset π ∪ Rset π).image π).card := (Finset.card_image_of_injective _ π.injective).symm
            _ ≤ (G.neighborFinset (π ⟨0, hn⟩)).card := Finset.card_le_card hsub
        omega
      -- Cut-and-flip bijection Φ
      let HasTailB (π : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
        ∃ g : B.Copy G, g rB = π ⟨0, hn⟩ ∧ ∀ y : VB, y ≠ rB → i ≤ (π.symm (g y)).val
      let HasHeadB (σ : Equiv.Perm (Fin n)) (l : ℕ) : Prop :=
        ∃ g : B.Copy G, g rB = σ ⟨0, hn⟩ ∧ ∀ y : VB, y ≠ rB → (σ.symm (g y)).val ≤ l
      let tailSet (π : Equiv.Perm (Fin n)) : Finset ℕ :=
        (Finset.Icc 1 (n - 1)).filter (HasTailB π)
      let headSet (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
        (Finset.Icc 1 (n - 1)).filter (HasHeadB σ)
      let iMax (π : Equiv.Perm (Fin n)) : ℕ :=
        if h : (tailSet π).Nonempty then (tailSet π).max' h else 1
      let mMin (σ : Equiv.Perm (Fin n)) : ℕ :=
        if h : (headSet σ).Nonempty then (headSet σ).min' h else n - 1
      have hiMax_bounds : ∀ π, 1 ≤ iMax π ∧ iMax π ≤ n - 1 := by
        intro π
        dsimp only [iMax]
        split_ifs with h
        · exact Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
        · omega
      have hmMin_bounds : ∀ σ, 1 ≤ mMin σ ∧ mMin σ ≤ n - 1 := by
        intro σ
        dsimp only [mMin]
        split_ifs with h
        · exact Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
        · omega
      let Phi (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
        π * cutFlip hn2 (iMax π) (hiMax_bounds π).1 (hiMax_bounds π).2
      let Psi (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
        σ * (cutFlip hn2 (n - mMin σ) (by have := hmMin_bounds σ; omega)
          (by have := hmMin_bounds σ; omega)).symm
      have hmMin_Phi : ∀ π, mMin (Phi π) = n - iMax π := by
        intro π
        let i0 := iMax π
        have hi01 : 1 ≤ i0 := (hiMax_bounds π).1
        have hi0n : i0 ≤ n - 1 := (hiMax_bounds π).2
        let τ := cutFlip hn2 i0 hi01 hi0n
        have hPhi_eq : Phi π = π * τ := rfl
        have hPhi0 : (Phi π) ⟨0, hn⟩ = π ⟨0, hn⟩ := by
          rw [hPhi_eq, Equiv.Perm.mul_apply, cutFlip_zero hn2 i0 hi01 hi0n]
        by_cases hne : (tailSet π).Nonempty
        · have hi0_mem : i0 ∈ tailSet π := by
            change iMax π ∈ tailSet π
            simp only [iMax, hne, dite_true]
            exact Finset.max'_mem _ hne
          have htail0 : HasTailB π i0 := (Finset.mem_filter.mp hi0_mem).2
          have hhead_mem : n - i0 ∈ headSet (Phi π) := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            obtain ⟨g, hgr, hgb⟩ := htail0
            refine ⟨g, by rw [hPhi0]; exact hgr, fun y hy => ?_⟩
            have hge := hgb y hy
            have hsymm : (Phi π).symm (g y) = τ.symm (π.symm (g y)) := by
              rw [hPhi_eq]; simp [Equiv.Perm.mul_def]
            rw [hsymm, cutFlip_symm_ge hn2 i0 hi01 hi0n hge]
            omega
          have hne_head : (headSet (Phi π)).Nonempty := ⟨n - i0, hhead_mem⟩
          have hmin_le : mMin (Phi π) ≤ n - i0 := by
            dsimp only [mMin]
            rw [dif_pos hne_head]
            exact Finset.min'_le _ _ hhead_mem
          have hle_min : n - i0 ≤ mMin (Phi π) := by
            by_contra hlt
            push Not at hlt
            have hm_mem : mMin (Phi π) ∈ headSet (Phi π) := by
              dsimp only [mMin]
              rw [dif_pos hne_head]
              exact Finset.min'_mem _ hne_head
            have hm_b := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
            obtain ⟨g, hgr, hgb⟩ := (Finset.mem_filter.mp hm_mem).2
            have htail_big : HasTailB π (n - mMin (Phi π)) := by
              refine ⟨g, by rwa [hPhi0] at hgr, fun y hy => ?_⟩
              have hle_m := hgb y hy
              have hpos_a : 0 < ((Phi π).symm (g y)).val := by
                by_contra hz
                have ha0 : (Phi π).symm (g y) = ⟨0, hn⟩ := Fin.ext (show ((Phi π).symm (g y)).val = 0 by omega)
                have hgy : g y = (Phi π) ⟨0, hn⟩ := by rw [← ha0, Equiv.apply_symm_apply]
                exact hy (g.injective (hgy.trans hgr.symm))
              have hlt_ni : ((Phi π).symm (g y)).val ≤ n - i0 := by omega
              have hpi : π.symm (g y) = τ ((Phi π).symm (g y)) := by
                rw [hPhi_eq]; simp [Equiv.Perm.mul_def]
              rw [hpi, cutFlip_le hn2 i0 hi01 hi0n hpos_a hlt_ni]
              omega
            have hmem_big : n - mMin (Phi π) ∈ tailSet π :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htail_big⟩
            have hle_i0 : n - mMin (Phi π) ≤ i0 := by
              change n - mMin (Phi π) ≤ iMax π
              simp only [iMax, hne, dite_true]
              exact Finset.le_max' _ _ hmem_big
            omega
          omega
        · have hi0_eq : i0 = 1 := by simp [i0, iMax, hne]
          have hhead_empty : ¬ (headSet (Phi π)).Nonempty := by
            rintro ⟨l, hl⟩
            obtain ⟨g, hgr, _⟩ := (Finset.mem_filter.mp hl).2
            have htail1 : HasTailB π 1 := by
              refine ⟨g, by rwa [hPhi0] at hgr, fun y hy => ?_⟩
              by_contra hlt1
              have hz : π.symm (g y) = ⟨0, hn⟩ := Fin.ext (show (π.symm (g y)).val = 0 by omega)
              have hgy : g y = π ⟨0, hn⟩ := by rw [← hz, Equiv.apply_symm_apply]
              rw [hPhi0] at hgr
              exact hy (g.injective (hgy.trans hgr.symm))
            exact hne ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, htail1⟩⟩
          dsimp only [mMin]
          rw [dif_neg hhead_empty]
          dsimp only [i0] at hi0_eq
          rw [hi0_eq]
      have hPhi_inj : Function.Injective Phi := by
        have hleft : ∀ π, Psi (Phi π) = π := by
          intro π
          dsimp only [Psi, Phi]
          have hm_eq : n - mMin (Phi π) = iMax π := by
            rw [hmMin_Phi π]
            have := hiMax_bounds π
            omega
          have hτ : cutFlip hn2 (n - mMin (Phi π)) (by have := hmMin_bounds (Phi π); omega)
              (by have := hmMin_bounds (Phi π); omega) =
              cutFlip hn2 (iMax π) (hiMax_bounds π).1 (hiMax_bounds π).2 := by
            congr 1
          rw [hτ, mul_assoc]
          have hinv : cutFlip hn2 (iMax π) (hiMax_bounds π).1 (hiMax_bounds π).2 *
              (cutFlip hn2 (iMax π) (hiMax_bounds π).1 (hiMax_bounds π).2).symm = 1 :=
            mul_inv_cancel _
          rw [hinv, mul_one]
        exact Function.LeftInverse.injective hleft
      have hPhi_bij : Function.Bijective Phi := Finite.injective_iff_bijective.mp hPhi_inj
      have hLR_to_Phi : ∀ π : Equiv.Perm (Fin n),
          (Lset π ∩ Rset π).card ≤ jumpCount hn G T r (Phi π) := by
        intro π
        let i0 := iMax π
        have hi01 : 1 ≤ i0 := (hiMax_bounds π).1
        have hi0n : i0 ≤ n - 1 := (hiMax_bounds π).2
        let τ := cutFlip hn2 i0 hi01 hi0n
        have hPhi_eq : Phi π = π * τ := rfl
        have hPhi0 : (Phi π) ⟨0, hn⟩ = π ⟨0, hn⟩ := by
          rw [hPhi_eq, Equiv.Perm.mul_apply, cutFlip_zero hn2 i0 hi01 hi0n]
        unfold jumpCount
        refine Finset.card_le_card_of_injOn (fun j => τ.symm j) ?_ ?_
        · intro j hj
          rcases Finset.mem_inter.mp hj with ⟨hjL, hjR⟩
          obtain ⟨hadj, f0, hf0r, hf0b⟩ := (Finset.mem_filter.mp hjL).2
          obtain ⟨_, g1, hg1r, hg1b⟩ := (Finset.mem_filter.mp hjR).2
          have hj_pos : 0 < j.val := by
            by_contra hz
            have hj0 : j = ⟨0, hn⟩ := Fin.ext (show j.val = 0 by omega)
            rw [hj0] at hadj
            exact G.ne_of_adj hadj rfl
          have hg1r' : g1 rB = π ⟨0, hn⟩ := by
            simpa [Equiv.Perm.mul_apply, rev, revPerm_zero hn2] using hg1r
          have htail_j1 : HasTailB π (j.val + 1) := by
            refine ⟨g1, hg1r', fun y hy => ?_⟩
            have hlt := hg1b y hy
            have hsymm_rev : (π * rev).symm (g1 y) = rev (π.symm (g1 y)) := by
              simp [Equiv.Perm.mul_def, rev]; rfl
            rw [hsymm_rev] at hlt
            have hy_pos : 0 < (π.symm (g1 y)).val := by
              by_contra hz
              have h0 : π.symm (g1 y) = ⟨0, hn⟩ := Fin.ext (show (π.symm (g1 y)).val = 0 by omega)
              have hgy : g1 y = π ⟨0, hn⟩ := by rw [← h0, Equiv.apply_symm_apply]
              exact hy (g1.injective (hgy.trans hg1r'.symm))
            rw [revPerm_pos hn2 hy_pos, revPerm_pos hn2 hj_pos] at hlt
            have h1 := (π.symm (g1 y)).isLt
            have h2 := j.isLt
            omega
          have hntB : Nontrivial VB := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨y0, hy0⟩ := exists_ne rB
          have hj1_le : j.val + 1 ≤ n - 1 := by
            obtain ⟨_, _, hgb⟩ := htail_j1
            have := hgb y0 hy0
            have := (π.symm (g1 y0)).isLt
            omega
          have hj1_mem : j.val + 1 ∈ tailSet π :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj1_le⟩, htail_j1⟩
          have hne_tail : (tailSet π).Nonempty := ⟨j.val + 1, hj1_mem⟩
          have hj_lt_i0 : j.val < i0 := by
            have : j.val + 1 ≤ iMax π := by
              simp only [iMax, hne_tail, dite_true]
              exact Finset.le_max' _ _ hj1_mem
            omega
          have hi0_mem : i0 ∈ tailSet π := by
            change iMax π ∈ tailSet π
            simp only [iMax, hne_tail, dite_true]
            exact Finset.max'_mem _ hne_tail
          obtain ⟨g0, hg0r, hg0b⟩ := (Finset.mem_filter.mp hi0_mem).2
          have hj'_val : (τ.symm j).val = j.val + (n - i0) :=
            cutFlip_symm_lt hn2 i0 hi01 hi0n hj_pos hj_lt_i0
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [hPhi0, hPhi_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
            exact hadj
          · -- Glue f0 and g0
            let h : W → Fin n := fun x =>
              if hxA : x ∈ VA then f0 ⟨x, hxA⟩
              else g0 ⟨x, (hunion x).resolve_left hxA⟩
            have hh_r : h r = π ⟨0, hn⟩ := by simp [h, hrA]; exact hf0r
            have hh_A : ∀ x (hx : x ∈ VA), h x = f0 ⟨x, hx⟩ := fun x hx => by simp [h, hx]
            have hh_B : ∀ x (hx : x ∈ VB), h x = g0 ⟨x, hx⟩ := by
              intro x hx
              by_cases hxA : x ∈ VA
              · have hxr : x = r := hinter x hxA hx
                subst x
                rw [hh_A r hxA]
                exact hf0r.trans hg0r.symm
              · simp [h, hxA]
            have hval_A : ∀ x (hx : x ∈ VA), x ≠ r →
                n - i0 + 1 ≤ ((Phi π).symm (h x)).val ∧
                  ((Phi π).symm (h x)).val < j.val + (n - i0) := by
              intro x hx hxr
              rw [hh_A x hx]
              have hlt_j : (π.symm (f0 ⟨x, hx⟩)).val < j.val :=
                hf0b ⟨x, hx⟩ (fun heq => hxr (congrArg Subtype.val heq))
              have hpos_x : 0 < (π.symm (f0 ⟨x, hx⟩)).val := by
                by_contra hz
                have h0 : π.symm (f0 ⟨x, hx⟩) = ⟨0, hn⟩ :=
                  Fin.ext (show (π.symm (f0 ⟨x, hx⟩)).val = 0 by omega)
                have hfx : f0 ⟨x, hx⟩ = π ⟨0, hn⟩ := by rw [← h0, Equiv.apply_symm_apply]
                exact hxr (congrArg Subtype.val (f0.injective (hfx.trans hf0r.symm)))
              have hsymm : (Phi π).symm (f0 ⟨x, hx⟩) = τ.symm (π.symm (f0 ⟨x, hx⟩)) := by
                rw [hPhi_eq]; simp [Equiv.Perm.mul_def]
              rw [hsymm, cutFlip_symm_lt hn2 i0 hi01 hi0n hpos_x (by omega)]
              omega
            have hval_B : ∀ y (hy : y ∈ VB), y ≠ r →
                1 ≤ ((Phi π).symm (h y)).val ∧ ((Phi π).symm (h y)).val ≤ n - i0 := by
              intro y hy hyr
              rw [hh_B y hy]
              have hge_i0 : i0 ≤ (π.symm (g0 ⟨y, hy⟩)).val :=
                hg0b ⟨y, hy⟩ (fun heq => hyr (congrArg Subtype.val heq))
              have hsymm : (Phi π).symm (g0 ⟨y, hy⟩) = τ.symm (π.symm (g0 ⟨y, hy⟩)) := by
                rw [hPhi_eq]; simp [Equiv.Perm.mul_def]
              rw [hsymm, cutFlip_symm_ge hn2 i0 hi01 hi0n hge_i0]
              have hlt := (π.symm (g0 ⟨y, hy⟩)).isLt
              omega
            have hh_inj : Function.Injective h := by
              intro x y hxy
              rcases hunion x with hxA | hxB <;> rcases hunion y with hyA | hyB
              · rw [hh_A x hxA, hh_A y hyA] at hxy
                exact congrArg Subtype.val (f0.injective hxy)
              · by_cases hxr : x = r
                · subst x
                  by_cases hyr : y = r
                  · exact hyr.symm
                  · have hB := (hval_B y hyB hyr).1
                    rw [← hxy, hh_r, ← hPhi0, Equiv.symm_apply_apply] at hB
                    simp at hB
                · by_cases hyr : y = r
                  · subst y
                    have hA := (hval_A x hxA hxr).1
                    rw [hxy, hh_r, ← hPhi0, Equiv.symm_apply_apply] at hA
                    simp at hA
                  · have hA := (hval_A x hxA hxr).1
                    have hB := (hval_B y hyB hyr).2
                    rw [hxy] at hA
                    omega
              · by_cases hyr : y = r
                · subst y
                  by_cases hxr : x = r
                  · exact hxr
                  · have hB := (hval_B x hxB hxr).1
                    rw [hxy, hh_r, ← hPhi0, Equiv.symm_apply_apply] at hB
                    simp at hB
                · by_cases hxr : x = r
                  · subst x
                    have hA := (hval_A y hyA hyr).1
                    rw [← hxy, hh_r, ← hPhi0, Equiv.symm_apply_apply] at hA
                    simp at hA
                  · have hA := (hval_A y hyA hyr).1
                    have hB := (hval_B x hxB hxr).2
                    rw [hxy] at hB
                    omega
              · rw [hh_B x hxB, hh_B y hyB] at hxy
                exact congrArg Subtype.val (g0.injective hxy)
            have hh_map : ∀ {x y : W}, T.Adj x y → G.Adj (h x) (h y) := by
              intro x y hxy
              rcases hedge x y hxy with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
              · rw [hh_A x hxA, hh_A y hyA]
                exact f0.toHom.map_rel hxy
              · rw [hh_B x hxB, hh_B y hyB]
                exact g0.toHom.map_rel hxy
            refine ⟨⟨⟨h, hh_map⟩, hh_inj⟩, by rw [hPhi0]; exact hh_r, fun x hxr => ?_⟩
            change ((Phi π).symm (h x)).val < (τ.symm j).val
            rw [hj'_val]
            rcases hunion x with hxA | hxB
            · exact (hval_A x hxA hxr).2
            · have := (hval_B x hxB hxr).2
              omega
        · intro j₁ _ j₂ _ h
          exact τ.symm.injective h
      have hsum_LR_le :
          ∑ π : Equiv.Perm (Fin n), (Lset π ∩ Rset π).card ≤
            ∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π := by
        calc ∑ π : Equiv.Perm (Fin n), (Lset π ∩ Rset π).card
            ≤ ∑ π : Equiv.Perm (Fin n), jumpCount hn G T r (Phi π) :=
              Finset.sum_le_sum fun π _ => hLR_to_Phi π
          _ = ∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π :=
              Equiv.sum_comp (Equiv.ofBijective Phi hPhi_bij) (jumpCount hn G T r)
      have hsum_combine :
          (∑ π : Equiv.Perm (Fin n), jumpCount hn G A rA π) +
          (∑ π : Equiv.Perm (Fin n), jumpCount hn G B rB π) ≤
          (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) +
          (n - 1).factorial * (∑ v : Fin n, G.degree v) := by
        calc (∑ π : Equiv.Perm (Fin n), jumpCount hn G A rA π) +
              (∑ π : Equiv.Perm (Fin n), jumpCount hn G B rB π)
            = (∑ π : Equiv.Perm (Fin n), (Lset π).card) +
              (∑ π : Equiv.Perm (Fin n), (Rset π).card) := by rw [← hsumR]; rfl
          _ = ∑ π : Equiv.Perm (Fin n), ((Lset π).card + (Rset π).card) :=
              (Finset.sum_add_distrib).symm
          _ ≤ ∑ π : Equiv.Perm (Fin n), ((Lset π ∩ Rset π).card + G.degree (π ⟨0, hn⟩)) :=
              Finset.sum_le_sum fun π _ => hLR_pt π
          _ = (∑ π : Equiv.Perm (Fin n), (Lset π ∩ Rset π).card) +
              (∑ π : Equiv.Perm (Fin n), G.degree (π ⟨0, hn⟩)) :=
              Finset.sum_add_distrib
          _ ≤ (∑ π : Equiv.Perm (Fin n), jumpCount hn G T r π) +
              (n - 1).factorial * (∑ v : Fin n, G.degree v) := by
              rw [sum_deg_perm hn G]
              exact Nat.add_le_add_right hsum_LR_le _
      have hcoeff : (Fintype.card VA - 1) + (Fintype.card VB - 1) = m - 1 := by omega
      have hmul : (Fintype.card VA - 1) * n.factorial + (Fintype.card VB - 1) * n.factorial =
          (m - 1) * n.factorial := by
        rw [← add_mul, hcoeff]
      omega

theorem erdos_sos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : (k - 1) * n < ∑ v : Fin n, G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  obtain ⟨l, r, hlr, huniq⟩ := exists_leaf hT (by rw [Fintype.card_fin]; omega)
  let U : Set (Fin (k + 1)) := {x | x ≠ l}
  let T' := T.induce U
  have hT' : T'.IsTree := induce_ne_leaf_isTree hT hlr huniq
  let r' : U := ⟨r, (T.ne_of_adj hlr).symm⟩
  have hcardU : Fintype.card U = k := by
    rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter fun x : Fin (k + 1) => x ∈ U) = Finset.univ.erase l := by
      ext x; simp [U, Finset.mem_erase]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    omega
  have hbound := sum_jumpCount_ge hn G k hcardU T' hT' r'
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hpos_fac : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
  have hstrict : (k - 1) * n.factorial < (n - 1).factorial * ∑ v : Fin n, G.degree v := by
    have h1 : (k - 1) * n.factorial = (n - 1).factorial * ((k - 1) * n) := by
      rw [← hfac]; ring
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left hdeg hpos_fac
  have hsum_pos : 0 < ∑ π : Equiv.Perm (Fin n), jumpCount hn G T' r' π := by omega
  obtain ⟨π, _, hπ_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hπ_pos)
  obtain ⟨hadj, f0, hf0r, hf0b⟩ := (Finset.mem_filter.mp hj).2
  have hj_pos : 0 < j.val := by
    by_contra hz
    have hj0 : j = ⟨0, hn⟩ := Fin.ext (show j.val = 0 by omega)
    rw [hj0] at hadj
    exact G.ne_of_adj hadj rfl
  let f : Fin (k + 1) → Fin n := fun x => if hx : x = l then π j else f0 ⟨x, hx⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hxl : x = l <;> by_cases hyl : y = l
    · exact hxl.trans hyl.symm
    · simp only [f, hxl, hyl, dite_true, dite_false] at hxy
      by_cases hyr : y = r
      · subst hyr
        have h1 : π j = π ⟨0, hn⟩ := hxy.trans hf0r
        have h2 : j = ⟨0, hn⟩ := π.injective h1
        rw [h2] at hj_pos; simp at hj_pos
      · have hlt := hf0b ⟨y, hyl⟩ (fun h => hyr (congrArg Subtype.val h))
        rw [← hxy, Equiv.symm_apply_apply] at hlt
        exact False.elim (lt_irrefl _ hlt)
    · simp only [f, hxl, hyl, dite_true, dite_false] at hxy
      by_cases hxr : x = r
      · subst hxr
        have h1 : π ⟨0, hn⟩ = π j := hf0r.symm.trans hxy
        have h2 : ⟨0, hn⟩ = j := π.injective h1
        rw [← h2] at hj_pos; simp at hj_pos
      · have hlt := hf0b ⟨x, hxl⟩ (fun h => hxr (congrArg Subtype.val h))
        rw [hxy, Equiv.symm_apply_apply] at hlt
        exact False.elim (lt_irrefl _ hlt)
    · simp only [f, hxl, hyl, dite_false] at hxy
      exact congrArg Subtype.val (f0.injective hxy)
  have hf_map : ∀ {x y : Fin (k + 1)}, T.Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    by_cases hxl : x = l
    · subst hxl
      have hyr : y = r := huniq y hxy
      subst hyr
      simp only [f, dite_true, (T.ne_of_adj hlr).symm, dite_false]
      change G.Adj (π j) (f0 r')
      rw [hf0r]
      exact hadj.symm
    · by_cases hyl : y = l
      · subst hyl
        have hxr : x = r := huniq x hxy.symm
        subst hxr
        simp only [f, dite_true, (T.ne_of_adj hlr).symm, dite_false]
        change G.Adj (f0 r') (π j)
        rwa [hf0r]
      · simp only [f, hxl, hyl, dite_false]
        exact f0.toHom.map_rel hxy
  exact ⟨⟨⟨f, hf_map⟩, hf_inj⟩⟩

end ErdosSos

section Structural

lemma internal_S_deg_ge_n {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hES : (∑ v : Fin n, G.degree v) ≤ (k - 1) * n) :
    n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
          (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card := by
  let S := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hsplit : ∀ v : Fin n,
      (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Sᶜ).card = G.degree v := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp hw2).2) (Finset.mem_inter.mp hw1).2
    rw [← Finset.card_union_of_disjoint hdisj,
      ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcross :
      ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card := by
    have h1 : ∀ u : Fin n, (G.neighborFinset u ∩ Sᶜ).card =
        ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1; ext v
      simp [G.mem_neighborFinset, and_comm]
    have h2 : ∀ v : Fin n, (G.neighborFinset v ∩ S).card =
        ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1; ext u
      simp [G.mem_neighborFinset, and_comm]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · simp [h, mt Adj.symm h]
  have hSc_le : ∑ v ∈ Sᶜ, (G.neighborFinset v ∩ S).card ≤ ∑ v ∈ Sᶜ, G.degree v :=
    Finset.sum_le_sum fun v _ => by have := hsplit v; omega
  have hS_sum : k * S.card ≤ ∑ u ∈ S, G.degree u := by
    calc k * S.card = ∑ _u ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  have hS_split : ∑ u ∈ S, G.degree u =
      (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + (∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (hsplit u).symm
  have htot : ∑ v : Fin n, G.degree v = (∑ u ∈ S, G.degree u) + (∑ v ∈ Sᶜ, G.degree v) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hkn : k * n ≤ 2 * k * S.card := by
    calc k * n ≤ k * (2 * S.card) := Nat.mul_le_mul_left k hS
      _ = 2 * k * S.card := by ring
  have hksub : k * n = (k - 1) * n + n := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.add_mul]
  have h2k : 2 * k * S.card = 2 * (k * S.card) := by ring
  change n ≤ ∑ u ∈ S, (G.neighborFinset u ∩ S).card
  omega

lemma greedy_core_embed {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hUne : U.Nonempty)
    (hcore : ∀ v ∈ U, k ≤ (G.neighborFinset v ∩ U).card) :
    ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] (_hm : Fintype.card W = m)
      (_hmk : m ≤ k + 1) (T : SimpleGraph W) (_hT : T.IsTree),
      ∃ f : T.Copy G, ∀ x : W, f x ∈ U := by
  intro m
  induction m with
  | zero =>
    intro W _ _ hm _ T hT
    have : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    intro W _ _ hm hmk T hT
    by_cases hm0 : m = 0
    · subst hm0
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨u0, hu0⟩ := hUne
      refine ⟨⟨⟨fun _ => u0, fun {a b} hab =>
        False.elim (T.ne_of_adj hab (Subsingleton.elim a b))⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => hu0⟩
    · obtain ⟨l, r, hlr, huniq⟩ := exists_leaf hT (by omega)
      let V' : Set W := {x | x ≠ l}
      let T' := T.induce V'
      have hT' : T'.IsTree := induce_ne_leaf_isTree hT hlr huniq
      let r' : V' := ⟨r, (T.ne_of_adj hlr).symm⟩
      have hcardV' : Fintype.card V' = m := by
        rw [Fintype.card_subtype]
        have h2 : (Finset.univ.filter fun x : W => x ∈ V') = Finset.univ.erase l := by
          ext x; simp [V', Finset.mem_erase]
        rw [h2, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hm]
        omega
      obtain ⟨f0, hf0U⟩ := ih hcardV' (by omega) T' hT'
      let im : Finset (Fin n) := Finset.univ.image (fun x : V' => f0 x)
      have hfr_im : f0 r' ∈ im := Finset.mem_image_of_mem _ (Finset.mem_univ r')
      have him_card : im.card ≤ m := by
        calc im.card ≤ (Finset.univ : Finset V').card := Finset.card_image_le
          _ = m := by rw [Finset.card_univ, hcardV']
      have hfr_not_nbr : f0 r' ∉ G.neighborFinset (f0 r') := by
        rw [G.mem_neighborFinset]; exact fun h => G.ne_of_adj h rfl
      have hdiff_eq : (G.neighborFinset (f0 r') ∩ U) \ im =
          (G.neighborFinset (f0 r') ∩ U) \ (im.erase (f0 r')) := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hw1, hw2⟩, hw3⟩
          exact ⟨⟨hw1, hw2⟩, fun _ => hw3⟩
        · rintro ⟨⟨hw1, hw2⟩, hw3⟩
          refine ⟨⟨hw1, hw2⟩, fun hwm => ?_⟩
          have hne : w ≠ f0 r' := fun h => hfr_not_nbr (h ▸ hw1)
          exact hw3 hne hwm
      have hfree_ne : ((G.neighborFinset (f0 r') ∩ U) \ im).Nonempty := by
        rw [hdiff_eq]
        apply Finset.card_pos.mp
        have h1 := Finset.le_card_sdiff (im.erase (f0 r')) (G.neighborFinset (f0 r') ∩ U)
        have h2 : (im.erase (f0 r')).card = im.card - 1 := Finset.card_erase_of_mem hfr_im
        have h3 : k ≤ (G.neighborFinset (f0 r') ∩ U).card := hcore (f0 r') (hf0U r')
        have h4 : 1 ≤ im.card := Finset.card_pos.mpr ⟨f0 r', hfr_im⟩
        omega
      obtain ⟨w, hw⟩ := hfree_ne
      rcases Finset.mem_sdiff.mp hw with ⟨hw_nu, hw_not_im⟩
      rcases Finset.mem_inter.mp hw_nu with ⟨hw_nbr, hwU⟩
      have hadj_rw : G.Adj (f0 r') w := (G.mem_neighborFinset _ _).mp hw_nbr
      let f : W → Fin n := fun x => if hx : x = l then w else f0 ⟨x, hx⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        by_cases hxl : x = l <;> by_cases hyl : y = l
        · exact hxl.trans hyl.symm
        · simp only [f, hxl, hyl, dite_true, dite_false] at hxy
          exact False.elim (hw_not_im (hxy ▸ Finset.mem_image_of_mem (fun z : V' => f0 z) (Finset.mem_univ (⟨y, hyl⟩ : V'))))
        · simp only [f, hxl, hyl, dite_true, dite_false] at hxy
          exact False.elim (hw_not_im (hxy.symm ▸ Finset.mem_image_of_mem (fun z : V' => f0 z) (Finset.mem_univ (⟨x, hxl⟩ : V'))))
        · simp only [f, hxl, hyl, dite_false] at hxy
          exact congrArg Subtype.val (f0.injective hxy)
      have hf_map : ∀ {x y : W}, T.Adj x y → G.Adj (f x) (f y) := by
        intro x y hxy
        by_cases hxl : x = l
        · subst hxl
          have hyr : y = r := huniq y hxy
          subst hyr
          simp only [f, dite_true, (T.ne_of_adj hlr).symm, dite_false]
          exact hadj_rw.symm
        · by_cases hyl : y = l
          · subst hyl
            have hxr : x = r := huniq x hxy.symm
            subst hxr
            simp only [f, dite_true, (T.ne_of_adj hlr).symm, dite_false]
            exact hadj_rw
          · simp only [f, hxl, hyl, dite_false]
            exact f0.toHom.map_rel hxy
      refine ⟨⟨⟨f, hf_map⟩, hf_inj⟩, fun x => ?_⟩
      by_cases hxl : x = l
      · simp [f, hxl, hwU]
      · simp [f, hxl, hf0U ⟨x, hxl⟩]

lemma k_minus_one_degenerate {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hno : ¬ Nonempty (T.Copy G)) :
    ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k := by
  intro U hUne
  by_contra hall
  push Not at hall
  obtain ⟨f, _⟩ := greedy_core_embed G U hUne hall (k + 1) (Fintype.card_fin _) le_rfl T hT
  exact hno ⟨f⟩

end Structural

end ErdosSosCore

open SimpleGraph

/-- Exact Loebl line (`n = 2 * k`) for odd `k >= 7`, connected `(k - 1)`-degenerate graphs
satisfying the Erdos-Sos average-degree barrier and sharp internal-`S` edge lower bound,
and trees of diameter at least `6` (Zhao regime). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → Odd k → n = 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
            (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

/-- Strict dense interior (`k + 4 <= n < 2 * k`) for odd `k >= 7`, connected `(k - 1)`-degenerate
graphs satisfying the Erdos-Sos barrier and sharp internal-`S` edge lower bound, and trees of
diameter at least `6`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → Odd k → k + 4 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
            (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

/-- Sparse regime (`2 * k < n`) for odd `k >= 7`, connected `(k - 1)`-degenerate graphs
satisfying the Erdos-Sos barrier and sharp internal-`S` edge lower bound, and trees of diameter
at least `6` (open sparse LKS core). -/
def H3 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → Odd k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
            (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R8.H2 := by
  classical
  intro h1 h2 h3 n k hn hk_odd G _ hS T hT
  have hk_pos : 0 < k := by
    rcases hk_odd with ⟨m, rfl⟩
    omega
  obtain ⟨m, hm1, G', _, hConn', hS', ⟨hcopy⟩⟩ := ConnReduce.lks_reduce_connected hn G hS
  suffices h : Nonempty (T.Copy G') by
    obtain ⟨c⟩ := h
    exact ⟨hcopy.comp c⟩
  by_cases hdiam : T.diam ≤ 5
  · have : Nontrivial (Fin (k + 1)) := ⟨0, ⟨1, by omega⟩, by
      intro e
      have := congrArg Fin.val e
      simp at this⟩
    obtain ⟨a, b, ab, rad⟩ := DiameterFive.central hT hdiam
    obtain ⟨F⟩ := DiameterFive.makeAxis hT ab rad
    exact F.embed hT (Fintype.card_fin _) hk_pos (by omega) hS' (by simp)
  have hk7 : 7 ≤ k := by
    have hdk : T.diam ≤ k := ErdosSosCore.diam_le_edges T hT
    rcases hk_odd with ⟨t, rfl⟩
    omega
  by_cases hnear : m ≤ k + 3
  · exact Cut.two_spare m k hm1 hnear G' hS' T hT
  have hm_ge : k + 4 ≤ m := by omega
  by_cases hES : (k - 1) * m < ∑ v : Fin m, G'.degree v
  · exact ErdosSosCore.ErdosSos.erdos_sos hm1 (by omega) G' hES T hT
  have hES_le : (∑ v : Fin m, G'.degree v) ≤ (k - 1) * m := by omega
  have hS_int : m ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin m => k ≤ G'.degree v),
      (G'.neighborFinset u ∩ Finset.univ.filter (fun v : Fin m => k ≤ G'.degree v)).card :=
    ErdosSosCore.internal_S_deg_ge_n (by omega) G' hS' hES_le
  by_contra hno
  have hdeg : ∀ U : Finset (Fin m), U.Nonempty → ∃ v ∈ U, (G'.neighborFinset v ∩ U).card < k :=
    ErdosSosCore.k_minus_one_degenerate G' T hT hno
  rcases lt_trichotomy m (2 * k) with hlt | heq | hgt
  · exact hno (h2 m k hk7 hk_odd hm_ge hlt G' hConn' hS' hES_le hS_int hdeg T hT hdiam)
  · exact hno (h1 m k hk7 hk_odd heq G' hConn' hS' hES_le hS_int hdeg T hT hdiam)
  · exact hno (h3 m k hk7 hk_odd hgt G' hConn' hS' hES_le hS_int hdeg T hT hdiam)

end OMA.R_aist_loebl_komlos_sos_conjecture_R8_H2_R1
