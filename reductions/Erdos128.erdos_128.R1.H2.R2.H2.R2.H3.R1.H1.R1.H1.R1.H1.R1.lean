import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1

/-! Case A reduction using the odd girth and the two isolated vertices of the complement. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1

/-- The Case A complement contains a closed walk of length five. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u w : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let U := N u ∪ N w
    let R := Uᶜ
    let A := N u \ N w
    let B := N w \ N u
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ v, 1000 * d v < 312 * n) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    (∃ (c : G.Coloring (Fin 5)) (i j : Fin 5), i ≠ j ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i)) + #(univ.filter (fun v => c v = j)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧
      2 * (n - d x - d y) ^ 2 < 25 * E (N x ∪ N y)ᶜ) →
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) →
    u ≠ w → ¬ G.Adj u w → n ≤ 2 * U.ncard → 23 * U.ncard < 14 * n →
    (G.induce R).Colorable 3 →
    (∀ a b, a ≠ b → ¬ G.Adj a b → n ≤ 2 * (N a ∪ N b).ncard →
      let W := (N a \ N b) ∪ (N b \ N a)
      23 * (N a ∪ N b).ncard < 14 * n ∧ 1000 * (N a ∩ N b).ncard < 124 * n ∧
      ¬ (G.induce (N a ∪ N b)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * E W ∧ 225 * E W < 7 * n ^ 2 ∧ 11 * n ^ 2 < 1000 * E (N a ∪ N b)ᶜ) →
    E (R \ {u, w}) = E R → 4 * E R ≤ (R.ncard - 2) ^ 2 →
    B.ncard * n ^ 2 < 25 * (n - 2 * d u) * E (A ∪ B) →
    A.ncard * n ^ 2 < 25 * (n - 2 * d w) * E (A ∪ B) →
    4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard →
    (∃ f : ℕ → R, ∀ i < 5, (G.induce R).Adj (f i) (f ((i + 1) % 5))) → False

/-- The Case A complement has odd girth at least seven and contains an odd closed walk. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u w : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let U := N u ∪ N w
    let R := Uᶜ
    let A := N u \ N w
    let B := N w \ N u
    G.CliqueFree 3 → 16 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ v, 1000 * d v < 312 * n) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    (∃ (c : G.Coloring (Fin 5)) (i j : Fin 5), i ≠ j ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i)) + #(univ.filter (fun v => c v = j)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ x y, G.Adj x y → φ x + 1 = φ y ∨ φ y + 1 = φ x) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧
      2 * (n - d x - d y) ^ 2 < 25 * E (N x ∪ N y)ᶜ) →
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * E S) →
    u ≠ w → ¬ G.Adj u w → n ≤ 2 * U.ncard → 23 * U.ncard < 14 * n →
    (G.induce R).Colorable 3 →
    (∀ a b, a ≠ b → ¬ G.Adj a b → n ≤ 2 * (N a ∪ N b).ncard →
      let W := (N a \ N b) ∪ (N b \ N a)
      23 * (N a ∪ N b).ncard < 14 * n ∧ 1000 * (N a ∩ N b).ncard < 124 * n ∧
      ¬ (G.induce (N a ∪ N b)ᶜ).Colorable 2 ∧
      n ^ 2 < 50 * E W ∧ 225 * E W < 7 * n ^ 2 ∧ 11 * n ^ 2 < 1000 * E (N a ∪ N b)ᶜ) →
    E (R \ {u, w}) = E R → 4 * E R ≤ (R.ncard - 2) ^ 2 →
    B.ncard * n ^ 2 < 25 * (n - 2 * d u) * E (A ∪ B) →
    A.ncard * n ^ 2 < 25 * (n - 2 * d w) * E (A ∪ B) →
    4 * n ^ 2 * R.ncard + n ^ 3 < 100 * e * R.ncard →
    (¬ ∃ f : ℕ → R, ∀ i < 5, (G.induce R).Adj (f i) (f ((i + 1) % 5))) →
    (∃ k, 7 ≤ k ∧ Odd k ∧
      ∃ f : ℕ → R, ∀ i < k, (G.induce R).Adj (f i) (f ((i + 1) % k))) → False

section Helpers

private lemma colorable2_of_no_odd_cycle {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L → ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    G.Colorable 2 := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  let rep : G.ConnectedComponent → V := fun comp => Quot.out comp
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    have heq : G.connectedComponentMk (rep (G.connectedComponentMk v)) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact heq
  let distParity : V → Bool := fun v =>
    decide (Even (Classical.choice (hreach v)).length)
  refine ⟨SimpleGraph.Coloring.mk (fun v => if distParity v then 0 else 1) ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  let pu := Classical.choice (hreach u)
  let pv := Classical.choice (hreach v)
  have hpu_pv : Even (pu.length + 1 + pv.length) := by
    let p_loop : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
      (pu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append
        (hcomp ▸ pv.reverse)
    have hcast_len : ∀ {c1 c2 : G.ConnectedComponent} (h : c1 = c2) (q : G.Walk v (rep c2)),
        (h ▸ q).length = q.length := by
      rintro c1 _ rfl q; rfl
    have hlen : p_loop.length = pu.length + 1 + pv.length := by
      simp only [p_loop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      rw [hcast_len hcomp pv.reverse, SimpleGraph.Walk.length_reverse]
    have hne : ¬ Odd p_loop.length := hno_walk _ p_loop
    rw [hlen] at hne
    exact Nat.not_odd_iff_even.mp hne
  have hdiff : distParity u ≠ distParity v := by
    intro hsame
    simp only [distParity, decide_eq_decide] at hsame
    rcases Nat.even_or_odd pu.length with hu_ev | hu_od
    · have hv_ev : Even pv.length := hsame.mp hu_ev
      rcases hu_ev with ⟨a, ha⟩
      rcases hv_ev with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
    · have hv_od : Odd pv.length := Nat.not_even_iff_odd.mp (fun h =>
        (Nat.not_even_iff_odd.mpr hu_od) (hsame.mpr h))
      rcases hu_od with ⟨a, ha⟩
      rcases hv_od with ⟨b, hb⟩
      rcases hpu_pv with ⟨c, hc⟩
      omega
  cases hdu : distParity u <;> cases hdv : distParity v <;> simp_all

private lemma erase_isolated {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (hv : v ∈ S) (hi : ∀ z ∈ S, ¬ G.Adj v z) :
    (G.induce ((S.erase v : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard := by
  have hd (x : V) (hx : x ∈ S) : (S.erase v).filter (G.Adj x) = S.filter (G.Adj x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hz⟩, hxz⟩ => ⟨hz, hxz⟩,
      fun ⟨hz, hxz⟩ => ⟨⟨fun he => hi x hx (he ▸ hxz.symm), hz⟩, hxz⟩⟩
  have h0 : (S.filter (G.Adj v)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hi
  have hsum := Finset.sum_erase_add S (fun x => (S.filter (G.Adj x)).card) hv
  rw [h0, add_zero] at hsum
  have he := two_mul_induce_edgeSet_ncard G (S.erase v)
  rw [Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hd x (Finset.mem_of_mem_erase hx))),
    hsum, ← two_mul_induce_edgeSet_ncard G S] at he
  omega

private lemma caseA_erase_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (u w : V) (huw : u ≠ w) (hnuw : ¬ G.Adj u w) :
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    (G.induce (R \ {u, w})).edgeSet.ncard = (G.induce R).edgeSet.ncard ∧
    4 * (G.induce R).edgeSet.ncard ≤ (R.ncard - 2) ^ 2 := by
  classical
  intro R
  let S := R.toFinset
  have hR (z : V) : z ∈ R ↔ ¬ G.Adj u z ∧ ¬ G.Adj w z := by simp [R]
  have hu : u ∈ S := Set.mem_toFinset.mpr ((hR u).mpr ⟨G.irrefl, fun h => hnuw h.symm⟩)
  have hw : w ∈ S.erase u := Finset.mem_erase.mpr
    ⟨huw.symm, Set.mem_toFinset.mpr ((hR w).mpr ⟨hnuw, G.irrefl⟩)⟩
  have huI : ∀ z ∈ S, ¬ G.Adj u z := fun z hz => ((hR z).mp (Set.mem_toFinset.mp hz)).1
  have hwI : ∀ z ∈ S.erase u, ¬ G.Adj w z := fun z hz =>
    ((hR z).mp (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hz))).2
  have he := (erase_isolated G (S.erase u) w hw hwI).trans (erase_isolated G S u hu huI)
  have hset : (((S.erase u).erase w : Finset V) : Set V) = R \ {u, w} := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_erase, S, Set.mem_toFinset, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  have hcoe : (S : Set V) = R := Set.coe_toFinset R
  have hcard : ((S.erase u).erase w).card = R.ncard - 2 := by
    rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hu, ← Set.ncard_coe_finset, hcoe]
    omega
  have hMantel := mantel_edge_bound G hTF ((S.erase u).erase w)
  rw [hset, hcoe] at he
  rw [hset, hcard, he] at hMantel
  exact ⟨he, hMantel⟩

private lemma odd_walk_ge_seven {W : Type} (K : SimpleGraph W)
    (hTF : K.CliqueFree 3) (hnb : ¬ K.Colorable 2)
    (h5 : ¬ ∃ f : ℕ → W, ∀ i < 5, K.Adj (f i) (f ((i + 1) % 5))) :
    ∃ k, 7 ≤ k ∧ Odd k ∧ ∃ f : ℕ → W, ∀ i < k, K.Adj (f i) (f ((i + 1) % k)) := by
  classical
  have hodd : ∃ k, Odd k ∧ ∃ f : ℕ → W, ∀ i < k, K.Adj (f i) (f ((i + 1) % k)) := by
    by_contra hno
    exact hnb (colorable2_of_no_odd_cycle K (fun k hk hf => hno ⟨k, hk, hf⟩))
  obtain ⟨k, hk, f, hf⟩ := hodd
  have h1 : k ≠ 1 := by
    rintro rfl
    have h := hf 0 (by decide)
    norm_num at h
  have h3 : k ≠ 3 := by
    rintro rfl
    have h01 := hf 0 (by decide)
    have h12 := hf 1 (by decide)
    have h20 := hf 2 (by decide)
    norm_num at h01 h12 h20
    exact not_adj_of_cliqueFree_three hTF h01 h12 h20.symm
  have hk5 : k ≠ 5 := by rintro rfl; exact h5 ⟨f, hf⟩
  exact ⟨k, by obtain ⟨m, hm⟩ := hk; omega, hk, f, hf⟩

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 V _ G
  dsimp only
  intro hTF hn h10 h9 hmom hmomUpper hdeg hind _ hpair hnot4 hnoC5 hsub hex hall
  classical
  by_contra hno
  have hH (S : Set V) (hS : 2 * S.ncard + 1 ≥ Fintype.card V) :
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard :=
    lt_of_not_ge fun he => hno ⟨S, hS, he⟩
  obtain ⟨u, w, huw, hnuw, hcov, hcol⟩ := hex
  obtain ⟨hU, _, hnb, _, _, _⟩ := hall u w huw hnuw hcov
  have hindStrong (I : Set V) (hi : G.IsIndepSet I) : 5 * I.ncard < 2 * Fintype.card V := by
    have hh := hind I hi
    omega
  have hRcut := (caseA_four_part_cuts G hTF hH hindStrong u w huw hnuw hcov).2.2.2.2.2.1
  obtain ⟨he, hmax⟩ := caseA_erase_bounds G hTF u w huw hnuw
  obtain ⟨_, _, _, _, _, _, _, _, _, hab, hba⟩ :=
    pair_H1_tight_bounds G hTF (by omega) h9 hind hH u w hcov
  let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
  by_cases h5 : ∃ f : ℕ → R, ∀ i < 5, (G.induce R).Adj (f i) (f ((i + 1) % 5))
  · exact h1 V G u w hTF hn h10 h9 hmom hmomUpper hdeg hind hpair hnot4 hnoC5 hsub hH huw hnuw hcov hU hcol
      hall he hmax hab hba hRcut h5
  · have hTFR : (G.induce R).CliqueFree 3 := by
      rw [SimpleGraph.cliqueFree_induce_iff]
      intro S _ hS
      exact hTF S hS
    exact h2 V G u w hTF hn h10 h9 hmom hmomUpper hdeg hind hpair hnot4 hnoC5 hsub hH huw hnuw hcov hU hcol
      hall he hmax hab hba hRcut h5 (odd_walk_ge_seven _ hTFR hnb h5)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1
