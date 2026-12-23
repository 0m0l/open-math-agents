import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-! A graph with no sparse half has a strict fractional cut bound. The remainder
of the maximal edge contains an induced critical core and an odd cycle. -/

open scoped BigOperators Classical
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1

/-- Choose a smallest induced subgraph that has no three-coloring. A vertex of
degree at most two could be colored after coloring its deletion. -/
private lemma critical_core {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V)
    (hR : ¬ (G.induce R).Colorable 3) :
    ∃ S ⊆ R, ¬ (G.induce S).Colorable 3 ∧
      (∀ x ∈ S, 3 ≤ (S ∩ G.neighborSet x).ncard) ∧
      (∀ x ∈ S, (G.induce (S \ {x})).Colorable 3) := by
  classical
  have hex : ∃ k : ℕ, ∃ S : Finset V, (S : Set V) ⊆ R ∧ #S = k ∧
      ¬ (G.induce (S : Set V)).Colorable 3 :=
    ⟨#R.toFinset, R.toFinset, by simp, rfl, by rwa [Set.coe_toFinset]⟩
  obtain ⟨S, hSR, hSize, hS⟩ := Nat.find_spec hex
  have hDelete (x : V) (hx : x ∈ S) : (G.induce (↑(S.erase x) : Set V)).Colorable 3 := by
    by_contra hn
    exact Nat.find_min hex (hSize ▸ Finset.card_erase_lt_of_mem hx)
      ⟨S.erase x, fun _ hy => hSR (Finset.erase_subset x S hy), rfl, hn⟩
  refine ⟨S, hSR, hS, ?_, fun x hx => ?_⟩
  swap
  · rw [← Finset.coe_erase]
    exact hDelete x hx
  intro x hx
  by_contra! hsmall
  let T := S.erase x
  obtain ⟨c⟩ := hDelete x hx
  let A := S.filter (G.Adj x)
  have hA : #A < 3 := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    exact hsmall
  let used : Finset (Fin 3) := A.attach.image fun ⟨y, hy⟩ =>
    c ⟨y, Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm,
      (Finset.mem_filter.mp hy).1⟩⟩
  have hused : #used < 3 := Finset.card_image_le.trans_lt (by simpa using hA)
  obtain ⟨cx, hcx⟩ : ∃ cx : Fin 3, cx ∉ used := by
    by_contra! hall
    have hc := Finset.card_le_card (show Finset.univ ⊆ used from fun j _ => hall j)
    simp at hc
    omega
  apply hS
  refine ⟨SimpleGraph.Coloring.mk (fun y =>
    if hy : y.1 = x then cx else c ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩) ?_⟩
  intro a b hab
  change G.Adj a.1 b.1 at hab
  by_cases ha : a.1 = x
  · have hb : b.1 ≠ x := fun h => G.ne_of_adj hab (ha.trans h.symm)
    simp only [ha, hb, ↓reduceDIte]
    intro heq
    apply hcx
    rw [heq]
    exact Finset.mem_image.mpr
      ⟨⟨b.1, Finset.mem_filter.mpr ⟨b.2, ha ▸ hab⟩⟩, Finset.mem_attach _ _, rfl⟩
  · by_cases hb : b.1 = x
    · simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hcx
      rw [← heq]
      exact Finset.mem_image.mpr
        ⟨⟨a.1, Finset.mem_filter.mpr ⟨a.2, hb ▸ hab.symm⟩⟩, Finset.mem_attach _ _, rfl⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact c.valid hab

/-- A shortest odd closed walk is a cycle. Removing a proper closed subwalk
gives two shorter closed walks, one of which must have odd length. -/
private lemma odd_cycle_of_not_two_colorable {W : Type} (G : SimpleGraph W)
    (hTF : G.CliqueFree 3) (h : ¬ G.Colorable 2) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length ∧ 5 ≤ w.length := by
  classical
  have hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨a, w, hw⟩ := h
    exact ⟨w.length, a, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  have hwne3 : w.length ≠ 3 := by
    intro h3
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hwCycle, h3⟩
    exact hTF s hs
  refine ⟨a, w, hwCycle, hwOdd, ?_⟩
  obtain ⟨k, hk⟩ := hwOdd
  omega

/-- The graph has chromatic number five. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v w : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let C := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 28 ≤ n → ¬ G.Colorable 4 → G.Colorable 5 →
    n^2 < 10*e → 10000*e < 1153*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 1000*I.ncard < 357*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*C (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, d w ≤ d x) → 250*d w < 57*n →
    (∀ y, G.Adj w y → 2*(d w+d y) ≤ n ∧ 500*d y < 139*n) →
    (∀ x y, G.Adj x y → 1000*(d x+d y) < 521*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) →
    2385*n < 10000*d u → 10000*d u < 2605*n →
    n < 4*d v → 10000*d v < 2642*n →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    14 ≤ R.ncard → 17 ≤ C R → 1724*n^2 < 100000*C R → 100000*C R < 2182*n^2 →
    ¬ (G.induce R).Colorable 3 →
    (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2*(N x ∪ N y ∪ N z).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    R.ncard + d u + d v = n →
    (∃ S ⊆ R, ¬ (G.induce S).Colorable 3 ∧
      (∀ x ∈ S, 3 ≤ (S ∩ N x).ncard) ∧
      (∀ x ∈ S, (G.induce (S \ {x})).Colorable 3) ∧
      ∃ a, ∃ p : (G.induce S).Walk a a, p.IsCycle ∧ Odd p.length ∧ 5 ≤ p.length) →
    (∀ f : V → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, f x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f x * f y else 0)) → False

/-- The graph has chromatic number at least six. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v w : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let C := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 28 ≤ n → ¬ G.Colorable 4 → ¬ G.Colorable 5 →
    n^2 < 10*e → 10000*e < 1153*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 1000*I.ncard < 357*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*C (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x, d w ≤ d x) → 250*d w < 57*n →
    (∀ y, G.Adj w y → 2*(d w+d y) ≤ n ∧ 500*d y < 139*n) →
    (∀ x y, G.Adj x y → 1000*(d x+d y) < 521*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) →
    2385*n < 10000*d u → 10000*d u < 2605*n →
    n < 4*d v → 10000*d v < 2642*n →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    14 ≤ R.ncard → 17 ≤ C R → 1724*n^2 < 100000*C R → 100000*C R < 2182*n^2 →
    ¬ (G.induce R).Colorable 3 →
    (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2*(N x ∪ N y ∪ N z).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    R.ncard + d u + d v = n →
    (∃ S ⊆ R, ¬ (G.induce S).Colorable 3 ∧
      (∀ x ∈ S, 3 ≤ (S ∩ N x).ncard) ∧
      (∀ x ∈ S, (G.induce (S \ {x})).Colorable 3) ∧
      ∃ a, ∃ p : (G.induce S).Walk a a, p.IsCycle ∧ Odd p.length ∧ 5 ≤ p.length) →
    (∀ f : V → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, f x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f x * f y else 0)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  intro five more V _ G
  dsimp only
  intro hTF hn h4 _ heLo heHi hMoment hAlpha hC5 _ hDensity hCube hComp hMin hEdge
    hHeavy hTriple hFourCycle
  obtain ⟨w, hwMin, hwLow, hwAdj⟩ := hMin
  obtain ⟨u, v, huv, hOrder, hHalf, huLo, huHi, hvLo, hvHi, hMax,
    hRsize, hRedges, hRlo, hRhi, hRnot3⟩ := hHeavy
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  change ¬ (G.induce R).Colorable 3 at hRnot3
  have hDisjoint : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro x hux hvx
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF v) huv.symm hvx
      (G.ne_of_adj hux) hux
  have hRcard : R.ncard + (N u).ncard + (N v).ncard = Fintype.card V := by
    have h := Set.ncard_compl_add_ncard (N u ∪ N v)
    have hR : R = (N u ∪ N v)ᶜ := by ext x; simp [R]
    rw [hR, Nat.add_assoc, ← Set.ncard_union_eq hDisjoint]
    simpa only [Nat.card_eq_fintype_card] using h
  obtain ⟨S, hSR, hS3, hSdeg, hSdelete⟩ := critical_core G R hRnot3
  have hSTF : (G.induce S).CliqueFree 3 :=
    (G.cliqueFree_induce_iff S 3).mpr hTF.cliqueFreeOn
  obtain ⟨a, p, hpCycle, hpOdd, hpLength⟩ := odd_cycle_of_not_two_colorable
    (G.induce S) hSTF (fun h => hS3 (h.mono (by decide)))
  by_contra hNoCut
  have hFrac (f : V → ℚ) (hbox : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (hmass : (Fintype.card V : ℚ) / 2 ≤ ∑ x, f x) :
      (Fintype.card V : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then f x * f y else 0) := by
    by_contra! hcost
    exact hNoCut (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half_half
      G f hbox hmass hcost)
  by_cases h5 : G.Colorable 5
  · exact five V G u v w hTF hn h4 h5 heLo heHi hMoment hAlpha hC5 hDensity hCube hComp
      hwMin hwLow hwAdj hEdge huv hOrder hHalf huLo huHi hvLo hvHi hMax hRsize hRedges hRlo hRhi
      hRnot3 hTriple hFourCycle hRcard ⟨S, hSR, hS3, hSdeg, hSdelete, a, p, hpCycle, hpOdd, hpLength⟩ hFrac
  · exact more V G u v w hTF hn h4 h5 heLo heHi hMoment hAlpha hC5 hDensity hCube hComp
      hwMin hwLow hwAdj hEdge huv hOrder hHalf huLo huHi hvLo hvHi hMax hRsize hRedges hRlo hRhi
      hRnot3 hTriple hFourCycle hRcard ⟨S, hSR, hS3, hSdeg, hSdelete, a, p, hpCycle, hpOdd, hpLength⟩ hFrac

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1
