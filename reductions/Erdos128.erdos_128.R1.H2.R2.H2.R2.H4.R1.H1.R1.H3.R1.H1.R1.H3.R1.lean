import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1

/-!
The seven possible color and neighborhood cells still admit feasible LP points.
A shortest odd cycle in the remainder gives a finer partition by adjacency to
its vertices. For a long cycle, each residual vertex meets at most two of its
positions. For a five-cycle this also holds outside the remainder.
-/

open scoped BigOperators
open Finset
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1

/-- The remainder has a five-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∀ f : ℕ → R, (∀ i < 5, G.Adj (f i).1 (f ((i + 1) % 5)).1) →
    Function.Injective (fun i : Fin 5 => f i.1) →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (f i.1).1).card ≤ 2) →
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (f i.1).1 x))
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- The shortest residual odd cycle has length at least seven. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∀ k : ℕ, 7 ≤ k → Odd k →
    ∀ f : ℕ → R, (∀ i < k, G.Adj (f i).1 (f ((i + 1) % k)).1) →
    (∀ l < k, Odd l → ¬ ∃ g : ℕ → R, ∀ i < l, G.Adj (g i).1 (g ((i + 1) % l)).1) →
    Function.Injective (fun i : Fin k => f i.1) →
    (∀ x : R, (univ.filter fun i : Fin k => G.Adj x.1 (f i.1).1).card ≤ 2) →
    let p := fun x => (q x, fun i : Fin k => decide (G.Adj (f i.1).1 x))
    (∀ w : (Fin 3 × Fin 3) × (Fin k → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

section Helpers

private lemma colorable_two_of_no_odd_walk {V : Type} (G : SimpleGraph V)
    (hno : ∀ L, Odd L →
      ¬ ∃ f : ℕ → V, ∀ i < L, G.Adj (f i) (f ((i + 1) % L))) :
    G.Colorable 2 := by
  classical
  have hno_walk : ∀ (u : V) (p : G.Walk u u), ¬ Odd p.length := by
    intro u p hodd
    have hpos : 0 < p.length := by rcases hodd with ⟨m, hm⟩; omega
    exact hno p.length hodd (cyclic_of_walk p hpos)
  -- For each connected component, pick a canonical representative and walk to every vertex in it.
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
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
  have hsame : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) := by rw [hcomp]
  set p := Classical.choice (hreach u) with hp_def
  set q := Classical.choice (hreach v) with hq_def
  let q' : G.Walk (rep (G.connectedComponentMk u)) v := q.copy hsame.symm rfl
  have hqlen : q'.length = q.length := SimpleGraph.Walk.length_copy q hsame.symm rfl
  let w : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    p.append (SimpleGraph.Walk.cons huv q'.reverse)
  have hw_len : w.length = p.length + 1 + q.length := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hqlen]
    omega
  have hnotodd := hno_walk _ w
  rw [hw_len] at hnotodd
  have hdiff : distParity u ≠ distParity v := by
    intro heq
    dsimp only [distParity] at heq
    rw [decide_eq_decide, ← hp_def, ← hq_def] at heq
    apply hnotodd
    rcases Nat.even_or_odd p.length with hp | hp
    · have hq := heq.mp hp
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · have hq : Odd q.length := by
        rcases Nat.even_or_odd q.length with hqe | hqo
        · exfalso; exact (Nat.not_even_iff_odd.mpr hp) (heq.mpr hqe)
        · exact hqo
      rcases hp with ⟨a, ha⟩; rcases hq with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
  cases hu : distParity u <;> cases hv : distParity v <;> simp_all

/-- A shortest odd closed walk is a cycle, and no vertex meets three of
its positions. Three such neighbors give three arcs, one forming a shorter odd walk. -/
private lemma shortest_odd_walk_properties {V : Type} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L)
    (f : ℕ → V) (hf : ∀ i < L, G.Adj (f i) (f ((i + 1) % L)))
    (hL_min : ∀ L' < L, Odd L' →
      ¬ ∃ g : ℕ → V, ∀ i < L', G.Adj (g i) (g ((i + 1) % L'))) :
    Function.Injective (fun i : Fin L => f i.1) ∧
      ∀ x : V, (univ.filter fun i : Fin L => G.Adj x (f i.1)).card ≤ 2 := by
  -- Step 1: f is injective on Fin L
  have hinj : ∀ a b : Fin L, f a.1 = f b.1 → a = b := by
    have hlt_ne : ∀ i j, i < j → j < L → f i ≠ f j := by
      intro i j hij hjL heq
      set L1 := j - i
      set L2 := L - (j - i)
      have h12 : L1 + L2 = L := by omega
      have hex1 : ∃ g : ℕ → V, ∀ t < L1, G.Adj (g t) (g ((t + 1) % L1)) := by
        refine ⟨fun t => f (i + t), fun t ht => ?_⟩
        by_cases hlast : t + 1 = L1
        · dsimp only; rw [hlast, Nat.mod_self, add_zero]
          have h := hf (i + t) (by omega)
          have e1 : (i + t + 1) % L = j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [e1, ← heq] at h; exact h
        · dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
          have h := hf (i + t) (by omega)
          have e1 : (i + t + 1) % L = i + (t + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [e1] at h; exact h
      have hex2 : ∃ g : ℕ → V, ∀ t < L2, G.Adj (g t) (g ((t + 1) % L2)) := by
        refine ⟨fun t => if t < i then f t else f (t + L1), fun t ht => ?_⟩
        by_cases hlast : t + 1 = L2
        · rw [hlast, Nat.mod_self]
          have hge : ¬ t < i := by omega
          simp only [hge, ↓reduceIte]
          have h := hf (L - 1) (by omega)
          have e1 : (L - 1 + 1) % L = 0 := by
            have : L - 1 + 1 = L := by omega
            rw [this, Nat.mod_self]
          rw [e1] at h
          have e2 : t + L1 = L - 1 := by omega
          rw [e2]
          by_cases hi0 : 0 < i
          · simp [hi0, h]
          · have hi0' : i = 0 := by omega
            simp only [hi0, ↓reduceIte, zero_add]
            have e3 : L1 = j := by omega
            rw [e3, ← heq, hi0']; exact h
        · rw [Nat.mod_eq_of_lt (by omega)]
          by_cases ht1 : t + 1 < i
          · have ht0 : t < i := by omega
            simp only [ht0, ht1, ↓reduceIte]
            have h := hf t (by omega)
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
          · by_cases ht0 : t < i
            · simp only [ht0, ht1, ↓reduceIte]
              have hti : t + 1 = i := by omega
              have h := hf t (by omega)
              rw [Nat.mod_eq_of_lt (by omega), hti, heq] at h
              have e1 : t + 1 + L1 = j := by omega
              rw [e1]; exact h
            · simp only [ht0, ht1, ↓reduceIte]
              have h := hf (t + L1) (by omega)
              have e1 : (t + L1 + 1) % L = t + 1 + L1 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [e1] at h; exact h
      rcases Nat.even_or_odd L1 with h1e | h1o
      · have h2o : Odd L2 := by
          rcases h1e with ⟨a, ha⟩; rcases hL_odd with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        exact hL_min L2 (by omega) h2o hex2
      · exact hL_min L1 (by omega) h1o hex1
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hab (hlt_ne a.1 b.1 hlt b.2)
    · exact Fin.ext heq
    · exact absurd hab.symm (hlt_ne b.1 a.1 hgt a.2)
  -- Step 2: Every vertex x has at most 2 neighbors among {f i | i : Fin L}
  have hnb_le2 : ∀ x : V, ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card ≤ 2 := by
    intro x
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ ((univ : Finset (Fin L)).filter (fun i => G.Adj x (f i.1))).card := hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    -- Extract three distinct elements of T, sorted by value
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
        ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a.1 < b.1 ∧ b.1 < c.1 ∧ c.1 < L := by
      obtain ⟨u, hu, hT1⟩ : ∃ u ∈ T, (T.erase u).card = 2 := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact ⟨u, hu, by rw [Finset.card_erase_of_mem hu, hTcard]⟩
      obtain ⟨v, hv, hT2⟩ : ∃ v ∈ T.erase u, ((T.erase u).erase v).card = 1 := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase u).card)
        exact ⟨v, hv, by rw [Finset.card_erase_of_mem hv, hT1]⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hT2
      have hw' : w ∈ (T.erase u).erase v := by rw [hw]; simp
      have hvT : v ∈ T := Finset.mem_of_mem_erase hv
      have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvw : v ≠ w := (Finset.mem_erase.mp hw').1.symm
      have huw : u ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw')).1.symm
      have ne1 : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
      have ne2 : v.1 ≠ w.1 := fun e => hvw (Fin.ext e)
      have ne3 : u.1 ≠ w.1 := fun e => huw (Fin.ext e)
      rcases lt_or_gt_of_ne ne1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne ne2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne ne3 with h3' | h3'
      · exact ⟨u, hu, v, hvT, w, hwT, h1, h2, w.2⟩
      · omega
      · exact ⟨u, hu, w, hwT, v, hvT, h3', h2, v.2⟩
      · exact ⟨w, hwT, u, hu, v, hvT, h3', h1, v.2⟩
      · exact ⟨v, hvT, u, hu, w, hwT, h1, h3', w.2⟩
      · exact ⟨v, hvT, w, hwT, u, hu, h2, h3', u.2⟩
      · omega
      · exact ⟨w, hwT, v, hvT, u, hu, h2, h1, u.2⟩
    have hxa : G.Adj x (f a.1) := (Finset.mem_filter.mp (hTsub ha)).2
    have hxb : G.Adj x (f b.1) := (Finset.mem_filter.mp (hTsub hb)).2
    have hxc : G.Adj x (f c.1) := (Finset.mem_filter.mp (hTsub hc)).2
    set d1 := b.1 - a.1
    set d2 := c.1 - b.1
    set d3 := L - (c.1 - a.1)
    have hd1_ge2 : 2 ≤ d1 := by
      by_contra h1
      have : b.1 = a.1 + 1 := by omega
      have hadj := hf a.1 a.2
      rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
      exact hcf {x, f a.1, f b.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxb, hadj⟩)
    have hd2_ge2 : 2 ≤ d2 := by
      by_contra h1
      have : c.1 = b.1 + 1 := by omega
      have hadj := hf b.1 b.2
      rw [Nat.mod_eq_of_lt (by omega), ← this] at hadj
      exact hcf {x, f b.1, f c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxb, hxc, hadj⟩)
    have hd3_ge2 : 2 ≤ d3 := by
      by_contra h1
      have hcL : c.1 = L - 1 := by omega
      have ha0 : a.1 = 0 := by omega
      have hadj := hf c.1 c.2
      have e1 : (c.1 + 1) % L = a.1 := by rw [hcL, ha0, show L - 1 + 1 = L by omega, Nat.mod_self]
      rw [e1] at hadj
      exact hcf {x, f c.1, f a.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxc, hxa, hadj⟩)
    have hsumd : d1 + d2 + d3 = L := by omega
    -- One of d1, d2, d3 is odd, giving a shorter odd cyclic walk!
    rcases Nat.even_or_odd d1 with h1e | h1o
    · rcases Nat.even_or_odd d2 with h2e | h2o
      · have h3o : Odd d3 := by
          rcases h1e with ⟨p, hp⟩; rcases h2e with ⟨q, hq⟩; rcases hL_odd with ⟨r, hr⟩
          exact ⟨r - p - q, by omega⟩
        have h3o2 : Odd (d3 + 2) := by rcases h3o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
        have e1 : c.1 % L = c.1 := Nat.mod_eq_of_lt c.2
        have e2 : (c.1 + d3) % L = a.1 := by
          have : c.1 + d3 = L + a.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
        exact hL_min (d3 + 2) (by omega) h3o2
          (arc_cycle (by omega) f hf x c.1 d3 (by omega) (by rw [e1]; exact hxc) (by rw [e2]; exact hxa))
      · have h2o2 : Odd (d2 + 2) := by rcases h2o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
        have e1 : b.1 % L = b.1 := Nat.mod_eq_of_lt b.2
        have e2 : (b.1 + d2) % L = c.1 := by
          have : b.1 + d2 = c.1 := by omega
          rw [this, Nat.mod_eq_of_lt c.2]
        exact hL_min (d2 + 2) (by omega) h2o2
          (arc_cycle (by omega) f hf x b.1 d2 (by omega) (by rw [e1]; exact hxb) (by rw [e2]; exact hxc))
    · have h1o2 : Odd (d1 + 2) := by rcases h1o with ⟨p, hp⟩; exact ⟨p + 1, by omega⟩
      have e1 : a.1 % L = a.1 := Nat.mod_eq_of_lt a.2
      have e2 : (a.1 + d1) % L = b.1 := by
        have : a.1 + d1 = b.1 := by omega
        rw [this, Nat.mod_eq_of_lt b.2]
      exact hL_min (d1 + 2) (by omega) h1o2
        (arc_cycle (by omega) f hf x a.1 d1 (by omega) (by rw [e1]; exact hxa) (by rw [e2]; exact hxb))
  exact ⟨hinj, hnb_le2⟩

private lemma odd_walk_length_ge_five {V : Type} (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) {k : ℕ} (hk : Odd k) (f : ℕ → V)
    (hf : ∀ i < k, G.Adj (f i) (f ((i + 1) % k))) : 5 ≤ k := by
  have h1ne : k ≠ 1 := by
    intro heq
    have he := hf 0 (by omega)
    rw [heq] at he
    norm_num at he
  have h3ne : k ≠ 3 := by
    intro heq
    have e0 := hf 0 (by omega)
    have e1 := hf 1 (by omega)
    have e2 := hf 2 (by omega)
    rw [heq] at e0 e1 e2
    norm_num at e0 e1 e2
    exact hTF {f 0, f 1, f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e0, e2.symm, e1⟩)
  obtain ⟨j, hj⟩ := hk
  omega

private lemma refined_cut {V K : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (hno : ¬ ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    ∀ w : K → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (Fintype.card V : ℚ) ^ 2 <
        25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0 := by
  intro w hw hm
  by_contra! hcost
  exact hno (fractional_sparse_half G (fun x => w (p x)) (fun x => hw (p x)) hm hcost)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 V _ G c n e N d E hTF hn hc hlo hhi hD hmom hα hC5
    hpair htriple hquad hcub hcomp hdeg hmin hsum hedge hC4
  classical
  obtain ⟨u, v, huv, hd, h41, h4e, hmax, hcard, hRhalf, hRlo, hRsize, hRhi,
    hUV, hRnb, hcuts⟩ := hedge
  let R := Set.univ \ (N u ∪ N v)
  have hRtf : (G.induce R).CliqueFree 3 := by
    intro t ht
    apply hTF (t.map ⟨Subtype.val, Subtype.val_injective⟩)
    refine ⟨?_, by simp [ht.2]⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
  have hodd : ∃ k, Odd k ∧
      ∃ f : ℕ → R, ∀ i < k, (G.induce R).Adj (f i) (f ((i + 1) % k)) := by
    by_contra hnone
    apply hRnb (colorable_two_of_no_odd_walk _ ?_)
    intro l ho hex
    exact hnone ⟨l, ho, hex⟩
  let k := Nat.find hodd
  obtain ⟨hk, f, hf⟩ := Nat.find_spec hodd
  change Odd k at hk
  change ∀ i < k, (G.induce R).Adj (f i) (f ((i + 1) % k)) at hf
  have hshort : ∀ l < k, Odd l →
      ¬ ∃ g : ℕ → R, ∀ i < l, (G.induce R).Adj (g i) (g ((i + 1) % l)) :=
    fun l hl ho hex => Nat.find_min hodd hl ⟨ho, hex⟩
  obtain ⟨hinj, hnb⟩ := shortest_odd_walk_properties _ hRtf hk f hf hshort
  by_contra hno
  by_cases h5 : k = 5
  · have hf5 : ∀ i < 5, (G.induce R).Adj (f i) (f ((i + 1) % 5)) := by
      simpa only [h5] using hf
    have hi5 : Function.Injective (fun i : Fin 5 => f i.1) := by
      intro a b hab
      have h := @hinj (Fin.cast h5.symm a) (Fin.cast h5.symm b) hab
      exact Fin.ext (congrArg (fun i : Fin k => i.val) h)
    have hn5 : ∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (f i.1).1).card ≤ 2 := by
      have hlt : ∀ l < 5, Odd l →
          ¬ ∃ g : ℕ → V, ∀ i < l, G.Adj (g i) (g ((i + 1) % l)) := by
        intro l hl ho ⟨g, hg⟩
        have := odd_walk_length_ge_five G hTF ho g hg
        omega
      exact (shortest_odd_walk_properties G hTF (by decide : Odd (5 : ℕ))
        (fun i => (f i).1) hf5 hlt).2
    exact hno (h1 V G c u v hTF hn huv hd h41 hlo hhi h4e hmax hcard
      hRhalf hRsize hRlo hRhi hUV hdeg hmin hc hα hpair hC4 f hf5 hi5 hn5
      (refined_cut G _ hno) hcuts)
  · have h7 : 7 ≤ k := by
      have hge := odd_walk_length_ge_five (G.induce R) hRtf hk f hf
      obtain ⟨j, hj⟩ := hk
      omega
    exact hno (h2 V G c u v hTF hn huv hd h41 hlo hhi h4e hmax hcard
      hRhalf hRsize hRlo hRhi hUV hdeg hmin hc hα hpair hC4 k h7 hk f hf hshort hinj hnb
      (refined_cut G _ hno) hcuts)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
