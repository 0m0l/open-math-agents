import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1

/-!
Choose a residual five-cycle with maximum total degree. A residual vertex
adjacent to both neighbors of one cycle position cannot improve that position.
The two-neighbor profiles also inherit the five-cycle's adjacency restrictions.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

private def remainder {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  Set.univ \ (G.neighborSet u ∪ G.neighborSet v)

private def label {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v x : V) :
    Fin 3 × Fin 3 :=
  (c x, if x ∈ G.neighborSet u then 0 else if x ∈ G.neighborSet v then 1 else 2)

private def Core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V) : Prop :=
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := remainder G u v
    G.CliqueFree 3 ∧ 36 ≤ n ∧ G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧
    3 * n ^ 2 < 25 * e ∧ 8 * e ≤ n ^ 2 ∧ 4 * e ≤ n * (d u + d v) ∧
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧
    d u + d v + R.ncard = n ∧ n ≤ 2 * R.ncard ∧ 25 * R.ncard < 13 * n ∧
    n ^ 2 < 50 * E R ∧ 200 * E R < 9 * n ^ 2 ∧ 2 * n ^ 2 < 125 * E (N u ∪ N v) ∧
    (∀ x, 10 * d x < 3 * n) ∧ (∃ x, 4 * d x ≤ n) ∧
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) ∧
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) ∧
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) ∧
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
    let q := label G c u v
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S))

private def SparseHalf {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private def IsCycle {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : Prop :=
  (∀ i, G.Adj (g i).1 (g (i + 1)).1) ∧ Function.Injective g

private def Hits {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) (x : V) (i : Fin 5) : Prop :=
  G.Adj (g (i - 1)).1 x ∧ G.Adj (g (i + 1)).1 x

private noncomputable def degree_sum {V : Type} {G : SimpleGraph V} {u v : V}
    (g : Fin 5 → remainder G u v) : ℕ :=
  ∑ i, (G.neighborSet (g i).1).ncard

private def Profile {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) {u v : V} (g : Fin 5 → remainder G u v) : Prop :=
  let n := Fintype.card V
  let p := fun x => (label G c u v x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  IsCycle g ∧
  (∀ f : Fin 5 → remainder G u v, IsCycle f → degree_sum f ≤ degree_sum g) ∧
  degree_sum g ≤ 2 * n ∧
  (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) ∧
  (∀ (x : remainder G u v) i, Hits g x.1 i →
    (G.neighborSet x.1).ncard ≤ (G.neighborSet (g i).1).ncard) ∧
  (∀ x y i j, G.Adj x y → Hits g x i → Hits g y j → j = i + 1 ∨ j = i - 1) ∧
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
    (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)

private lemma prev_next (i : Fin 5) : (i - 1) + 1 = i :=
  (by decide : ∀ i : Fin 5, (i - 1) + 1 = i) i

private lemma next_prev (i : Fin 5) : (i + 1) - 1 = i :=
  (by decide : ∀ i : Fin 5, (i + 1) - 1 = i) i

private lemma triangle {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
  ht {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

private lemma cycle_hits_unique {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g)
    {i j : Fin 5} (hh : Hits g (g j).1 i) : j = i := by
  have positions : j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = (i + 1) + 1 ∨ j = (i - 1) - 1 :=
    (by decide : ∀ i j : Fin 5,
      j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = (i + 1) + 1 ∨ j = (i - 1) - 1) i j
  rcases positions with h | rfl | rfl | rfl | rfl
  · exact h
  · exact (hh.2.ne rfl).elim
  · exact (hh.1.ne rfl).elim
  · have eq : (((i + 1) + 1) + 1) + 1 = i - 1 :=
      (by decide : ∀ i : Fin 5, (((i + 1) + 1) + 1) + 1 = i - 1) i
    have h := hg.1 (((i + 1) + 1) + 1)
    rw [eq] at h
    exact (triangle ht (hg.1 ((i + 1) + 1)) hh.1.symm h).elim
  · have eq : ((i + 1) + 1) + 1 = (i - 1) - 1 :=
      (by decide : ∀ i : Fin 5, ((i + 1) + 1) + 1 = (i - 1) - 1) i
    have h := hg.1 ((i + 1) + 1)
    rw [eq] at h
    exact (triangle ht hh.2.symm h.symm (hg.1 (i + 1))).elim

private lemma replace_cycle {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g)
    (i : Fin 5) (x : remainder G u v) (hx : Hits g x.1 i) :
    IsCycle (Function.update g i x) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      have ne : i + 1 ≠ i := (by decide : ∀ i : Fin 5, i + 1 ≠ i) i
      simpa only [Function.update_self, Function.update_of_ne ne] using hx.2.symm
    · by_cases hk : j + 1 = i
      · have eq : j = i - 1 := by rw [← hk, next_prev]
        rw [Function.update_of_ne hj, hk, Function.update_self, eq]
        exact hx.1
      · simpa only [Function.update_of_ne hj, Function.update_of_ne hk] using hg.1 j
  · intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact (hb (cycle_hits_unique ht hg (hab ▸ hx))).elim
    · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact (ha (cycle_hits_unique ht hg (hab.symm ▸ hx))).elim
    · exact hg.2 (by simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hab)

private lemma best_cycle {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) (f : Fin 5 → remainder G u v) (hf : IsCycle f) :
    ∃ g : Fin 5 → remainder G u v, IsCycle g ∧
      (∀ f : Fin 5 → remainder G u v, IsCycle f → degree_sum f ≤ degree_sum g) ∧
      ∀ (x : remainder G u v) i, Hits g x.1 i →
        (G.neighborSet x.1).ncard ≤ (G.neighborSet (g i).1).ncard := by
  classical
  let s := univ.filter (fun g : Fin 5 → remainder G u v => IsCycle g)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image s degree_sum
    ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
  have hg' := (mem_filter.mp hg).2
  refine ⟨g, hg', fun f hf => hmax f (mem_filter.mpr ⟨mem_univ _, hf⟩), fun x i hx => ?_⟩
  have h := hmax (Function.update g i x)
    (mem_filter.mpr ⟨mem_univ _, replace_cycle ht hg' i x hx⟩)
  unfold degree_sum at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  simp only [Function.update_self] at h
  have he : (∑ j ∈ (univ : Finset (Fin 5)).erase i,
      (G.neighborSet (Function.update g i x j).1).ncard) =
      ∑ j ∈ (univ : Finset (Fin 5)).erase i, (G.neighborSet (g j).1).ncard :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he] at h
  exact Nat.le_of_add_le_add_left h

private lemma cycle_filter {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} (hg : IsCycle g) (x : V) :
    (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2 := by
  apply (by decide : ∀ s : Finset (Fin 5), (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2)
  intro i hi hi'
  exact triangle ht (mem_filter.mp hi).2 (mem_filter.mp hi').2 (hg.1 i)

private lemma degree_sum_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (g : Fin 5 → remainder G u v)
    (hf : ∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) :
    degree_sum g ≤ 2 * Fintype.card V := by
  have h (i : Fin 5) : (G.neighborSet (g i).1).ncard =
      ∑ x : V, if G.Adj x (g i).1 then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def,
      SimpleGraph.neighborFinset_eq_filter]
    simp only [Finset.card_filter, G.adj_comm]
  unfold degree_sum
  simp_rw [h]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x : V, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [Finset.card_filter] using hf x
    _ = _ := by simp [Nat.mul_comm]

private lemma adjacent_centers {V : Type} {G : SimpleGraph V} {u v : V}
    (ht : G.CliqueFree 3) {g : Fin 5 → remainder G u v} {x y : V} {i j : Fin 5}
    (hxy : G.Adj x y) (hx : Hits g x i) (hy : Hits g y j) :
    j = i + 1 ∨ j = i - 1 := by
  by_contra h
  have shared : ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1) :=
    (by decide : ∀ i j : Fin 5, ¬ (j = i + 1 ∨ j = i - 1) →
      ∃ k : Fin 5, (k = i - 1 ∨ k = i + 1) ∧ (k = j - 1 ∨ k = j + 1)) i j h
  obtain ⟨k, hkx, hky⟩ := shared
  have adjx : G.Adj (g k).1 x := hkx.elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hx.2)
  have adjy : G.Adj (g k).1 y := hky.elim (fun e => e.symm ▸ hy.1) (fun e => e.symm ▸ hy.2)
  exact triangle ht adjx adjy hxy

/-- A degree-maximal residual five-cycle whose anchors all have degree at most n/4. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ i : Fin 5, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
    (∑ i, d (g i).1) ≤ 2 * n →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) →
    (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∀ i, 4 * d (g i).1 ≤ n) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

/-- A degree-maximal residual five-cycle with a high-degree anchor and low-degree neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V)
    (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let q := fun x => (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
    let p := fun x => (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
    G.CliqueFree 3 → 36 ≤ n → G.Adj u v → d u ≤ d v → 41 * n < 250 * d u →
    3 * n ^ 2 < 25 * e → 8 * e ≤ n ^ 2 → 4 * e ≤ n * (d u + d v) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
    n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → 2 * n ^ 2 < 125 * E (N u ∪ N v) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    (∀ i : Fin 5, G.Adj (g i).1 (g (i + 1)).1) → Function.Injective g →
    (∑ i, d (g i).1) ≤ 2 * n →
    (∀ x : V, (univ.filter fun i : Fin 5 => G.Adj x (g i).1).card ≤ 2) →
    (∀ (x : R) i, G.Adj (g (i - 1)).1 x.1 → G.Adj (g (i + 1)).1 x.1 → d x.1 ≤ d (g i).1) →
    (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) →
    (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
      ∀ T : Set V, Disjoint S T → G.IsIndepSet T →
      S.ncard ≤ n / 2 → n / 2 ≤ S.ncard + T.ncard →
      (n ^ 2 / 50 + 1) * T.ncard ≤ T.ncard * E S + (n / 2 - S.ncard) * (E (S ∪ T) - E S)) →
    (∃ i, n < 4 * d (g i).1 ∧ 4 * d (g (i - 1)).1 < n ∧ 4 * d (g (i + 1)).1 < n) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro hl hh V instV G instG c u v n e N d E R q ht hn huv hdu h41 hlo hhi h4 hmax hcard
    hhalf hsize hrlo hrhi huvlo hdeg hmin hc hind hpair _hC4 f hf hinj _hfilter p _hp hcuts
  classical
  by_contra hno
  let f' : Fin 5 → remainder G u v := fun i => f i.1
  have hf' : IsCycle f' := by
    refine ⟨fun i => ?_, hinj⟩
    have h : (i + 1 : Fin 5).val = (i.1 + 1) % 5 :=
      (by decide : ∀ i : Fin 5, (i + 1 : Fin 5).val = (i.1 + 1) % 5) i
    exact (by simpa only [f', h] using hf i.1 i.2)
  obtain ⟨g, hg, _hbest, hs⟩ := best_cycle ht f' hf'
  have hnbr := cycle_filter ht hg
  have hsum_g := degree_sum_bound g hnbr
  have hcut_g : ∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x)) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then
        w (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x)) *
        w (q y, fun i : Fin 5 => decide (G.Adj (g i).1 y)) else 0 := by
    intro w hw hm
    by_contra! hb
    exact hno (fractional_sparse_half G _ (fun x => hw _) hm hb)
  by_cases hlow : ∀ i, 4 * (G.neighborSet (g i).1).ncard ≤ Fintype.card V
  · exact hno (hl V G c u v g ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi huvlo
      hdeg hmin hc hind hpair hg.1 hg.2 hsum_g hnbr (fun x i ha hb => hs x i ⟨ha, hb⟩) hcut_g hcuts hlow)
  · push Not at hlow
    obtain ⟨i, hi⟩ := hlow
    have hp' := hmax _ _ (hg.1 (i - 1))
    rw [prev_next] at hp'
    have hn' := hmax _ _ (hg.1 i)
    have hsum : 2 * (d u + d v) ≤ n := by omega
    change n < 4 * d (g i).1 at hi
    refine hno (hh V G c u v g ht hn huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi huvlo
      hdeg hmin hc hind hpair hg.1 hg.2 hsum_g hnbr (fun x i ha hb => hs x i ⟨ha, hb⟩) hcut_g hcuts ⟨i, hi, ?_, ?_⟩)
    · change 4 * d (g (i - 1)).1 < n
      omega
    · change 4 * d (g (i + 1)).1 < n
      omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
