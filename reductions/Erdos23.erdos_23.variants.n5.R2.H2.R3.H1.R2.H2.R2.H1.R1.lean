import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2

/-!
# Dominating sets in a triangle-free graph on 22 vertices

Credit: @drobison00

A dominating set D partitions the vertices into induced stars centered in D.
Independently reversing the colors of each star forces at least 22 - |D| edges
across the cut. Each edge between stars contributes half an edge in expectation
to the monochromatic count. Hence a counterexample with m edges must have
m + |D| ≥ 58 for every dominating set D.

In a maximal triangle-free graph of positive minimum degree, every neighborhood
dominates. Using a vertex of minimum degree excludes m ≤ 53. Two dominating
vertices also suffice to color the graph through a five-cycle, which the parent
reduction handles. The remaining cases distinguish the existence of a dominating
triple and require at least 55 or 54 edges respectively.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1

open Finset SimpleGraph
open scoped BigOperators Classical

private lemma star_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (D : Finset (Fin 22))
    (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) :
    ∃ c : Fin 22 → Bool,
      (∑ i,∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) + Dᶜ.card ≤ G.edgeFinset.card := by
  classical
  let f (i : Fin 22) : Fin 22 := if h : i ∈ D then i else (dom i h).choose
  have fc (i : Fin 22) : f i ∈ D := by
    by_cases h : i ∈ D
    · simpa [f,h] using h
    · simpa [f,h] using (dom i h).choose_spec.1
  have fe {i : Fin 22} (h : i ∈ D) : f i = i := by simp [f,h]
  have fa {i : Fin 22} (h : i ∉ D) : G.Adj i (f i) := by
    simpa [f,h] using (dom i h).choose_spec.2
  let c (T : Finset (Fin 22)) (i : Fin 22) := decide (f i ∈ T ↔ i ∈ D)
  let bad (T : Finset (Fin 22)) (i j : Fin 22) : ℕ :=
    if G.Adj i j ∧ c T i = c T j then 1 else 0
  let ext (i j : Fin 22) : ℕ := if G.Adj i j ∧ f i ≠ f j then 1 else 0
  have count (i j : Fin 22) : 2 * (∑ T : Finset (Fin 22), bad T i j) =
      2^22 * ext i j := by
    by_cases edge : G.Adj i j
    · by_cases same : f i = f j
      · have opp : ¬(i ∈ D ↔ j ∈ D) := by
          intro h
          by_cases hi : i ∈ D
          · exact edge.ne ((fe hi).symm.trans (same.trans (fe (h.mp hi))))
          · have hj : j ∉ D := fun hj => hi (h.mpr hj)
            have ji : G.Adj j (f i) := same ▸ fa hj
            exact tri _ (is3Clique_triple_iff.mpr ⟨edge, fa hi, ji⟩)
        have never (T : Finset (Fin 22)) : c T i ≠ c T j := by
          by_cases ht : f j ∈ T <;> by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp_all [c]
        simp [bad, ext, same, never]
      · have toggle := Erdos23SparseAverage.toggle_count
            (fun T : Finset (Fin 22) => c T i = c T j) (f i) (by
              intro T
              by_cases ht : f i ∈ T <;> by_cases hs : f j ∈ T <;>
                by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;>
                simp [c,Finset.mem_symmDiff, Ne.symm same, ht, hs, hi, hj])
        rw [Finset.card_filter] at toggle
        simpa only [bad, ext, edge, true_and, if_pos same, Fintype.card_fin, mul_one] using toggle
    · simp [bad, ext, edge]
  let mark (i j : Fin 22) : ℕ := if i ∉ D ∧ j = f i then 1 else 0
  have pay (i j : Fin 22) : ext i j + mark i j + mark j i ≤ if G.Adj i j then 1 else 0 := by
    by_cases a : i ∉ D ∧ j = f i
    · obtain ⟨hi,rfl⟩ := a
      simp [ext,mark,hi,fc,fe (fc i),fa hi]
    by_cases b : j ∉ D ∧ i = f j
    · obtain ⟨hj,rfl⟩ := b
      simp [ext,mark,hj,fc,fe (fc j),(fa hj).symm]
    by_cases e : G.Adj i j <;> simp [ext,mark,a,b,e] <;> split <;> decide
  have marks : (∑ i, ∑ j, mark i j) = Dᶜ.card := by
    have single (i : Fin 22) : (∑ j, mark i j) = if i ∈ Dᶜ then 1 else 0 := by
      by_cases h : i ∈ D <;> simp [mark,h]
    simp only [single, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have adjSum : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2*G.edgeFinset.card := by
    have hr (i : Fin 22) : (∑ j, if G.Adj i j then (1:ℕ) else 0) = G.degree i := by
      rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]; simp
    simpa only [hr] using G.sum_degrees_eq_twice_card_edges
  have cap : (∑ i, ∑ j, ext i j) + 2*Dᶜ.card ≤ 2*G.edgeFinset.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin 22))) (fun i _ =>
      sum_le_sum (s := (univ : Finset (Fin 22))) (fun j _ => pay i j))
    have rev : (∑ i, ∑ j, mark j i) = Dᶜ.card := Finset.sum_comm.trans marks
    simp only [sum_add_distrib,marks,rev,adjSum] at h
    omega
  have avg : (∑ T : Finset (Fin 22), 2 * (∑ i, ∑ j, bad T i j)) =
      ∑ T : Finset (Fin 22), (∑ i, ∑ j, ext i j) := by
    calc
      _ = ∑ i, ∑ j, ∑ T, 2 * bad T i j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, 2^22 * ext i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, count]
      _ = _ := by simp [← Finset.mul_sum]
  obtain ⟨T,_,hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg.le
  exact ⟨c T, by change (∑ i, ∑ j, bad T i j) + Dᶜ.card ≤ _; omega⟩

set_option maxHeartbeats 1500000 in
private lemma pair_map (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (u v : Fin 22) (cover : ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) :
    ∃ f : Fin 22 → Fin 5, ∀ i j, G.Adj i j →
      (f i,f j) ∈ ({(0,1),(1,2),(2,3),(3,4),(0,4)} : Finset (Fin 5 × Fin 5)) ∨ (f j,f i) ∈ ({(0,1),(1,2),(2,3),(3,4),(0,4)} : Finset (Fin 5 × Fin 5)) := by
  have no {a x y : Fin 22} (xy : G.Adj x y) (ax : G.Adj a x) (ay : G.Adj a y) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨ax,ay,xy⟩)
  by_cases uv : G.Adj u v
  · have total (x : Fin 22) : G.Adj u x ∨ G.Adj v x := by
      rcases cover x with hx | hx | hx | hx
      · subst x; exact Or.inr uv.symm
      · subst x; exact Or.inl uv
      · exact Or.inl hx
      · exact Or.inr hx
    let f (x : Fin 22) : Fin 5 := if G.Adj u x then 1 else 0
    refine ⟨f, fun i j ij => ?_⟩
    by_cases hi : G.Adj u i <;> by_cases hj : G.Adj u j
    · exact (no ij hi hj).elim
    · simp only [f,if_pos hi,if_neg hj]; decide
    · simp only [f,if_neg hi,if_pos hj]; decide
    · exact (no ij ((total i).resolve_left hi) ((total j).resolve_left hj)).elim
  · let f (x : Fin 22) : Fin 5 := if x=u then 0 else if x=v then 3 else
        if G.Adj u x then (if G.Adj v x then 4 else 1) else 2
    refine ⟨f, fun i j ij => ?_⟩
    have ci := cover i
    have cj := cover j
    have nu := no (a := u) ij
    have nv := no (a := v) ij
    have ns := ij.symm
    have neq := ij.ne
    have vu : ¬G.Adj v u := fun h => uv h.symm
    dsimp only [f]
    split_ifs <;> first | decide | exfalso; grind

private lemma even_loss (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (c : Fin 22 → Bool) :
    Even (∑ i,∑ j, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) := by
  let H : SimpleGraph (Fin 22) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  letI : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ c i = c j))
  have r (i : Fin 22) : (∑ j,if H.Adj i j then (1:ℕ) else 0) = H.degree i := by
    rw [← Finset.sum_filter, ← H.neighborFinset_eq_filter]; simp
  change Even (∑ i,∑ j,if H.Adj i j then (1:ℕ) else 0)
  simp only [r,H.sum_degrees_eq_twice_card_edges,even_two_mul]

private lemma nb_dom (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maxi : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (neigh : ∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card)
    (v : Fin 22) : ∀ i ∉ G.neighborFinset v, ∃ j ∈ G.neighborFinset v, G.Adj i j := by
  intro i hi
  by_cases h : i = v
  · subst i
    have hp := (neigh v).trans Finset.card_image_le
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by omega)
    exact ⟨j,hj,(G.mem_neighborFinset v j).mp hj⟩
  · have hn : ¬G.Adj v i := fun e => hi ((G.mem_neighborFinset v i).mpr e)
    obtain ⟨j,hj,he⟩ := Erdos23LowDegree.common_neighbor maxi (Ne.symm h) hn
    exact ⟨j,(G.mem_neighborFinset v j).mpr hj,he⟩

/-- Graphs with a dominating triple. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  55 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34


/-- Graphs requiring at least four dominating vertices. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  54 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  (¬ ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x) →
  (∀ D : Finset (Fin 22), (∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
    58 ≤ G.edgeFinset.card + D.card) →
  (¬ ∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34


theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2.H1 := by
  classical
  intro three many G maxi loss best extremal distinct neigh sparse dense maxdegree
  by_cases hp : ∃ u v : Fin 22, ∀ x, x=u ∨ x=v ∨ G.Adj u x ∨ G.Adj v x
  · obtain ⟨u,v,huv⟩ := hp
    obtain ⟨f,hf⟩ := pair_map G maxi.1 u v huv
    obtain ⟨c,hc⟩ := Erdos23LowDegree.cycle_cut G f hf
    exact ⟨c,by omega⟩
  by_contra no
  push_neg at no
  have cap (D : Finset (Fin 22)) (dom : ∀ i ∉ D, ∃ v ∈ D, G.Adj i v) :
      58 ≤ G.edgeFinset.card + D.card := by
    obtain ⟨c,hc⟩ := star_cut G maxi.1 D dom
    have bad := no c
    obtain ⟨k,hk⟩ := even_loss G c
    have hcD := Finset.card_compl_add_card D
    simp only [Fintype.card_fin] at hcD
    omega
  have low : 54 ≤ G.edgeFinset.card := by
    by_contra! hm
    have small : ∃ v, G.degree v ≤ 4 := by
      by_contra! h
      have manydeg := Finset.sum_le_sum (s := (univ : Finset (Fin 22)))
        (fun v _ => show 5 ≤ G.degree v by have := h v; omega)
      rw [G.sum_degrees_eq_twice_card_edges] at manydeg
      norm_num at manydeg
      omega
    obtain ⟨v,hv⟩ := small
    have q := cap _ (nb_dom G maxi neigh v)
    rw [G.card_neighborFinset_eq_degree] at q
    omega
  by_cases h : ∃ D : Finset (Fin 22), D.card ≤ 3 ∧ ∀ i ∉ D, ∃ v ∈ D, G.Adj i v
  · obtain ⟨D,hD,hd⟩ := h
    have q := cap D hd
    obtain ⟨c,hc⟩ := three G maxi extremal distinct neigh (by omega) dense maxdegree hp cap ⟨D,hD,hd⟩
    exact (no c).not_ge hc
  · obtain ⟨c,hc⟩ := many G maxi extremal distinct neigh low dense maxdegree hp cap h
    exact (no c).not_ge hc

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2_H1_R1
