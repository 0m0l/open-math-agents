import OMAStatements.S_wp_chvatal_s_toughness_conjecture
import Mathlib.Tactic

/-!
Chvatal's toughness conjecture reduction into even orders n >= 6 and odd orders n >= 5.

Source: https://en.wikipedia.org/wiki/Graph_toughness
Credit: @ArjunCodess

Above H1 and H2 we prove unconditionally:
1. Antitonicity of graph toughness in the threshold parameter (`isTough_anti`) and universal
   t-toughness of every complete graph `⊤ : SimpleGraph (Fin n)` (`isTough_top`).
2. Graph connectivity from any positive toughness threshold (`connected_of_pos_tough`) and
   minimum vertex degree `>= 2` from `1`-toughness for `n >= 3` (`two_le_deg_of_one_le_tough`).
3. Complete unconditional Hamiltonicity of every `t`-tough graph (`t >= 1`) on `Fin 3` and
   `Fin 4` (`hamiltonian_fin_three_of_tough`, `hamiltonian_fin_four_of_tough`), together with
   threshold gluing `t = max t₁ t₂` across even (`n >= 6`) and odd (`n >= 5`) vertex counts.
-/

namespace OMA.R_wp_chvatal_s_toughness_conjecture_R1

/-- Toughness is antitone in the threshold parameter: if `t₁ ≤ t₂` and `G` is `t₂`-tough,
then `G` is `t₁`-tough. -/
private lemma isTough_anti {n : ℕ} {G : SimpleGraph (Fin n)} {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) (hG : OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t₂) :
    OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t₁ := by
  intro s _ hc
  have h2 : t₂ * (Nat.card (G.induce {v | v ∉ s}).ConnectedComponent : ℝ) ≤ (s.card : ℝ) :=
    hG s hc
  have hnonneg : (0 : ℝ) ≤ (Nat.card (G.induce {v | v ∉ s}).ConnectedComponent : ℝ) :=
    Nat.cast_nonneg _
  nlinarith

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` is `t`-tough for every real `t`, because
deleting any vertex subset leaves at most one connected component. -/
private lemma isTough_top (n : ℕ) (t : ℝ) :
    OMA.S_wp_chvatal_s_toughness_conjecture.IsTough (⊤ : SimpleGraph (Fin n)) t := by
  intro s _ hc
  let H := (⊤ : SimpleGraph (Fin n)).induce {v : Fin n | v ∉ s}
  have hpre : H.Preconnected := by
    intro u w
    rcases eq_or_ne u w with rfl | hne
    · exact SimpleGraph.Reachable.refl u
    · have hadj : H.Adj u w := by
        change (⊤ : SimpleGraph (Fin n)).Adj u.1 w.1
        simp [Subtype.coe_ne_coe.mpr hne]
      exact hadj.reachable
  have hsub : Subsingleton H.ConnectedComponent := hpre.subsingleton_connectedComponent
  have : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hle : Nat.card H.ConnectedComponent ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  change 1 < Nat.card H.ConnectedComponent at hc
  omega

/-- Any `t`-tough graph on `Fin n` with `t > 0` and `n ≥ 1` is connected. -/
private lemma connected_of_pos_tough {n : ℕ} {G : SimpleGraph (Fin n)} {t : ℝ}
    (ht : 0 < t) (hn : 1 ≤ n)
    (hG : OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t) :
    G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_⟩
  intro u w
  by_contra hnr
  let s : Finset (Fin n) := ∅
  let U : Set (Fin n) := {v : Fin n | v ∉ s}
  let u' : U := ⟨u, by simp [U, s]⟩
  let w' : U := ⟨w, by simp [U, s]⟩
  have hne_comp : (G.induce U).connectedComponentMk u' ≠ (G.induce U).connectedComponentMk w' := by
    intro heq
    have hr : (G.induce U).Reachable u' w' := SimpleGraph.ConnectedComponent.eq.mp heq
    obtain ⟨p⟩ := hr
    exact hnr (p.map (SimpleGraph.Embedding.induce U).toHom).reachable
  have : Nontrivial (G.induce U).ConnectedComponent :=
    ⟨(G.induce U).connectedComponentMk u', (G.induce U).connectedComponentMk w', hne_comp⟩
  have : Fintype (G.induce U).ConnectedComponent :=
    Fintype.ofFinite (G.induce U).ConnectedComponent
  have hgt1 : 1 < Nat.card (G.induce U).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hge2 : 2 ≤ Nat.card (G.induce U).ConnectedComponent := by omega
  have htough : t * (Nat.card (G.induce U).ConnectedComponent : ℝ) ≤ (s.card : ℝ) :=
    hG s hgt1
  have hcard0 : (s.card : ℝ) = 0 := by simp [s]
  have hc2 : (2 : ℝ) ≤ (Nat.card (G.induce U).ConnectedComponent : ℝ) := by exact_mod_cast hge2
  nlinarith

/-- Minimum-degree bound from `1`-toughness: if `1 ≤ t` and `3 ≤ n`, every vertex of a
`t`-tough graph on `Fin n` has degree at least `2`. -/
private lemma two_le_deg_of_one_le_tough {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {t : ℝ} (ht : 1 ≤ t) (hn : 3 ≤ n)
    (hG : OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t) (v : Fin n) :
    2 ≤ (G.neighborFinset v).card := by
  by_contra hlt
  have hle1 : (G.neighborFinset v).card ≤ 1 := by omega
  let s : Finset (Fin n) := G.neighborFinset v
  have hv_not : v ∉ s := G.notMem_neighborFinset_self v
  have hins_card : (insert v s).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem hv_not]
    exact Nat.add_le_add_right hle1 1
  have hne_univ : insert v s ≠ Finset.univ := by
    intro heq
    have hcard_univ : (insert v s).card = n := by
      rw [heq, Finset.card_univ, Fintype.card_fin]
    omega
  have hex_w : ∃ w : Fin n, w ∉ insert v s := by
    by_contra! hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w, hw_not_ins⟩ := hex_w
  have hw_ne_v : w ≠ v := fun h => hw_not_ins (by simp [h])
  have hw_not : w ∉ s := fun h => hw_not_ins (Finset.mem_insert_of_mem h)
  let U : Set (Fin n) := {u : Fin n | u ∉ s}
  let v' : U := ⟨v, hv_not⟩
  let w' : U := ⟨w, hw_not⟩
  have hvw' : v' ≠ w' := fun h => hw_ne_v (congrArg Subtype.val h).symm
  have hne_comp : (G.induce U).connectedComponentMk v' ≠ (G.induce U).connectedComponentMk w' := by
    intro heq
    have hr : (G.induce U).Reachable v' w' := SimpleGraph.ConnectedComponent.eq.mp heq
    obtain ⟨p⟩ := hr
    have hadj : (G.induce U).Adj v' p.snd := p.adj_snd (p.not_nil_of_ne hvw')
    have hadjG : G.Adj v p.snd.1 := hadj
    have hu_mem : p.snd.1 ∈ s := (G.mem_neighborFinset v p.snd.1).mpr hadjG
    exact p.snd.2 hu_mem
  have : Nontrivial (G.induce U).ConnectedComponent :=
    ⟨(G.induce U).connectedComponentMk v', (G.induce U).connectedComponentMk w', hne_comp⟩
  have : Fintype (G.induce U).ConnectedComponent :=
    Fintype.ofFinite (G.induce U).ConnectedComponent
  have hgt1 : 1 < Nat.card (G.induce U).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hge2 : 2 ≤ Nat.card (G.induce U).ConnectedComponent := by omega
  have htough : t * (Nat.card (G.induce U).ConnectedComponent : ℝ) ≤ (s.card : ℝ) :=
    hG s hgt1
  have hc2 : (2 : ℝ) ≤ (Nat.card (G.induce U).ConnectedComponent : ℝ) := by exact_mod_cast hge2
  have hs1 : (s.card : ℝ) ≤ 1 := by exact_mod_cast hle1
  nlinarith

/-- Any simple graph on `Fin 3` containing the triangle `0 - 1 - 2 - 0` is Hamiltonian. -/
private lemma isHamiltonian_fin_three_of_cycle {G : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) (h20 : G.Adj 2 0) :
    G.IsHamiltonian := by
  intro _
  let p : G.Walk 1 0 := SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil)
  let c : G.Walk 0 0 := SimpleGraph.Walk.cons h01 p
  refine ⟨0, c, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [c, p]⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    change ([1, 2, 0] : List (Fin 3)).Nodup
    decide
  · change s((0 : Fin 3), 1) ∉ ([s(1, 2), s(2, 0)] : List (Sym2 (Fin 3)))
    decide

/-- Every `t`-tough graph on `Fin 3` with `1 ≤ t` is Hamiltonian. -/
private lemma hamiltonian_fin_three_of_tough {G : SimpleGraph (Fin 3)} {t : ℝ}
    (ht : 1 ≤ t) (hG : OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t) :
    G.IsHamiltonian := by
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  have hadj_all : ∀ v w : Fin 3, w ≠ v → G.Adj v w := by
    intro v w hwv
    by_contra hna
    have hdeg : 2 ≤ (G.neighborFinset v).card :=
      two_le_deg_of_one_le_tough ht (by omega) hG v
    have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hw_not : w ∉ insert v (G.neighborFinset v) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hwv rfl
      · exact hna ((G.mem_neighborFinset v w).mp hmem')
    have hcard_le : (insert w (insert v (G.neighborFinset v))).card ≤ 3 := by
      simpa using Finset.card_le_univ (insert w (insert v (G.neighborFinset v)))
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hv_not] at hcard_le
    omega
  exact isHamiltonian_fin_three_of_cycle
    (hadj_all 0 1 (by decide)) (hadj_all 1 2 (by decide)) (hadj_all 2 0 (by decide))

/-- Four-cycle `0 - 1 - 2 - 3 - 0` gives Hamiltonicity on `Fin 4`. -/
private lemma isHamiltonian_fin_four_c1 {G : SimpleGraph (Fin 4)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) (h23 : G.Adj 2 3) (h30 : G.Adj 3 0) :
    G.IsHamiltonian := by
  intro _
  let p : G.Walk 1 0 :=
    SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h30 SimpleGraph.Walk.nil))
  let c : G.Walk 0 0 := SimpleGraph.Walk.cons h01 p
  refine ⟨0, c, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [c, p]⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    change ([1, 2, 3, 0] : List (Fin 4)).Nodup
    decide
  · change s((0 : Fin 4), 1) ∉ ([s(1, 2), s(2, 3), s(3, 0)] : List (Sym2 (Fin 4)))
    decide

/-- Four-cycle `0 - 1 - 3 - 2 - 0` gives Hamiltonicity on `Fin 4`. -/
private lemma isHamiltonian_fin_four_c2 {G : SimpleGraph (Fin 4)}
    (h01 : G.Adj 0 1) (h13 : G.Adj 1 3) (h32 : G.Adj 3 2) (h20 : G.Adj 2 0) :
    G.IsHamiltonian := by
  intro _
  let p : G.Walk 1 0 :=
    SimpleGraph.Walk.cons h13
      (SimpleGraph.Walk.cons h32 (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))
  let c : G.Walk 0 0 := SimpleGraph.Walk.cons h01 p
  refine ⟨0, c, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [c, p]⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    change ([1, 3, 2, 0] : List (Fin 4)).Nodup
    decide
  · change s((0 : Fin 4), 1) ∉ ([s(1, 3), s(3, 2), s(2, 0)] : List (Sym2 (Fin 4)))
    decide

/-- Four-cycle `0 - 2 - 1 - 3 - 0` gives Hamiltonicity on `Fin 4`. -/
private lemma isHamiltonian_fin_four_c3 {G : SimpleGraph (Fin 4)}
    (h02 : G.Adj 0 2) (h21 : G.Adj 2 1) (h13 : G.Adj 1 3) (h30 : G.Adj 3 0) :
    G.IsHamiltonian := by
  intro _
  let p : G.Walk 2 0 :=
    SimpleGraph.Walk.cons h21
      (SimpleGraph.Walk.cons h13 (SimpleGraph.Walk.cons h30 SimpleGraph.Walk.nil))
  let c : G.Walk 0 0 := SimpleGraph.Walk.cons h02 p
  refine ⟨0, c, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [c, p]⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    change ([2, 1, 3, 0] : List (Fin 4)).Nodup
    decide
  · change s((0 : Fin 4), 2) ∉ ([s(2, 1), s(1, 3), s(3, 0)] : List (Sym2 (Fin 4)))
    decide

/-- On `Fin 4`, if among any two distinct vertices in `Fin 4 \ {v}` at least one is adjacent
to `v`, then `G` contains one of the three Hamiltonian `4`-cycles. -/
private lemma hamiltonian_fin_four_of_adj_or_adj {G : SimpleGraph (Fin 4)}
    (hor : ∀ v x y : Fin 4, x ≠ v → y ≠ v → x ≠ y → G.Adj v x ∨ G.Adj v y) :
    G.IsHamiltonian := by
  by_cases h01 : G.Adj 0 1
  · by_cases h02 : G.Adj 0 2
    · by_cases h03 : G.Adj 0 3
      · rcases hor 1 2 3 (by decide) (by decide) (by decide) with h12 | h13
        · rcases hor 3 1 2 (by decide) (by decide) (by decide) with h31 | h32
          · exact isHamiltonian_fin_four_c3 h02 h12.symm h31.symm h03.symm
          · exact isHamiltonian_fin_four_c1 h01 h12 h32.symm h03.symm
        · rcases hor 2 1 3 (by decide) (by decide) (by decide) with h21 | h23
          · exact isHamiltonian_fin_four_c3 h02 h21 h13 h03.symm
          · exact isHamiltonian_fin_four_c2 h01 h13 h23.symm h02.symm
      · have h30 : ¬ G.Adj 3 0 := fun h => h03 h.symm
        have h31 : G.Adj 3 1 := (hor 3 1 0 (by decide) (by decide) (by decide)).resolve_right h30
        have h32 : G.Adj 3 2 := (hor 3 2 0 (by decide) (by decide) (by decide)).resolve_right h30
        exact isHamiltonian_fin_four_c2 h01 h31.symm h32 h02.symm
    · have h03 : G.Adj 0 3 := (hor 0 2 3 (by decide) (by decide) (by decide)).resolve_left h02
      have h20 : ¬ G.Adj 2 0 := fun h => h02 h.symm
      have h21 : G.Adj 2 1 := (hor 2 1 0 (by decide) (by decide) (by decide)).resolve_right h20
      have h23 : G.Adj 2 3 := (hor 2 3 0 (by decide) (by decide) (by decide)).resolve_right h20
      exact isHamiltonian_fin_four_c1 h01 h21.symm h23 h03.symm
  · have h02 : G.Adj 0 2 := (hor 0 1 2 (by decide) (by decide) (by decide)).resolve_left h01
    have h03 : G.Adj 0 3 := (hor 0 1 3 (by decide) (by decide) (by decide)).resolve_left h01
    have h10 : ¬ G.Adj 1 0 := fun h => h01 h.symm
    have h12 : G.Adj 1 2 := (hor 1 2 0 (by decide) (by decide) (by decide)).resolve_right h10
    have h13 : G.Adj 1 3 := (hor 1 3 0 (by decide) (by decide) (by decide)).resolve_right h10
    exact isHamiltonian_fin_four_c3 h02 h12.symm h13 h03.symm

/-- Every `t`-tough graph on `Fin 4` with `1 ≤ t` is Hamiltonian. -/
private lemma hamiltonian_fin_four_of_tough {G : SimpleGraph (Fin 4)} {t : ℝ}
    (ht : 1 ≤ t) (hG : OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t) :
    G.IsHamiltonian := by
  refine hamiltonian_fin_four_of_adj_or_adj ?_
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  intro v x y hxv hyv hxy
  by_contra hnor
  have hnx : ¬ G.Adj v x := fun h => hnor (Or.inl h)
  have hny : ¬ G.Adj v y := fun h => hnor (Or.inr h)
  have hdeg : 2 ≤ (G.neighborFinset v).card :=
    two_le_deg_of_one_le_tough ht (by omega) hG v
  have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hx_not : x ∉ insert v (G.neighborFinset v) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hxv rfl
    · exact hnx ((G.mem_neighborFinset v x).mp hmem')
  have hy_not : y ∉ insert x (insert v (G.neighborFinset v)) := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact hxy rfl
    · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
      · exact hyv rfl
      · exact hny ((G.mem_neighborFinset v y).mp hmem'')
  have hcard_le : (insert y (insert x (insert v (G.neighborFinset v)))).card ≤ 4 := by
    simpa using Finset.card_le_univ (insert y (insert x (insert v (G.neighborFinset v))))
  rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hx_not,
    Finset.card_insert_of_notMem hv_not] at hcard_le
  omega

/-- Subgoal 1: existence of a toughness threshold `t₁ ≥ 1` forcing Hamiltonicity for all graphs on
an even number `n ≥ 6` of vertices. -/
def H1 : Prop :=
  ∃ t₁ : ℝ, 1 ≤ t₁ ∧
    ∀ n : ℕ, 6 ≤ n → Even n →
      ∀ G : SimpleGraph (Fin n),
        OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t₁ → G.IsHamiltonian

/-- Subgoal 2: existence of a toughness threshold `t₂ ≥ 1` forcing Hamiltonicity for all graphs on
an odd number `n ≥ 5` of vertices. -/
def H2 : Prop :=
  ∃ t₂ : ℝ, 1 ≤ t₂ ∧
    ∀ n : ℕ, 5 ≤ n → Odd n →
      ∀ G : SimpleGraph (Fin n),
        OMA.S_wp_chvatal_s_toughness_conjecture.IsTough G t₂ → G.IsHamiltonian

theorem main : H1 → H2 → type_of% @OMA.S_wp_chvatal_s_toughness_conjecture.main := by
  rintro ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
  refine ⟨max t₁ t₂, by linarith [le_max_left t₁ t₂], ?_⟩
  intro n hn
  have hn_cases : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  rcases hn_cases with rfl | rfl | hn5
  · intro G hGt
    exact hamiltonian_fin_three_of_tough (le_trans ht₁ (le_max_left t₁ t₂)) hGt
  · intro G hGt
    exact hamiltonian_fin_four_of_tough (le_trans ht₁ (le_max_left t₁ t₂)) hGt
  · intro G hGt
    rcases Nat.even_or_odd n with heven | hodd
    · have hn6 : 6 ≤ n := by
        obtain ⟨k, hk⟩ := heven
        omega
      exact h1 n hn6 heven G (isTough_anti (le_max_left t₁ t₂) hGt)
    · exact h2 n hn5 hodd G (isTough_anti (le_max_right t₁ t₂) hGt)

end OMA.R_wp_chvatal_s_toughness_conjecture_R1
