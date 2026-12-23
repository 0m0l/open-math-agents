import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1

/-
An induced even cycle of degree-five vertices can be left uncolored at first.
Each of its vertices then has at least two available colors. The usual
two-list argument colors the cycle: alternate if all the two-element lists
agree, and otherwise start with a color missing from the preceding vertex's
list and proceed greedily. Even-cycle 2-choosability is a special case of the
characterization of Erdős, Rubin and Taylor, Choosability in graphs (1979),
https://www.renyi.hu/~p_erdos/1980-07.pdf.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2

open OMA.S_opg_coloring_the_union_of_degenerate_graphs

private noncomputable def consecutiveColors (L : ℕ → Finset (Fin 5))
    (available : ∀ n z, ∃ c ∈ L n, c ≠ z) (first : Fin 5) : ℕ → Fin 5
  | 0 => first
  | n + 1 => Classical.choose (available (n + 1) (consecutiveColors L available first n))

private theorem lists_on_even_cycle {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    (L : ZMod m → Finset (Fin 5)) (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ c : ZMod m → Fin 5, (∀ i, c i ∈ L i) ∧ (∀ i, c i ≠ c (i + 1)) := by
  classical
  choose P hPL hP using fun i => Finset.exists_subset_card_eq (hL i)
  have different (i : ZMod m) (z : Fin 5) : ∃ c ∈ P i, c ≠ z := by
    by_contra! h
    have hs : P i ⊆ {z} := fun a ha => Finset.mem_singleton.mpr (h a ha)
    have hn := Finset.card_le_card hs
    rw [hP i, Finset.card_singleton] at hn
    omega
  have next_val (i : ZMod m) : (i + 1).val = (i.val + 1) % m := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega : m ≠ 1)]
  by_cases h : ∀ i : ZMod m, P i = P (i + 1)
  · have eq_zero (i : ZMod m) : P i = P 0 := by
      have aux (n : ℕ) : P (n : ZMod m) = P 0 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, ← h (n : ZMod m), ih]
      simpa only [ZMod.natCast_zmod_val] using aux i.val
    have positive : 0 < (P 0).card := by simp [hP 0]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp positive
    obtain ⟨y, hy, hyx⟩ := different 0 x
    let c (i : ZMod m) := if i.val % 2 = 0 then x else y
    refine ⟨c, ?_, ?_⟩
    · intro i
      apply hPL i
      rw [eq_zero i]
      by_cases hi : i.val % 2 = 0
      · simpa only [c, if_pos hi] using hx
      · simpa only [c, if_neg hi] using hy
    · intro i
      have hd : (i + 1).val % 2 ≠ i.val % 2 := by
        have hi := ZMod.val_lt i
        have hs := next_val i
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hs
          omega
        · have hw : i.val + 1 = m := by omega
          rw [hw, Nat.mod_self] at hs
          obtain ⟨a, ha⟩ := heven
          omega
      by_cases he : i.val % 2 = 0
      · have ho : (i + 1).val % 2 ≠ 0 := by omega
        simpa only [c, if_pos he, if_neg ho] using hyx.symm
      · have ho : (i + 1).val % 2 = 0 := by omega
        simpa only [c, if_neg he, if_pos ho] using hyx
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨x, hx, hmiss⟩ : ∃ x ∈ P (i + 1), x ∉ P i := by
      by_contra! hs
      have he : P (i + 1) = P i := Finset.eq_of_subset_of_card_le hs
        (by rw [hP i, hP (i + 1)])
      exact hi he.symm
    let a := i + 1
    let L' (n : ℕ) := P (a + (n : ZMod m))
    let avail (n : ℕ) (z : Fin 5) := different (a + (n : ZMod m)) z
    let u := consecutiveColors L' avail x
    have hu (n : ℕ) : u n ∈ P (a + (n : ZMod m)) := by
      cases n with
      | zero => simpa [u, consecutiveColors, a] using hx
      | succ n => exact (Classical.choose_spec (avail (n + 1) (u n))).1
    have hdiff (n : ℕ) : u (n + 1) ≠ u n :=
      (Classical.choose_spec (avail (n + 1) (u n))).2
    let c (j : ZMod m) := u (j - a).val
    have color_mem (j : ZMod m) : c j ∈ P j := by
      have he : a + ((j - a).val : ZMod m) = j := by
        rw [ZMod.natCast_zmod_val]
        abel
      simpa only [c, he] using hu (j - a).val
    refine ⟨c, fun j => hPL j (color_mem j), ?_⟩
    intro j
    have shift : j + 1 - a = (j - a) + 1 := by abel
    have step : (j + 1 - a).val = ((j - a).val + 1) % m := by rw [shift, next_val]
    by_cases hlt : (j - a).val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at step
      simpa only [c, step] using (hdiff (j - a).val).symm
    · have hval := ZMod.val_lt (j - a)
      have hwrap : (j - a).val + 1 = m := by omega
      rw [hwrap, Nat.mod_self] at step
      have hzero := (ZMod.val_eq_zero (j + 1 - a)).mp step
      have same : j + 1 = i + 1 := sub_eq_zero.mp hzero
      have hj : j = i := add_right_cancel same
      have hnext : c (j + 1) = x := by
        change u (j + 1 - a).val = x
        simp only [step, u, consecutiveColors]
      intro he
      have hmem := color_mem j
      rw [congrArg P hj] at hmem
      exact hmiss ((he.trans hnext) ▸ hmem)

private theorem color_of_even_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdel : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5)
    (m : ℕ) (hm : 4 ≤ m) (heven : Even m) (e : ZMod m ↪ V)
    (hEdges : ∀ i j, G.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1)
    (hDegree : ∀ i, G.degree (e i) ≤ 5) : G.Colorable 5 := by
  classical
  letI : NeZero m := ⟨by omega⟩
  obtain ⟨original⟩ := hdel (e 0)
  let old (v : V) : Fin 5 := if hv : v ≠ e 0 then original ⟨v, hv⟩ else 0
  have old_valid {v w : V} (hv : v ∉ Set.range e) (hw : w ∉ Set.range e)
      (hvw : G.Adj v w) : old v ≠ old w := by
    have hv0 : v ≠ e 0 := fun h => hv ⟨0, h.symm⟩
    have hw0 : w ≠ e 0 := fun h => hw ⟨0, h.symm⟩
    have hh : (G.induce {u : V | u ≠ e 0}).Adj ⟨v, hv0⟩ ⟨w, hw0⟩ := hvw
    simpa only [old, dif_pos hv0, dif_pos hw0] using original.valid hh
  let outside (i : ZMod m) := (G.neighborFinset (e i)).filter fun v => v ∉ Set.range e
  have htwo : (2 : ZMod m) ≠ 0 := by
    intro he
    have hh := congrArg (fun z : ZMod m => z.val) he
    have hv : (2 : ZMod m).val = 2 := ZMod.val_natCast_of_lt (by omega : 2 < m)
    change (2 : ZMod m).val = (0 : ZMod m).val at hh
    rw [hv, ZMod.val_zero] at hh
    omega
  have outside_small (i : ZMod m) : (outside i).card ≤ 3 := by
    have hne : e (i + 1) ≠ e (i - 1) := by
      intro h
      apply htwo
      have hi := e.injective h
      linear_combination hi
    have hOut (j : ZMod m) : e j ∉ outside i := by
      intro h
      exact (Finset.mem_filter.mp h).2 ⟨j, rfl⟩
    have hL : G.Adj (e i) (e (i - 1)) :=
      (hEdges i (i - 1)).mpr (Or.inr (by abel))
    have hR : G.Adj (e i) (e (i + 1)) := (hEdges i (i + 1)).mpr (Or.inl rfl)
    have hsub : insert (e (i + 1)) (insert (e (i - 1)) (outside i)) ⊆
        G.neighborFinset (e i) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (G.mem_neighborFinset _ _).mpr hR
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (G.mem_neighborFinset _ _).mpr hL
      · exact (Finset.mem_filter.mp hv).1
    have hIns : e (i + 1) ∉ insert (e (i - 1)) (outside i) :=
      fun h => (Finset.mem_insert.mp h).elim hne (hOut (i + 1))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hIns, Finset.card_insert_of_notMem (hOut (i - 1)),
      G.card_neighborFinset_eq_degree] at hc
    have hd := hDegree i
    omega
  let forbidden (i : ZMod m) := (outside i).image old
  let L (i : ZMod m) := (Finset.univ : Finset (Fin 5)) \ forbidden i
  have hL (i : ZMod m) : 2 ≤ (L i).card := by
    have hf : (forbidden i).card ≤ 3 := Finset.card_image_le.trans (outside_small i)
    change 2 ≤ ((Finset.univ : Finset (Fin 5)) \ forbidden i).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc, hValid⟩ := lists_on_even_cycle hm heven L hL
  let color (v : V) := if hv : v ∈ Set.range e then c (Classical.choose hv) else old v
  have cycle_color (i : ZMod m) : color (e i) = c i := by
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    simp only [color, dif_pos hi]
    exact congrArg c (e.injective (Classical.choose_spec hi))
  have outside_color (v : V) (hv : v ∉ Set.range e) : color v = old v := by
    simp only [color, dif_neg hv]
  have mixed (i : ZMod m) (v : V) (hv : v ∉ Set.range e) (ha : G.Adj (e i) v) :
      c i ≠ old v := by
    have ho : v ∈ outside i := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha, hv⟩
    have hf : old v ∈ forbidden i := Finset.mem_image_of_mem old ho
    intro he
    exact (Finset.mem_sdiff.mp (hc i)).2 (he.symm ▸ hf)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw
  by_cases hv : v ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hv
    by_cases hw : w ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hw
      rw [cycle_color i, cycle_color j]
      rcases (hEdges i j).mp hvw with rfl | hij
      · exact hValid i
      · rw [hij]
        exact (hValid j).symm
    · rw [cycle_color i, outside_color w hw]
      exact mixed i w hw hvw
  · by_cases hw : w ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hw
      rw [outside_color v hv, cycle_color j]
      exact (mixed j v hv hvw.symm).symm
    · rw [outside_color v hv, outside_color w hw]
      exact old_valid hv hw hvw

/-- Maximum degree four in the 2-degenerate part, with no low-degree induced even cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (¬ ∃ (m : ℕ) (e : ZMod m ↪ V), 4 ≤ m ∧ Even m ∧
      (∀ i j, (F ⊔ D).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, (F ⊔ D).degree (e i) ≤ 5)) →
    D.maxDegree = 4 → (F ⊔ D).Colorable 5

/-- Higher maximum degree in the 2-degenerate part, with no low-degree induced even cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (¬ ∃ (m : ℕ) (e : ZMod m ↪ V), 4 ≤ m ∧ Even m ∧
      (∀ i j, (F ⊔ D).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, (F ⊔ D).degree (e i) ≤ 5)) →
    5 ≤ D.maxDegree → (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1.H1 := by
  classical
  intro h4 h5 V _ _ F D _ _ hn hF hD hDis hConn hOne hTwo hMin hFMax hDMax hDense hDel
  by_cases hCycle : ∃ (m : ℕ) (e : ZMod m ↪ V), 4 ≤ m ∧ Even m ∧
      (∀ i j, (F ⊔ D).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, (F ⊔ D).degree (e i) ≤ 5)
  · obtain ⟨m, e, hm, heven, hEdges, hDegree⟩ := hCycle
    exact color_of_even_cycle (F ⊔ D) hDel m hm heven e hEdges hDegree
  · by_cases hd : D.maxDegree = 4
    · exact h4 V F D hn hF hD hDis hConn hOne hTwo hMin hFMax hDMax hDense hDel hCycle hd
    · exact h5 V F D hn hF hD hDis hConn hOne hTwo hMin hFMax hDMax hDense hDel hCycle (by omega)

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2
