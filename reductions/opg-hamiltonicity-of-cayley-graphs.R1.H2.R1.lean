import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

-- Reduction opg-hamiltonicity-of-cayley-graphs.R1.H2.R1
-- of step opg-hamiltonicity-of-cayley-graphs.R1.H2
-- Credit: @galkatz373

/-!
# Order bound, cyclic-generator Hamiltonicity, and abelian/non-abelian split for Cayley graphs

We unconditionally reduce `opg-hamiltonicity-of-cayley-graphs.R1.H2` (Lovász–Cayley Hamiltonicity
conjecture for composite-order finite groups `|G| ≥ 3`):
1. **Composite order bound (`four_le_card`):** `3 ≤ Fintype.card G` and `¬ (Fintype.card G).Prime`
   force `4 ≤ Fintype.card G`.
2. **Unconditional resolution when `S` contains a cyclic generator (`hamiltonian_of_orderOf_eq_card`):**
   whenever `∃ s ∈ S, orderOf s = Fintype.card G`, the orbit walk `1 → s → s² → ⋯ → s^(|G|-1) → 1`
   is an explicit Hamiltonian cycle in `cayley S`.
3. **Two-way structural split of the remaining composite-order core (`4 ≤ |G|`, `¬ |G|.Prime`,
   `∀ s ∈ S, orderOf s < |G|`):**
   - `H1`: **Abelian groups** (`∀ a b : G, a * b = b * a`, the known Marušič 1983 / Chen–Quimpo theorem);
   - `H2`: **Non-abelian groups** (`∃ a b : G, a * b ≠ b * a`, the open core of the conjecture).
-/

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1

open OMA.S_opg_hamiltonicity_of_cayley_graphs

private theorem walk_pow_orbit {G : Type} [Group G] (S : Set G) {s : G} (hs : s ∈ S) (hs1 : s ≠ 1) :
    ∀ (t k : ℕ), ∃ p : (cayley S).Walk (s ^ k) (s ^ (k + t)),
      p.support = (List.range (t + 1)).map (fun j => s ^ (k + j)) ∧
      ∀ e ∈ p.edges, ∃ j < t, e = s(s ^ (k + j), s ^ (k + j + 1)) := by
  intro t
  induction t with
  | zero =>
    intro k
    refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
    · simp
    · intro e he; simp at he
  | succ t ih =>
    intro k
    have hadj : (cayley S).Adj (s ^ k) (s ^ (k + 1)) := by
      rw [cayley, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        have h1 : s ^ k * 1 = s ^ k * s := by simpa [pow_succ] using h
        exact hs1 (mul_left_cancel h1).symm
      · rw [pow_succ, ← mul_assoc, inv_mul_cancel, one_mul]
        exact hs
    obtain ⟨q, hq_sup, hq_edges⟩ := ih (k + 1)
    have htarget : s ^ (k + 1 + t) = s ^ (k + (t + 1)) := by ring_nf
    let p : (cayley S).Walk (s ^ k) (s ^ (k + (t + 1))) :=
      (SimpleGraph.Walk.cons hadj q).copy rfl htarget
    refine ⟨p, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, hq_sup]
      conv_rhs => rw [List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      refine congrArg₂ List.cons (by simp) (List.map_congr_left fun j _ => ?_)
      dsimp only [Function.comp_def]
      congr 1; omega
    · intro e he
      rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := hq_edges e heq
        refine ⟨j + 1, by omega, ?_⟩
        congr 1 <;> congr 1 <;> omega

private theorem pow_inj_lt_orderOf {G : Type} [Group G] {s : G} {a b : ℕ}
    (ha : a < orderOf s) (hb : b < orderOf s) (heq : s ^ a = s ^ b) : a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (by omega)).symm
  have hpow : s ^ (b - a) = 1 := by
    have hmul : s ^ a * s ^ (b - a) = s ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, heq]
    exact mul_left_cancel hmul
  have hdvd : orderOf s ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

private theorem hamiltonian_of_orderOf_eq_card {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (h3 : 3 ≤ Fintype.card G) {S : Set G} {s : G} (hs : s ∈ S) (hord : orderOf s = Fintype.card G) :
    (cayley S).IsHamiltonian := by
  intro _
  let n := Fintype.card G
  have hn3 : 3 ≤ n := h3
  have hord_n : orderOf s = n := hord
  have hs1 : s ≠ 1 := by
    intro h; subst h; rw [orderOf_one] at hord_n; omega
  have hadj0 : (cayley S).Adj 1 (s ^ 1) := by
    rw [cayley, SimpleGraph.fromRel_adj]
    refine ⟨by simpa using hs1.symm, Or.inl (by simpa using hs)⟩
  obtain ⟨q0, hq0_sup, hq0_edges⟩ := walk_pow_orbit S hs hs1 (n - 1) 1
  have hsn : s ^ (1 + (n - 1)) = 1 := by
    have h1 : 1 + (n - 1) = orderOf s := by omega
    rw [h1]
    exact pow_orderOf_eq_one s
  let q : (cayley S).Walk (s ^ 1) 1 := q0.copy rfl hsn
  have hq_sup : q.support = (List.range n).map (fun j => s ^ (1 + j)) := by
    rw [SimpleGraph.Walk.support_copy, hq0_sup]
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hq_nodup : q.support.Nodup := by
    rw [hq_sup, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hmul : s ^ 1 * s ^ i = s ^ 1 * s ^ j := by
      simpa only [← pow_add] using heq
    exact pow_inj_lt_orderOf (by omega) (by omega) (mul_left_cancel hmul)
  have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hq_nodup
  have hnot_e : s(1, s ^ 1) ∉ q.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_copy] at hmem
    obtain ⟨j, hj, heq⟩ := hq0_edges _ hmem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have h0 : (0 : ℕ) = 1 + j :=
        pow_inj_lt_orderOf (by rw [hord_n]; omega) (by rw [hord_n]; omega) (by simpa using h1)
      omega
    · have hj1 : 1 = 1 + j :=
        pow_inj_lt_orderOf (by rw [hord_n]; omega) (by rw [hord_n]; omega) h2
      have h0 : (0 : ℕ) = 1 + j + 1 :=
        pow_inj_lt_orderOf (by rw [hord_n]; omega) (by rw [hord_n]; omega) (by simpa using h1)
      omega
  let c : (cayley S).Walk 1 1 := SimpleGraph.Walk.cons hadj0 q
  have hc_cyc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnot_e, hq_path.edges_nodup⟩
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hq_nodup
  have hbij : Function.Surjective (fun i : Fin n => s ^ (1 + i.val)) := by
    refine ((Fintype.bijective_iff_injective_and_card (fun i : Fin n => s ^ (1 + i.val))).mpr ⟨?_, by simp [n]⟩).2
    intro i j heq
    have hmul : s ^ 1 * s ^ i.val = s ^ 1 * s ^ j.val := by
      simpa only [← pow_add] using heq
    exact Fin.ext (pow_inj_lt_orderOf (by omega) (by omega) (mul_left_cancel hmul))
  have hall_q : ∀ g : G, g ∈ q.support := by
    intro g
    obtain ⟨i, rfl⟩ := hbij g
    rw [hq_sup, List.mem_map]
    exact ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  refine ⟨1, c, hc_cyc, ?_⟩
  intro g
  have hctail : c.tail.support = q.support := by
    simp [c, SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
  change c.tail.support.count g = 1
  rw [hctail]
  exact List.count_eq_one_of_mem hq_nodup (hall_q g)

/-- Composite-order abelian groups without a single generator in `S` (Marušič 1983 / Chen–Quimpo). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 4 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∀ a b : G, a * b = b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, orderOf s < Fintype.card G) →
    (cayley S).IsHamiltonian

/-- Composite-order non-abelian groups without a single generator in `S` (open core). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 4 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, orderOf s < Fintype.card G) →
    (cayley S).IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H2 := by
  intro hab hnonab G _ _ _ h3 hnp S hgen
  have h4 : 4 ≤ Fintype.card G := by
    by_contra hlt
    have hcard3 : Fintype.card G = 3 := by omega
    rw [hcard3] at hnp
    exact hnp (by decide)
  by_cases hex : ∃ s ∈ S, orderOf s = Fintype.card G
  · obtain ⟨s, hs, hord⟩ := hex
    exact hamiltonian_of_orderOf_eq_card h3 hs hord
  · push Not at hex
    have hlt_ord : ∀ s ∈ S, orderOf s < Fintype.card G := by
      intro s hs
      have hle : orderOf s ≤ Fintype.card G := orderOf_le_card_univ
      have hne := hex s hs
      omega
    by_cases hcomm : ∀ a b : G, a * b = b * a
    · exact hab G h4 hnp hcomm S hgen hlt_ord
    · push Not at hcomm
      exact hnonab G h4 hnp hcomm S hgen hlt_ord

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1
