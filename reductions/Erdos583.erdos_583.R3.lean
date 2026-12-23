import FormalConjectures.ErdosProblems.«583»

/-!
# Gallai decompositions after deleting edges of an even Hamilton cycle

Reduction Erdos583.erdos_583.R3. Credit: @aptimass.

Label the vertices of the complete graph cyclically. For each center i in the first
half of the circle, visit i, i-1, i+1, i-2, i+2, and so on, with labels read modulo
the order. The sums of consecutive labels determine the unique path containing each
edge. Edges of cyclic distance one occur only at the two ends. Deleting any subset
of those edges leaves at most one segment in each path.
-/

namespace OMA.R_Erdos583_erdos_583_R3
open SimpleGraph Erdos583

/-- An injectively labeled interval traces a path with exactly its consecutive edges. -/
private theorem segment {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (a k : ℕ)
    (hinj : ∀ i j, a ≤ i → i ≤ a + k → a ≤ j → j ≤ a + k → f i = f j → i = j)
    (hadj : ∀ j, a ≤ j → j < a + k → G.Adj (f j) (f (j + 1))) :
    ∃ p : G.Walk (f a) (f (a + k)), p.IsPath ∧
      (∀ v ∈ p.support, ∃ j, a ≤ j ∧ j ≤ a + k ∧ v = f j) ∧
      ∀ e, e ∈ p.edgeSet ↔ ∃ j, a ≤ j ∧ j < a + k ∧ e = s(f j, f (j + 1)) := by
  induction k with
  | zero =>
    refine ⟨.nil, by simp, ?_, ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton, forall_eq, Nat.add_zero]
      exact ⟨a, le_rfl, le_rfl, rfl⟩
    · simp; omega
  | succ k ih =>
    obtain ⟨p, hp, hs, he⟩ := ih
      (fun i j hi hi' hj hj' h ↦ hinj i j hi (by omega) hj (by omega) h)
      (fun j hj hj' ↦ hadj j hj (by omega))
    let h := hadj (a + k) (by omega) (by omega)
    refine ⟨p.concat h, (Walk.concat_isPath_iff h).2 ⟨hp, ?_⟩, ?_, ?_⟩
    · intro hv
      obtain ⟨j, hj, hj', hh⟩ := hs _ hv
      have := hinj (a + k + 1) j (by omega) (by omega) hj (by omega) hh
      omega
    · intro v hv
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · obtain ⟨j, hj, hj', hjv⟩ := hs _ hv
        exact ⟨j, hj, by omega, hjv⟩
      · exact ⟨a + k + 1, by omega, by omega, hv⟩
    · intro e
      simp only [Walk.mem_edgeSet, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      change (_ ∈ p.edgeSet ∨ _) ↔ _
      rw [he]
      constructor
      · rintro (⟨j, hj, hj', rfl⟩ | hh)
        · exact ⟨j, hj, by omega, rfl⟩
        · exact ⟨a + k, by omega, by omega, hh⟩
      · rintro ⟨j, hj, hj', rfl⟩
        by_cases hjk : j = a + k
        · right; subst j; rfl
        · exact Or.inl ⟨j, hj, by omega, rfl⟩


set_option maxHeartbeats 4000000 in
/-- Gallai's bound when every missing edge joins cyclically consecutive vertices. -/
theorem cyclicComplement {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (hm : 0 < m) (e : V ≃ Fin (2 * m))
    (hg : ∀ x y, x ≠ y → ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
      (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) → G.Adj x y) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let vertex (m i j : ℕ) : ℕ :=
    if j % 2 = 0 then i + j / 2
    else if j / 2 < i then i - (j / 2 + 1) else i + 2 * m - (j / 2 + 1)

  let position (m i x : ℕ) : ℕ :=
    if x < i then 2 * (i - x) - 1 else if x < i + m then 2 * (x - i) else 2 * (i + 2 * m - x) - 1

  let color (m x y : ℕ) : ℕ :=
    (if x + y + 1 < 2 * m then x + y + 1 else x + y + 1 - 2 * m) / 2

  let consecutive (n x y : ℕ) : Prop :=
    x + 1 = y ∨ y + 1 = x ∨ x + (n - 1) = y ∨ y + (n - 1) = x

  have vertex_lt {m i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      vertex m i j < 2 * m := by unfold vertex; split_ifs <;> omega

  have position_vertex {m i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      position m i (vertex m i j) = j := by unfold vertex position; split_ifs <;> omega

  have vertex_position {m i x : ℕ} (hi : i < m) (hx : x < 2 * m) :
      vertex m i (position m i x) = x := by unfold vertex position; split_ifs <;> omega

  have position_lt {m i x : ℕ} (hi : i < m) (hx : x < 2 * m) :
      position m i x < 2 * m := by unfold position; split_ifs <;> omega

  have color_lt {m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) :
      color m x y < m := by unfold color; split_ifs <;> omega

  have color_comm (m x y : ℕ) : color m x y = color m y x := by
    simp [color, Nat.add_comm x y]

  have color_step {m i j : ℕ} (hi : i < m) (hj : j + 1 < 2 * m) :
      color m (vertex m i j) (vertex m i (j + 1)) = i := by
    unfold color vertex; split_ifs <;> omega

  have pos_step {m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) (hne : x ≠ y) :
      let i := color m x y
      position m i x + 1 = position m i y ∨ position m i y + 1 = position m i x := by
    dsimp only
    unfold position color
    split_ifs <;> omega

  have interior {m i j : ℕ} (hi : i < m) (hj : 0 < j) (he : j + 2 < 2 * m) :
      ¬ consecutive (2 * m) (vertex m i j) (vertex m i (j + 1)) := by
    unfold vertex consecutive; split_ifs <;> omega

  let f (i j : ℕ) := e.symm (⟨vertex m i j % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m))
  have label {i j : ℕ} (hi : i < m) (hj : j < 2 * m) :
      (e (f i j)).val = vertex m i j := by
    simp [f, Nat.mod_eq_of_lt (vertex_lt hi hj)]
  have atPos {i : ℕ} (hi : i < m) (x : V) : f i (position m i (e x).val) = x := by
    apply e.injective
    apply Fin.ext
    rw [label hi (position_lt hi (e x).isLt), vertex_position hi (e x).isLt]
  have inj {i j k : ℕ} (hi : i < m) (hj : j < 2 * m) (hk : k < 2 * m) (h : f i j = f i k) : j = k := by
    have h' := congrArg (fun v ↦ (e v).val) h
    change (e (f i j)).val = (e (f i k)).val at h'
    rw [label hi hj, label hi hk] at h'
    simpa only [position_vertex hi hj, position_vertex hi hk] using congrArg (position m i) h'
  have one (i : Fin m) : ∃ H : G.Subgraph, IsPathSubgraph H ∧
      ∀ x y, s(x, y) ∈ H.edgeSet ↔ G.Adj x y ∧ color m (e x).val (e y).val = i.val := by
    -- The first and last edges are the only ones that may be missing.
    let a : ℕ := if G.Adj (f i 0) (f i 1) then 0 else 1
    let b : ℕ := if G.Adj (f i (2 * m - 2)) (f i (2 * m - 1)) then 2 * m - 1 else 2 * m - 2
    have ha : a ≤ 1 := by dsimp [a]; split <;> omega
    have hb : 2 * m - 2 ≤ b ∧ b ≤ 2 * m - 1 := by dsimp [b]; split <;> omega
    have valid {j : ℕ} (hj : j + 1 < 2 * m) :
        G.Adj (f i j) (f i (j + 1)) ↔ a ≤ j ∧ j < b := by
      constructor
      · intro hed
        constructor
        · by_cases h0 : j = 0
          · subst j; simp [a, hed]
          · omega
        · dsimp [b]; split
          · omega
          · rename_i hn
            by_contra h
            have h1 : j = 2 * m - 2 := by omega
            have h2 : j + 1 = 2 * m - 1 := by omega
            exact hn (h1 ▸ (show G.Adj (f i j) (f i (2 * m - 1)) from h2 ▸ hed))
      · rintro ⟨haj, hjb⟩
        by_cases h0 : j = 0
        · subst j
          by_contra hn
          simp [a, hn] at haj
        by_cases hlast : j + 2 = 2 * m
        · have h1 : j = 2 * m - 2 := by omega
          have h2 : j + 1 = 2 * m - 1 := by omega
          rw [h2, h1]
          by_contra hn
          simp [b, hn] at hjb
          omega
        apply hg
        · intro h
          have := inj i.isLt (by omega : j < 2 * m) hj h
          omega
        · rw [label i.isLt (by omega), label i.isLt hj]
          exact interior i.isLt (by omega) (by omega)
    obtain ⟨p, hp, _, he⟩ := segment (G := G) (f i) a (b - a)
      (fun j k _ hj _ hk h ↦ inj i.isLt (by omega) (by omega) h)
      (fun j hj hj' ↦ (valid (by omega)).2 ⟨hj, by omega⟩)
    refine ⟨p.toSubgraph, ⟨_, _, p, hp, rfl⟩, ?_⟩
    intro x y
    rw [Walk.edgeSet_toSubgraph, he]
    constructor
    · rintro ⟨j, hja, hjb, hj⟩
      have hlt : j + 1 < 2 * m := by omega
      have had := (valid hlt).2 ⟨hja, by omega⟩
      have hc := color_step i.isLt hlt
      rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨had, by rwa [label i.isLt (by omega), label i.isLt hlt]⟩
      · exact ⟨had.symm, by rwa [color_comm, label i.isLt (by omega), label i.isLt hlt]⟩
    · rintro ⟨had, hc⟩
      have hxy : (e x).val ≠ (e y).val := fun h ↦ had.ne (e.injective (Fin.ext h))
      have hstep := pos_step (e x).isLt (e y).isLt hxy
      dsimp only at hstep
      rw [hc] at hstep
      have step {x y : V} (h : G.Adj x y)
          (hs : position m i (e x).val + 1 = position m i (e y).val) :
          ∃ j, a ≤ j ∧ j < a + (b - a) ∧ s(x, y) = s(f i j, f i (j + 1)) := by
        let j := position m i (e x).val
        have hx : f i j = x := atPos i.isLt x
        have hy : f i (j + 1) = y := by rw [hs, atPos i.isLt y]
        have hylt := position_lt i.isLt (e y).isLt
        have hj : j + 1 < 2 * m := by simpa only [j, hs] using hylt
        have hbds := (valid hj).1 (by rwa [hx, hy])
        exact ⟨j, hbds.1, by omega, by rw [hx, hy]⟩
      rcases hstep with hs | hs
      · exact step had hs
      · simpa only [Sym2.eq_swap (a := y) (b := x)] using step had.symm hs
  choose H hpath hmem using one
  refine ⟨Finset.univ.image H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
    exact hpath i
  · intro K hK L hL hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hL
    apply Set.disjoint_left.mpr
    intro z hz hz'
    induction z using Sym2.inductionOn with
    | _ x y =>
      exact hne (congrArg H (Fin.ext (((hmem i x y).mp hz).2.symm.trans ((hmem j x y).mp hz').2)))
  · ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨K, ⟨i, rfl⟩, h⟩
        exact ((hmem i x y).mp h).1
      · intro h
        let i : Fin m := ⟨_, color_lt (e x).isLt (e y).isLt⟩
        exact ⟨H i, ⟨i, rfl⟩, (hmem i x y).mpr ⟨h, rfl⟩⟩
  · have hc := Fintype.card_congr e
    simp only [Fintype.card_fin] at hc
    calc
      _ ≤ m := by simpa using (Finset.card_image_le (f := H) (s := Finset.univ))
      _ ≤ _ := by rw [hc]; simp

/-- Gallai's bound on connected graphs of odd order. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    Odd n →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- Even order, with a missing chord in every cyclic ordering of the vertices. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    Even n →
    (∀ m : ℕ, 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
      x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
      (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y) →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(n : ℚ) / 2⌉₊

/-- Solve the finite-label instance using the two residuals and the cyclic construction. -/
theorem finite_case (hodd : H1) (heven : H2) (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(n : ℚ) / 2⌉₊ := by
  classical
  rcases Nat.even_or_odd n with h | h
  · by_cases hr : ∀ m : ℕ, 0 < m → ∀ e : Fin n ≃ Fin (2 * m), ∃ x y : Fin n,
        x ≠ y ∧ ¬ ((e x).val + 1 = (e y).val ∨ (e y).val + 1 = (e x).val ∨
        (e x).val + (2 * m - 1) = (e y).val ∨ (e y).val + (2 * m - 1) = (e x).val) ∧ ¬ G.Adj x y
    · exact heven n G hG h hr
    · push Not at hr
      obtain ⟨m, hm, e, he⟩ := hr
      simpa only [Fintype.card_fin] using cyclicComplement G m hm e (by
        intro x y hn hc
        exact he x y hn (by simpa only [not_or] using hc))
  · exact hodd n G hG h

private theorem transport {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {J : SimpleGraph W} (e : G ≃g J) (D : Finset G.Subgraph)
    (hp : ∀ H ∈ D, IsPathSubgraph H) (hd : IsDecomposition G D)
    (hc : D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊) :
    ∃ E : Finset J.Subgraph, (∀ H ∈ E, IsPathSubgraph H) ∧ IsDecomposition J E ∧
      E.card ≤ ⌈(Fintype.card W : ℚ) / 2⌉₊ := by
  classical
  let g := Subgraph.map e.toHom
  have inj : Function.Injective (Sym2.map e.toHom) := Sym2.map.injective e.injective
  refine ⟨D.image g, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨u, v, p, h, rfl⟩ := hp _ hH
    exact ⟨_, _, p.map e.toHom, h.map e.injective, (Walk.toSubgraph_map ..).symm⟩
  · intro K hK L hL hn
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint ((A.map e.toHom).edgeSet) ((B.map e.toHom).edgeSet)
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    apply Set.disjoint_left.2
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 (hd.1 hA hB (fun h ↦ hn (congrArg g h))) ha (inj hab ▸ hb)
  · ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨K, _, h⟩
        exact K.adj_sub h
      · intro h
        have hm : s(e.symm x, e.symm y) ∈ G.edgeSet := e.symm.toHom.map_adj h
        rw [← hd.2] at hm
        obtain ⟨A, hA, ha⟩ := (show ∃ A ∈ D, s(e.symm x, e.symm y) ∈ A.edgeSet by simpa using hm)
        refine ⟨g A, ⟨A, hA, rfl⟩, ?_⟩
        change _ ∈ (A.map e.toHom).edgeSet
        rw [Subgraph.edgeSet_map]
        exact ⟨_, ha, by simp [Sym2.map_mk]⟩
  · rw [← Fintype.card_congr e.toEquiv]
    exact Finset.card_image_le.trans hc


theorem main : H1 → H2 → type_of% @Erdos583.erdos_583 := by
  classical
  intro hodd heven V _ G hG
  let e := Fintype.equivFin V
  let iso := Iso.map e G
  obtain ⟨D, hp, hd, hc⟩ := finite_case hodd heven _ _ (iso.connected_iff.mp hG)
  exact transport iso.symm D hp hd (by simpa only [Fintype.card_fin] using hc)

end OMA.R_Erdos583_erdos_583_R3
