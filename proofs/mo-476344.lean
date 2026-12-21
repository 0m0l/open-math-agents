import OMAStatements.S_mo_476344

namespace OMA.S_mo_476344

open Classical in
private lemma tutte_grid1 : tuttePoly (squareGridGraph 1) = 1 := by
  unfold tuttePoly
  have hE : (squareGridGraph 1).edgeFinset = ∅ := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, squareGridGraph]
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      fin_cases u1; fin_cases u2; fin_cases v1; fin_cases v2
      decide
  dsimp only
  rw [hE, Finset.powerset_empty, Finset.sum_singleton]
  have hc : Nat.card (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 1 × Fin 1)))).ConnectedComponent = 1 := by
    haveI : Unique (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 1 × Fin 1)))).ConnectedComponent :=
      { default := SimpleGraph.connectedComponentMk _ (0, 0)
        uniq := by
          intro x
          induction x using SimpleGraph.ConnectedComponent.ind with
          | _ u =>
            rcases u with ⟨u1, u2⟩
            fin_cases u1; fin_cases u2
            rfl }
    exact Nat.card_unique
  rw [Finset.coe_empty, hc]
  simp

private lemma card_cc_path4 {V : Type*} [Fintype V] [DecidableEq V]
    (w : Fin 4 ≃ V) (A : Finset (Sym2 V))
    (hA : A ⊆ {s(w 0, w 1), s(w 1, w 2), s(w 2, w 3)}) :
    Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent = 4 - A.card := by
  let G := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  let b0 : Bool := decide (s(w 0, w 1) ∈ A)
  let b1 : Bool := decide (s(w 1, w 2) ∈ A)
  let b2 : Bool := decide (s(w 2, w 3) ∈ A)
  let rep : Fin 4 → Fin 4
    | 0 => 0
    | 1 => if b0 then 0 else 1
    | 2 => if b1 then (if b0 then 0 else 1) else 2
    | 3 => if b2 then (if b1 then (if b0 then 0 else 1) else 2) else 3
  have hrep_adj : ∀ u v : V, G.Adj u v → rep (w.symm u) = rep (w.symm v) := by
    intro u v huv
    have hmem : s(u, v) ∈ A := huv.1
    have hsub := hA hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with h | h | h
    · have hb0 : b0 = true := by simp [b0, ← h, hmem]
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rep, hb0]
    · have hb1 : b1 = true := by simp [b1, ← h, hmem]
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rep, hb1]
    · have hb2 : b2 = true := by simp [b2, ← h, hmem]
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rep, hb2]
  have hrep_reach : ∀ u v : V, G.Reachable u v → rep (w.symm u) = rep (w.symm v) := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hrep_adj _ _ hadj).trans ih
  have hreach_rep : ∀ i : Fin 4, G.Reachable (w i) (w (rep i)) := by
    have h01 : b0 = true → G.Reachable (w 1) (w 0) := by
      intro hb
      have hmem : s(w 0, w 1) ∈ A := of_decide_eq_true hb
      exact (SimpleGraph.Adj.reachable ⟨by change s(w 1, w 0) ∈ (A : Set _); rw [Sym2.eq_swap]; exact hmem, fun h => by simpa using w.injective h⟩)
    have h12 : b1 = true → G.Reachable (w 2) (w 1) := by
      intro hb
      have hmem : s(w 1, w 2) ∈ A := of_decide_eq_true hb
      exact (SimpleGraph.Adj.reachable ⟨by change s(w 2, w 1) ∈ (A : Set _); rw [Sym2.eq_swap]; exact hmem, fun h => by simpa using w.injective h⟩)
    have h23 : b2 = true → G.Reachable (w 3) (w 2) := by
      intro hb
      have hmem : s(w 2, w 3) ∈ A := of_decide_eq_true hb
      exact (SimpleGraph.Adj.reachable ⟨by change s(w 3, w 2) ∈ (A : Set _); rw [Sym2.eq_swap]; exact hmem, fun h => by simpa using w.injective h⟩)
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · dsimp [rep]
      split_ifs with h0
      · exact h01 h0
      · exact SimpleGraph.Reachable.refl _
    · dsimp [rep]
      split_ifs with h1 h0
      · exact (h12 h1).trans (h01 h0)
      · exact h12 h1
      · exact SimpleGraph.Reachable.refl _
    · dsimp [rep]
      split_ifs with h2 h1 h0
      · exact (h23 h2).trans ((h12 h1).trans (h01 h0))
      · exact (h23 h2).trans (h12 h1)
      · exact h23 h2
      · exact SimpleGraph.Reachable.refl _
  let φ : G.ConnectedComponent → Finset.univ.image rep := fun c =>
    ⟨Quot.lift (fun v => rep (w.symm v)) (fun u v h => hrep_reach u v h) c, by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro c1 c2 h
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          have heq : rep (w.symm u) = rep (w.symm v) := congrArg Subtype.val h
          have hu : G.Reachable u (w (rep (w.symm u))) := by
            simpa using hreach_rep (w.symm u)
          have hv : G.Reachable v (w (rep (w.symm v))) := by
            simpa using hreach_rep (w.symm v)
          rw [heq] at hu
          exact SimpleGraph.ConnectedComponent.sound (hu.trans hv.symm)
    · rintro ⟨r, hr⟩
      rcases Finset.mem_image.1 hr with ⟨i, _, rfl⟩
      refine ⟨SimpleGraph.connectedComponentMk G (w i), ?_⟩
      apply Subtype.ext
      simp [φ, SimpleGraph.connectedComponentMk]
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcardA : A.card = (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) := by
    have h1 : s(w 0, w 1) ≠ s(w 1, w 2) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (w.injective h) (by decide)
    have h2 : s(w 0, w 1) ≠ s(w 2, w 3) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (w.injective h) (by decide)
    have h3 : s(w 1, w 2) ≠ s(w 2, w 3) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (w.injective h) (by decide)
    have hA_eq : A = ({s(w 0, w 1), s(w 1, w 2), s(w 2, w 3)} : Finset (Sym2 V)).filter (· ∈ A) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hA hx, hx⟩, fun h => h.2⟩
    rw [hA_eq]
    by_cases h0' : s(w 0, w 1) ∈ A <;> by_cases h1' : s(w 1, w 2) ∈ A <;> by_cases h2' : s(w 2, w 3) ∈ A <;>
      simp [b0, b1, b2, h0', h1', h2', Finset.filter_insert, Finset.filter_singleton,
        Finset.card_insert_of_notMem, h1, h2, h3]
  rw [hcardA]
  cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> simp [rep, hb0, hb1, hb2] <;> decide

open Classical in
private lemma card_cc_grid2 (A : Finset (Sym2 (Fin 2 × Fin 2)))
    (hA : A ⊆ (squareGridGraph 2).edgeFinset) :
    Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin 2 × Fin 2)))).ConnectedComponent =
      if A.card = 4 then 1 else 4 - A.card := by
  let v00 : Fin 2 × Fin 2 := (0, 0)
  let v01 : Fin 2 × Fin 2 := (0, 1)
  let v11 : Fin 2 × Fin 2 := (1, 1)
  let v10 : Fin 2 × Fin 2 := (1, 0)
  let e0 : Sym2 (Fin 2 × Fin 2) := s(v00, v01)
  let e1 : Sym2 (Fin 2 × Fin 2) := s(v01, v11)
  let e2 : Sym2 (Fin 2 × Fin 2) := s(v11, v10)
  let e3 : Sym2 (Fin 2 × Fin 2) := s(v10, v00)
  have hE : (squareGridGraph 2).edgeFinset = {e0, e1, e2, e3} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
        simp [squareGridGraph, e0, e1, e2, e3, v00, v01, v11, v10, Sym2.eq_iff]
  rw [hE] at hA
  by_cases h4 : A.card = 4
  · rw [if_pos h4]
    have hEcard : ({e0, e1, e2, e3} : Finset (Sym2 (Fin 2 × Fin 2))).card = 4 := by decide
    have hAeq : A = {e0, e1, e2, e3} := Finset.eq_of_subset_of_card_le hA (by omega)
    rw [hAeq]
    let G := SimpleGraph.fromEdgeSet (({e0, e1, e2, e3} : Finset (Sym2 (Fin 2 × Fin 2))) : Set (Sym2 (Fin 2 × Fin 2)))
    have h01 : G.Adj v00 v01 := ⟨by simp [e0], by decide⟩
    have h12 : G.Adj v01 v11 := ⟨by simp [e1], by decide⟩
    have h23 : G.Adj v11 v10 := ⟨by simp [e2], by decide⟩
    haveI : Unique G.ConnectedComponent :=
      { default := SimpleGraph.connectedComponentMk G v00
        uniq := by
          intro c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | _ u =>
            rcases u with ⟨u1, u2⟩
            fin_cases u1 <;> fin_cases u2
            · rfl
            · exact SimpleGraph.ConnectedComponent.sound h01.reachable.symm
            · exact SimpleGraph.ConnectedComponent.sound (h01.reachable.trans (h12.reachable.trans h23.reachable)).symm
            · exact SimpleGraph.ConnectedComponent.sound (h01.reachable.trans h12.reachable).symm }
    exact Nat.card_unique
  · rw [if_neg h4]
    have hnot : ¬ (e0 ∈ A ∧ e1 ∈ A ∧ e2 ∈ A ∧ e3 ∈ A) := by
      rintro ⟨h0, h1, h2, h3⟩
      have hsub : ({e0, e1, e2, e3} : Finset _) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hEcard : ({e0, e1, e2, e3} : Finset (Sym2 (Fin 2 × Fin 2))).card = 4 := by decide
      have := Finset.card_le_card hsub
      have := Finset.card_le_card hA
      omega
    by_cases he3 : e3 ∉ A
    · let w : Fin 4 ≃ Fin 2 × Fin 2 :=
        { toFun := ![v00, v01, v11, v10]
          invFun := fun p => if p = v00 then 0 else if p = v01 then 1 else if p = v11 then 2 else 3
          left_inv := by intro i; fin_cases i <;> decide
          right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide }
      refine card_cc_path4 w A ?_
      intro x hx
      have := hA hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx he3
    · push_neg at he3
      by_cases he2 : e2 ∉ A
      · let w : Fin 4 ≃ Fin 2 × Fin 2 :=
          { toFun := ![v10, v00, v01, v11]
            invFun := fun p => if p = v10 then 0 else if p = v00 then 1 else if p = v01 then 2 else 3
            left_inv := by intro i; fin_cases i <;> decide
            right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide }
        refine card_cc_path4 w A ?_
        intro x hx
        have := hA hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hx he2
        · exact Or.inl rfl
      · push_neg at he2
        by_cases he1 : e1 ∉ A
        · let w : Fin 4 ≃ Fin 2 × Fin 2 :=
            { toFun := ![v11, v10, v00, v01]
              invFun := fun p => if p = v11 then 0 else if p = v10 then 1 else if p = v00 then 2 else 3
              left_inv := by intro i; fin_cases i <;> decide
              right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide }
          refine card_cc_path4 w A ?_
          intro x hx
          have := hA hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact absurd hx he1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · push_neg at he1
          have he0 : e0 ∉ A := fun h => hnot ⟨h, he1, he2, he3⟩
          let w : Fin 4 ≃ Fin 2 × Fin 2 :=
            { toFun := ![v01, v11, v10, v00]
              invFun := fun p => if p = v01 then 0 else if p = v11 then 1 else if p = v10 then 2 else 3
              left_inv := by intro i; fin_cases i <;> decide
              right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide }
          refine card_cc_path4 w A ?_
          intro x hx
          have := hA hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · exact absurd hx he0
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)

open Classical in
private lemma tutte_grid2 :
    tuttePoly (squareGridGraph 2) =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  unfold tuttePoly
  dsimp only
  have hE_card : (squareGridGraph 2).edgeFinset.card = 4 := by
    let v00 : Fin 2 × Fin 2 := (0, 0)
    let v01 : Fin 2 × Fin 2 := (0, 1)
    let v11 : Fin 2 × Fin 2 := (1, 1)
    let v10 : Fin 2 × Fin 2 := (1, 0)
    have hE : (squareGridGraph 2).edgeFinset = {s(v00, v01), s(v01, v11), s(v11, v10), s(v10, v00)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
          simp [squareGridGraph, v00, v01, v11, v10, Sym2.eq_iff]
    rw [hE]
    decide
  have hcE : Nat.card (SimpleGraph.fromEdgeSet ((squareGridGraph 2).edgeFinset : Set (Sym2 (Fin 2 × Fin 2)))).ConnectedComponent = 1 := by
    rw [card_cc_grid2 _ (Finset.Subset.refl _), hE_card]
    rfl
  have hrew : ∑ A ∈ (squareGridGraph 2).edgeFinset.powerset,
      ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ)) ^
        (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin 2 × Fin 2)))).ConnectedComponent -
          Nat.card (SimpleGraph.fromEdgeSet ((squareGridGraph 2).edgeFinset : Set (Sym2 (Fin 2 × Fin 2)))).ConnectedComponent) *
      ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ)) ^
        (A.card + Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin 2 × Fin 2)))).ConnectedComponent -
          Fintype.card (Fin 2 × Fin 2)) =
      ∑ A ∈ (squareGridGraph 2).edgeFinset.powerset,
        ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ)) ^ ((if A.card = 4 then 1 else 4 - A.card) - 1) *
        ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ)) ^ (A.card + (if A.card = 4 then 1 else 4 - A.card) - Fintype.card (Fin 2 × Fin 2)) :=
    Finset.sum_congr rfl (fun A hA => by rw [card_cc_grid2 A (Finset.mem_powerset.1 hA), hcE])
  rw [hrew]
  -- Now the summand depends ONLY on A.card!
  have hsum : ∑ A ∈ (squareGridGraph 2).edgeFinset.powerset,
      ((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ)) ^ ((if A.card = 4 then 1 else 4 - A.card) - 1) *
      ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ)) ^ (A.card + (if A.card = 4 then 1 else 4 - A.card) - Fintype.card (Fin 2 × Fin 2)) =
      ∑ k ∈ Finset.range 5,
        ((squareGridGraph 2).edgeFinset.powersetCard k).card •
        (((MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ)) ^ ((if k = 4 then 1 else 4 - k) - 1) *
         ((MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℤ)) ^ (k + (if k = 4 then 1 else 4 - k) - 4)) := by
    have hV : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    simp only [hV]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_congr rfl (fun A hA => by
        rw [(Finset.mem_filter.1 hA).2])]
      rw [Finset.sum_const]
      congr 2
      ext A
      simp [Finset.mem_powersetCard, Finset.mem_powerset]
    · intro A hA
      rw [Finset.mem_range]
      have := Finset.card_le_card (Finset.mem_powerset.1 hA)
      omega
  rw [hsum]
  simp only [Finset.card_powersetCard, hE_card, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42]
  norm_num
  ring

end OMA.S_mo_476344

theorem OMA.solution : type_of% @OMA.S_mo_476344.main :=
  ⟨OMA.S_mo_476344.tutte_grid1, OMA.S_mo_476344.tutte_grid2⟩
