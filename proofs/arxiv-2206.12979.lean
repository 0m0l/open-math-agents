import OMAStatements.S_arxiv_2206_12979

open OMA.S_arxiv_2206_12979

namespace OMAX

/-- path c2 - R0 - c0 - R1 - c3 - R2 - c1 labelled 0..6. -/
def Hedge : Fin 6 → Sym2 (Fin 7)
  | 0 => s(1, 2) | 1 => s(3, 2) | 2 => s(5, 6) | 3 => s(1, 0) | 4 => s(3, 4) | 5 => s(5, 4)

def H : OrderedGraph (Fin 7) (Fin 6) where
  edge := Hedge
  injective_edge := by decide
  no_loops := by decide

lemma H_graph : H.graph = SimpleGraph.pathGraph 7 := by
  ext u v
  simp only [OrderedGraph.graph, SimpleGraph.fromEdgeSet_adj, Set.mem_range, H,
    SimpleGraph.pathGraph_adj]
  revert u v
  decide

instance pg7dec : DecidableRel (SimpleGraph.pathGraph 7).Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.pathGraph_adj (u := a) (v := b)).symm

lemma H_acyclic : H.graph.IsAcyclic := by
  rw [H_graph]
  have : (SimpleGraph.pathGraph 7).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.pathGraph_connected 6, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  exact this.isAcyclic

lemma H_close : H.CloseColorClass := by
  refine ⟨fun x => decide (x.val % 2 = 0), ?_, ?_⟩
  · intro u v h
    rw [H_graph, SimpleGraph.pathGraph_adj] at h
    revert u v
    decide
  · intro v
    simp only [OrderedGraph.Close, H]
    revert v
    decide


lemma lexA {b : ℕ} {α : Type} [LinearOrder α] {x y : Fin b → α} (h : toLex x ≤ toLex y)
    (u : Fin b) (hu : ∀ j < u, x j = y j) : x u ≤ y u := by
  rcases h.lt_or_eq with h | h
  · obtain ⟨i, hi, hlt⟩ := h
    rcases lt_trichotomy i u with h1 | h1 | h1
    · exact absurd (hu i h1) (ne_of_lt hlt)
    · subst h1; exact le_of_lt hlt
    · exact le_of_eq (hi u h1)
  · have : x = y := toLex.injective h
    subst this; exact le_rfl

lemma lexB {b : ℕ} {α : Type} [LinearOrder α] {x y z : Fin b → α} (h1 : toLex x ≤ toLex y)
    (h2 : toLex y ≤ toLex z) (u : Fin b) (hu : ∀ j < u, x j = z j) : ∀ j < u, x j = y j := by
  suffices ∀ n, ∀ j : Fin b, j.val < n → j < u → x j = y j from fun j hj => this _ j (Nat.lt_succ_self _) hj
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hju
    have hb : ∀ j' < j, x j' = y j' := fun j' hj' => ih j' (by omega) (lt_trans hj' hju)
    have a1 := lexA h1 j hb
    have a2 := lexA h2 j (fun j' hj' => (hb j' hj').symm.trans (hu j' (lt_trans hj' hju)))
    rw [← hu j hju] at a2
    exact le_antisymm a1 a2

lemma arith {b K : ℕ} (c0 c1 c2 c3 : Fin b → Fin K) (i0 i1 i2 i3 : Fin b → Fin 2)
    (s0 s1 s2 : ℕ) (hs : s0 < s1) (hs' : s1 < s2)
    (h01 : toLex c0 ≤ toLex c1) (h12 : toLex c1 ≤ toLex c2) (h23 : toLex c2 ≤ toLex c3)
    (hne : (c0, i0) ≠ (c3, i3))
    (e0 : ∀ u, (c0 u : ℕ) + s0 * i0 u = c2 u + s0 * i2 u)
    (e1 : ∀ u, (c0 u : ℕ) + s1 * i0 u = c3 u + s1 * i3 u)
    (e2 : ∀ u, (c1 u : ℕ) + s2 * i1 u = c3 u + s2 * i3 u) : False := by
  have h03 : toLex c0 ≤ toLex c3 := h01.trans (h12.trans h23)
  have hne' : c0 ≠ c3 := by
    intro h
    apply hne
    subst h
    have : i0 = i3 := by
      funext u
      have := e1 u
      apply Fin.ext
      have hpos : 0 < s1 := by omega
      have := Nat.eq_of_mul_eq_mul_left hpos (by omega : s1 * (i0 u : ℕ) = s1 * i3 u)
      exact this
    rw [this]
  have hlt : toLex c0 < toLex c3 := lt_of_le_of_ne h03 (fun h => hne' (toLex.injective h))
  obtain ⟨u, hu, hltu⟩ := hlt
  have hu' : ∀ j < u, c0 j = c3 j := fun j hj => hu j hj
  have a1 := lexB h01 (h12.trans h23) u hu'
  have a2 := lexB (h01.trans h12) h23 u hu'
  have b1 := lexA h01 u a1
  have b2 := lexA h12 u (fun j hj => (a1 j hj).symm.trans (a2 j hj))
  have hltu' : (c0 u : ℕ) < c3 u := hltu
  have b1' : (c0 u : ℕ) ≤ c1 u := b1
  have b2' : (c1 u : ℕ) ≤ c2 u := b2
  have f0 := e0 u
  have f1 := e1 u
  have f2 := e2 u
  have g0 := (i0 u).isLt
  have g1 := (i1 u).isLt
  have g2 := (i2 u).isLt
  have g3 := (i3 u).isLt
  generalize (i0 u : ℕ) = a0 at *
  generalize (i1 u : ℕ) = a1 at *
  generalize (i2 u : ℕ) = a2 at *
  generalize (i3 u : ℕ) = a3 at *
  interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> omega


abbrev Row (b m K : ℕ) := Fin m × (Fin b → Fin (K + m))
abbrev Col (b K : ℕ) := (Fin b → Fin K) × (Fin b → Fin 2)
abbrev Wt (b m K : ℕ) := Row b m K ⊕ Col b K
abbrev Ft (b m K : ℕ) := Col b K × Fin m

def ck {b K : ℕ} (c : Col b K) : Lex (Fin b → Fin K) ×ₗ Lex (Fin b → Fin 2) :=
  toLex (toLex c.1, toLex c.2)

def fk {b m K : ℕ} (p : Ft b m K) : (Lex (Fin b → Fin K) ×ₗ Lex (Fin b → Fin 2)) ×ₗ Fin m :=
  toLex (ck p.1, p.2)

lemma fk_inj {b m K : ℕ} : Function.Injective (@fk b m K) := by
  intro p q h
  simp only [fk, ck, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact Prod.ext (Prod.ext h1 h2) h3

noncomputable abbrev FOrd (b m K : ℕ) : LinearOrder (Ft b m K) := LinearOrder.lift' fk fk_inj

def rowOf {b m K : ℕ} (p : Ft b m K) : Row b m K :=
  (p.2, fun u => ⟨p.1.1 u + p.2 * p.1.2 u, by
    have h1 := (p.1.1 u).isLt
    have h2 := (p.2).isLt
    have h3 := (p.1.2 u).isLt
    have : (p.2 : ℕ) * p.1.2 u ≤ p.2 := by
      interval_cases ((p.1.2 u : ℕ)) <;> simp
    omega⟩)

def Gh (b m K : ℕ) : OrderedGraph (Wt b m K) (Ft b m K) where
  edge p := s(Sum.inr p.1, Sum.inl (rowOf p))
  injective_edge := by
    intro p q h
    simp only [Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, and_false, or_false] at h
    obtain ⟨h1, h2⟩ := h
    have : p.2 = q.2 := congrArg Prod.fst h2
    exact Prod.ext h1 this
  no_loops := by
    intro p
    simp [Sym2.mk_isDiag_iff]

lemma lt_fst {b m K : ℕ} {p q : Ft b m K} (h : (FOrd b m K).lt p q) : ck p.1 ≤ ck q.1 := by
  change fk p < fk q at h
  rw [Prod.Lex.lt_iff] at h
  simp only [fk, ofLex_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

lemma lt_snd {b m K : ℕ} {p q : Ft b m K} (h : (FOrd b m K).lt p q) (he : p.2 = q.2) :
    ck p.1 < ck q.1 := by
  change fk p < fk q at h
  rw [Prod.Lex.lt_iff] at h
  simp only [fk, ofLex_toLex] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · rw [he] at h; exact absurd h (lt_irrefl _)

lemma lt_same {b m K : ℕ} {p q : Ft b m K} (h : (FOrd b m K).lt p q) (he : p.1 = q.1) :
    p.2 < q.2 := by
  change fk p < fk q at h
  rw [Prod.Lex.lt_iff] at h
  simp only [fk, ofLex_toLex] at h
  rcases h with h | ⟨_, h⟩
  · rw [he] at h; exact absurd h (lt_irrefl _)
  · exact h

lemma ck_le {b K : ℕ} {x y : Col b K} (h : ck x ≤ ck y) : toLex x.1 ≤ toLex y.1 := by
  rw [ck, ck, Prod.Lex.le_iff] at h
  simp only [ofLex_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h


lemma rowEq {b m K : ℕ} {p q : Ft b m K} (h : rowOf p = rowOf q) :
    p.2 = q.2 ∧ ∀ u, (p.1.1 u : ℕ) + p.2 * p.1.2 u = q.1.1 u + q.2 * q.1.2 u := by
  refine ⟨congrArg Prod.fst h, fun u => ?_⟩
  have := congrArg Fin.val (congrFun (congrArg Prod.snd h) u)
  simpa [rowOf] using this

lemma avoid (b m K : ℕ) :
    ¬ @OrderedGraph.Contains (Fin 7) (Fin 6) (Wt b m K) (Ft b m K) _ (FOrd b m K) (Gh b m K) H := by
  rintro ⟨v, e, he, hmap⟩
  have E0 := hmap 0
  have E1 := hmap 1
  have E2 := hmap 2
  have E3 := hmap 3
  have E4 := hmap 4
  have E5 := hmap 5
  simp only [H, Hedge, Gh, Sym2.map_pair_eq, Sym2.eq_iff] at E0 E1 E2 E3 E4 E5
  have o01 := he (show (0 : Fin 6) < 1 by decide)
  have o12 := he (show (1 : Fin 6) < 2 by decide)
  have o13 := he (show (1 : Fin 6) < 3 by decide)
  have o23 := he (show (2 : Fin 6) < 3 by decide)
  have o34 := he (show (3 : Fin 6) < 4 by decide)
  have o45 := he (show (4 : Fin 6) < 5 by decide)
  rcases E0 with ⟨a0, b0⟩ | ⟨a0, b0⟩
  · rcases E3 with ⟨a3, b3⟩ | ⟨a3, b3⟩
    · rcases E1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
      · have hc : (e 0).1 = (e 3).1 := Sum.inr_injective (a0.symm.trans a3)
        have hr := rowEq (Sum.inl_injective (b0.symm.trans b1))
        have x1 := lt_snd o01 hr.1
        have x2 := lt_fst o13
        rw [← hc] at x2
        exact absurd (lt_of_lt_of_le x1 x2) (lt_irrefl _)
      · rw [b0] at b1; cases b1
    · rw [a0] at a3; cases a3
  · rcases E1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · rw [b0] at b1; cases b1
    rcases E3 with ⟨a3, b3⟩ | ⟨a3, b3⟩
    · rw [a0] at a3; cases a3
    rcases E4 with ⟨a4, b4⟩ | ⟨a4, b4⟩
    · rw [a1] at a4; cases a4
    rcases E5 with ⟨a5, b5⟩ | ⟨a5, b5⟩
    · rw [b4] at b5; cases b5
    rcases E2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rw [a5] at a2; cases a2
    have c01 : (e 1).1 = (e 0).1 := Sum.inr_injective (b1.symm.trans b0)
    have c45 : (e 5).1 = (e 4).1 := Sum.inr_injective (b5.symm.trans b4)
    have r03 := rowEq (Sum.inl_injective (a0.symm.trans a3))
    have r14 := rowEq (Sum.inl_injective (a1.symm.trans a4))
    have r25 := rowEq (Sum.inl_injective (a2.symm.trans a5))
    have hne : (e 0).1 ≠ (e 4).1 := by
      intro h
      have : v 2 = v 4 := by rw [b0, b4, h]
      exact absurd (v.injective this) (by decide)
    have s01 := lt_same o01 c01.symm
    have s45 := lt_same o45 c45.symm
    have l12 := ck_le (lt_fst o12)
    have l23 := ck_le (lt_fst o23)
    have l34 := ck_le (lt_fst o34)
    rw [c01] at l12
    refine arith (e 0).1.1 (e 2).1.1 (e 3).1.1 (e 4).1.1 (e 0).1.2 (e 2).1.2 (e 3).1.2 (e 4).1.2
      (e 0).2 (e 1).2 (e 2).2 s01 ?_ l12 l23 l34 hne ?_ ?_ ?_
    · rw [r14.1, r25.1]; exact s45
    · intro u; have := r03.2 u; rw [← r03.1] at this; exact this
    · intro u; have := r14.2 u; rw [c01, ← r14.1] at this; exact this
    · intro u; have := r25.2 u; rw [c45, ← r25.1] at this; exact this


lemma bpow (b : ℕ) (hb : 1 ≤ b) : ((b : ℝ) + 1) ^ b ≤ 3 * (b : ℝ) ^ b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((b : ℝ) + 1) ^ b = (b : ℝ) ^ b * (1 + (b : ℝ)⁻¹) ^ b := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h1]
  have h2 := Real.one_add_inv_pow_le_exp (n := b)
  have h3 := Real.exp_one_lt_d9
  have h4 : (0 : ℝ) ≤ (b : ℝ) ^ b := by positivity
  nlinarith

lemma count (C : ℝ) (hC : 0 < C) (k b : ℕ) (hb : 1 ≤ b)
    (hbig : 4 * C * 5 ^ k * (b : ℝ) ^ (2 * k) < 2 ^ b) :
    C * (((2 ^ b * ((b * 2 ^ b + 2 ^ b) ^ b) + (b * 2 ^ b) ^ b * 2 ^ b : ℕ) : ℝ)) *
      Real.log (((2 ^ b * ((b * 2 ^ b + 2 ^ b) ^ b) + (b * 2 ^ b) ^ b * 2 ^ b : ℕ) : ℝ)) ^ k
      < (((b * 2 ^ b) ^ b * 2 ^ b * 2 ^ b : ℕ) : ℝ) := by
  set W : ℕ := 2 ^ b * ((b * 2 ^ b + 2 ^ b) ^ b) + (b * 2 ^ b) ^ b * 2 ^ b with hWdef
  set N0 : ℝ := ((b : ℝ) * 2 ^ b) ^ b * 2 ^ b with hN0
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN0pos : 0 < N0 := by positivity
  have hWle : (W : ℝ) ≤ 4 * N0 := by
    rw [hWdef]; push_cast
    have e1 : ((b : ℝ) * 2 ^ b + 2 ^ b) ^ b = ((2 : ℝ) ^ b) ^ b * ((b : ℝ) + 1) ^ b := by
      rw [← mul_pow]; ring
    have e2 : ((b : ℝ) * 2 ^ b) ^ b = ((2 : ℝ) ^ b) ^ b * (b : ℝ) ^ b := by
      rw [← mul_pow]; ring
    rw [e1, hN0, e2]
    have := bpow b hb
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ b := by positivity
    nlinarith
  have hW1 : (1 : ℝ) ≤ W := by
    have : 1 ≤ W := by
      rw [hWdef]
      have : 1 ≤ 2 ^ b * ((b * 2 ^ b + 2 ^ b) ^ b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact_mod_cast this
  have hN0le : N0 ≤ 2 ^ (2 * b ^ 2 + b) := by
    have hb2 : (b : ℝ) ≤ 2 ^ b := by exact_mod_cast (Nat.lt_two_pow_self).le
    have : ((b : ℝ) * 2 ^ b) ^ b ≤ ((2 : ℝ) ^ b * 2 ^ b) ^ b :=
      pow_le_pow_left₀ (by positivity) (by gcongr) b
    calc N0 ≤ ((2 : ℝ) ^ b * 2 ^ b) ^ b * 2 ^ b := by rw [hN0]; gcongr
      _ = 2 ^ (2 * b ^ 2 + b) := by rw [← pow_add, ← pow_mul, pow_add]; ring_nf
  have hlog : Real.log W ≤ 5 * (b : ℝ) ^ 2 := by
    have h1 : Real.log W ≤ Real.log ((2 : ℝ) ^ (2 * b ^ 2 + b + 2)) := by
      apply Real.log_le_log (by linarith)
      calc (W : ℝ) ≤ 4 * N0 := hWle
        _ ≤ 4 * 2 ^ (2 * b ^ 2 + b) := by linarith
        _ = 2 ^ (2 * b ^ 2 + b + 2) := by rw [pow_add]; ring
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    push_cast at h1
    have h4 : (2 * (b : ℝ) ^ 2 + b + 2) ≤ 5 * (b : ℝ) ^ 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ 2 * (b : ℝ) ^ 2 + b + 2 := by positivity
    nlinarith
  have hlog0 : 0 ≤ Real.log W := Real.log_nonneg hW1
  have hF : ((((b * 2 ^ b) ^ b * 2 ^ b * 2 ^ b : ℕ) : ℝ)) = N0 * 2 ^ b := by
    rw [hN0]; push_cast; ring
  rw [hF]
  calc C * (W : ℝ) * Real.log W ^ k ≤ C * (4 * N0) * (5 * (b : ℝ) ^ 2) ^ k := by
        gcongr
    _ = (4 * C * 5 ^ k * (b : ℝ) ^ (2 * k)) * N0 := by rw [mul_pow, ← pow_mul]; ring
    _ < 2 ^ b * N0 := by gcongr
    _ = N0 * 2 ^ b := by ring

end OMAX

lemma OMAX.exists_b (C : ℝ) (k : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ 4 * C * 5 ^ k * (b : ℝ) ^ (2 * k) < 2 ^ b := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (r := (2 : ℝ)) (by norm_num)
  have hc : (0 : ℝ) < 1 / (4 * |C| * 5 ^ k + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have h := hN (max N 1) (le_max_left _ _)
  set x : ℝ := ((max N 1 : ℕ) : ℝ) ^ (2 * k)
  have h2 : (0 : ℝ) < 2 ^ (max N 1) := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at h
  have hx : 0 ≤ x := by positivity
  have hC : C ≤ |C| := le_abs_self C
  have h5 : (0 : ℝ) < 5 ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hC (mul_nonneg h5.le hx)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_12979.main) := by
  intro h
  obtain ⟨C, hC, k, hk⟩ := h OMAX.H ⟨0⟩ OMAX.H_acyclic OMAX.H_close
  obtain ⟨b, hb, hbig⟩ := OMAX.exists_b C k
  have hW : Fintype.card (OMAX.Wt b (2 ^ b) (b * 2 ^ b)) =
      2 ^ b * ((b * 2 ^ b + 2 ^ b) ^ b) + (b * 2 ^ b) ^ b * 2 ^ b := by
    simp [OMAX.Wt, OMAX.Row, OMAX.Col]
  have hF : Fintype.card (OMAX.Ft b (2 ^ b) (b * 2 ^ b)) = (b * 2 ^ b) ^ b * 2 ^ b * 2 ^ b := by
    simp [OMAX.Ft, OMAX.Col]
  have h2 : 2 ≤ Fintype.card (OMAX.Wt b (2 ^ b) (b * 2 ^ b)) := by
    rw [hW]
    have h1 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have h3 : 0 < (b * 2 ^ b + 2 ^ b) ^ b := by positivity
    calc 2 ≤ 2 ^ b := h1
      _ ≤ 2 ^ b * (b * 2 ^ b + 2 ^ b) ^ b := Nat.le_mul_of_pos_right _ h3
      _ ≤ _ := Nat.le_add_right _ _
  have := @hk (OMAX.Wt b (2 ^ b) (b * 2 ^ b)) (OMAX.Ft b (2 ^ b) (b * 2 ^ b)) _ _
    (OMAX.FOrd b (2 ^ b) (b * 2 ^ b)) (OMAX.Gh b (2 ^ b) (b * 2 ^ b)) h2 (OMAX.avoid _ _ _)
  rw [hW, hF] at this
  exact absurd this (not_le.mpr (OMAX.count C hC k b hb hbig))
