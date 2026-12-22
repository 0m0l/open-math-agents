import OMAReductions.R_mo_463658_R1

/-!
Proof of `mo-463658.R1.H2`: if a square-grid colouring `a : CellColouring w r` has no
monochromatic arm (`¬ arm a`), then the dual boundary between the reachable lower and upper
cell regions forms a finite simple graph in which `(0, r + 1)` and `(w + 2, r + 1)` are the
only odd-degree vertices; by the handshaking lemma on the connected component of `(0, r + 1)`,
they are connected by a path of `positiveEdge`s, giving `crossing a`.
-/

open OMA.S_mo_463658 Finset

private lemma accessible_step {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v z : Vertex}
    (huv : accessible a b u v)
    (hz : 1 ≤ z.1 ∧ z.1 ≤ w ∧ z.2 < 2 * r + 2 ∧ colour a z.1 z.2 = b)
    (hadj : adjacent v z) :
    accessible a b u z := by
  obtain ⟨hu, hv, hpath⟩ := huv
  exact ⟨hu, hz, Relation.ReflTransGen.tail hpath ⟨hv, hz, hadj⟩⟩

private lemma accessible_refl {w r : ℕ} {a : CellColouring w r} {b : Bool} {u : Vertex}
    (hu : 1 ≤ u.1 ∧ u.1 ≤ w ∧ u.2 < 2 * r + 2 ∧ colour a u.1 u.2 = b) :
    accessible a b u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

private lemma colour_side {w r : ℕ} (a : CellColouring w r) {x y : ℕ}
    (hx : x = 0 ∨ w < x) : colour a x y = decide (y ≤ r) := by
  unfold colour
  have hnot : ¬ (0 < x ∧ x ≤ w) := by omega
  simp [hnot]

private lemma four_bool_xor_even (b₁ b₂ b₃ b₄ : Bool) :
    Even ((if b₁ ≠ b₄ then 1 else 0) + (if b₂ ≠ b₃ then 1 else 0) +
      (if b₁ ≠ b₂ then 1 else 0) + (if b₃ ≠ b₄ then 1 else 0)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

private lemma sum_deg_even {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    Even (∑ v : α, (H.neighborFinset v).card) := by
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree] at h
  rw [h]
  exact even_two_mul _

private lemma reachable_of_unique_odd_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V)
    (hs : (G.neighborFinset s).card = 1)
    (heven : ∀ v : V, v ≠ s → v ≠ t → Even (G.neighborFinset v).card) :
    G.Reachable s t := by
  classical
  by_contra hnr
  let C : Set V := { v : V | G.Reachable s v }
  let H : SimpleGraph C := G.induce C
  have hsum_even : Even (∑ v : C, (G.neighborFinset v.val).card) := by
    have heq : (∑ v : C, (G.neighborFinset v.val).card) = ∑ v : C, (H.neighborFinset v).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (Finset.card_bij (fun (u : C) _ => u.val)
        (fun u hu => by simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.induce_adj] at hu ⊢; exact hu)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun u hu => by
          simp only [SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, v.property.trans (SimpleGraph.Adj.reachable hu)⟩, by simp [H, hu], rfl⟩)).symm
    rw [heq]
    exact sum_deg_even H
  let s0 : C := ⟨s, SimpleGraph.Reachable.refl s⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : C => (G.neighborFinset v.val).card) (Finset.mem_univ s0)
  have hrest_even : Even (∑ v ∈ Finset.univ.erase s0, (G.neighborFinset v.val).card) := by
    refine Finset.even_sum _ fun v hv => heven v.val ?_ ?_
    · intro h; exact (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    · intro h; exact hnr (h ▸ v.property)
  rw [← hsplit, show (G.neighborFinset s0.val).card = 1 from hs] at hsum_even
  obtain ⟨k, hk⟩ := hrest_even
  obtain ⟨m, hm⟩ := hsum_even
  omega

theorem OMA.solution : OMA.R_mo_463658_R1.H2 := by
  classical
  intro w r a hncross
  by_contra hnarm
  apply hncross
  let Atrue : ℕ → ℕ → Prop := fun x y => ∃ x₀ : ℕ, accessible a true (x₀, r + 1) (x, y)
  let Afalse : ℕ → ℕ → Prop := fun x y => ∃ x₀ : ℕ, accessible a false (x₀, r) (x, y)
  let inS : ℕ → ℕ → Bool := fun x y => decide ((y ≤ r ∧ ¬ Afalse x y) ∨ (r + 1 ≤ y ∧ Atrue x y))
  have hAtrue_prop : ∀ x y, Atrue x y → 1 ≤ x ∧ x ≤ w ∧ y < 2 * r + 2 ∧ colour a x y = true := by
    rintro x y ⟨x₀, _, hv, _⟩
    exact hv
  have hAfalse_prop : ∀ x y, Afalse x y → 1 ≤ x ∧ x ≤ w ∧ y < 2 * r + 2 ∧ colour a x y = false := by
    rintro x y ⟨x₀, _, hv, _⟩
    exact hv
  have hno_top : ∀ x, ¬ Atrue x (2 * r + 1) := by
    rintro x ⟨x₀, hacc⟩
    exact hnarm ⟨x₀, x, Or.inl hacc⟩
  have hno_bot : ∀ x, ¬ Afalse x 0 := by
    rintro x ⟨x₀, hacc⟩
    exact hnarm ⟨x₀, x, Or.inr hacc⟩
  have hinS_bot : ∀ x, inS x 0 = true := by
    intro x
    simp only [inS, decide_eq_true_eq]
    exact Or.inl ⟨Nat.zero_le r, hno_bot x⟩
  have hinS_top : ∀ x, inS x (2 * r + 1) = false := by
    intro x
    simp only [inS, decide_eq_false_iff_not]
    rintro (⟨hle, _⟩ | ⟨_, ht⟩)
    · omega
    · exact hno_top x ht
  have hinS_side : ∀ x y, (x = 0 ∨ w < x) → inS x y = decide (y ≤ r) := by
    intro x y hx
    have hnt : ¬ Atrue x y := fun h => by have := hAtrue_prop x y h; omega
    have hnf : ¬ Afalse x y := fun h => by have := hAfalse_prop x y h; omega
    by_cases hy : y ≤ r
    · simp [inS, hy, hnf]
    · simp [inS, hy, hnt]
  have hboundary_colour : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      x₁ ≤ w + 1 → x₂ ≤ w + 1 → y₁ < 2 * r + 2 → y₂ < 2 * r + 2 →
      adjacent (x₁, y₁) (x₂, y₂) →
      inS x₁ y₁ = true → inS x₂ y₂ = false →
      colour a x₁ y₁ = true ∧ colour a x₂ y₂ = false := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ hadj hS1 hS2
    simp only [inS, decide_eq_true_eq] at hS1
    simp only [inS, decide_eq_false_iff_not] at hS2
    have hS2' : (y₂ ≤ r → Afalse x₂ y₂) ∧ (r + 1 ≤ y₂ → ¬ Atrue x₂ y₂) := by
      constructor
      · intro h; by_contra hnf; exact hS2 (Or.inl ⟨h, hnf⟩)
      · intro h ht; exact hS2 (Or.inr ⟨h, ht⟩)
    rcases hS1 with ⟨hy1, hnf1⟩ | ⟨hy1, ht1⟩
    · by_cases hy2 : y₂ ≤ r
      · have hf2 : Afalse x₂ y₂ := hS2'.1 hy2
        have hc2 : colour a x₂ y₂ = false := (hAfalse_prop x₂ y₂ hf2).2.2.2
        have hc1 : colour a x₁ y₁ = true := by
          by_cases h1 : 1 ≤ x₁ ∧ x₁ ≤ w
          · cases hcol : colour a x₁ y₁
            · exfalso
              obtain ⟨x₀, hacc⟩ := hf2
              have hadj' : adjacent (x₂, y₂) (x₁, y₁) := by
                rcases hadj with h | h | h | h <;> simp_all [adjacent]
              exact hnf1 ⟨x₀, accessible_step hacc ⟨h1.1, h1.2, hy₁, hcol⟩ hadj'⟩
            · rfl
          · rw [colour_side a (by omega)]
            simp [hy1]
        exact ⟨hc1, hc2⟩
      · have hy2' : r + 1 ≤ y₂ := by omega
        have hnt2 : ¬ Atrue x₂ y₂ := hS2'.2 hy2'
        have hy1eq : y₁ = r := by rcases hadj with h | h | h | h <;> simp at h <;> omega
        have hy2eq : y₂ = r + 1 := by rcases hadj with h | h | h | h <;> simp at h <;> omega
        have hc1 : colour a x₁ y₁ = true := by
          by_cases h1 : 1 ≤ x₁ ∧ x₁ ≤ w
          · cases hcol : colour a x₁ y₁
            · exfalso
              have hr1 : accessible a false (x₁, r) (x₁, y₁) := by
                have hpair : (x₁, r) = (x₁, y₁) := Prod.ext rfl hy1eq.symm
                rw [hpair]
                exact accessible_refl ⟨h1.1, h1.2, hy₁, hcol⟩
              exact hnf1 ⟨x₁, hr1⟩
            · rfl
          · rw [colour_side a (by omega)]
            simp [hy1]
        have hc2 : colour a x₂ y₂ = false := by
          by_cases h2 : 1 ≤ x₂ ∧ x₂ ≤ w
          · cases hcol : colour a x₂ y₂
            · rfl
            · exfalso
              have hr2 : accessible a true (x₂, r + 1) (x₂, y₂) := by
                have hpair : (x₂, r + 1) = (x₂, y₂) := Prod.ext rfl hy2eq.symm
                rw [hpair]
                exact accessible_refl ⟨h2.1, h2.2, hy₂, hcol⟩
              exact hnt2 ⟨x₂, hr2⟩
          · rw [colour_side a (by omega)]
            simp [hy2]
        exact ⟨hc1, hc2⟩
    · have hc1 : colour a x₁ y₁ = true := (hAtrue_prop x₁ y₁ ht1).2.2.2
      by_cases hy2 : y₂ ≤ r
      · have hf2 : Afalse x₂ y₂ := hS2'.1 hy2
        exact ⟨hc1, (hAfalse_prop x₂ y₂ hf2).2.2.2⟩
      · have hy2' : r + 1 ≤ y₂ := by omega
        have hnt2 : ¬ Atrue x₂ y₂ := hS2'.2 hy2'
        have hc2 : colour a x₂ y₂ = false := by
          by_cases h2 : 1 ≤ x₂ ∧ x₂ ≤ w
          · cases hcol : colour a x₂ y₂
            · rfl
            · exfalso
              obtain ⟨x₀, hacc⟩ := ht1
              exact hnt2 ⟨x₀, accessible_step hacc ⟨h2.1, h2.2, hy₂, hcol⟩ hadj⟩
          · rw [colour_side a (by omega)]
            simp [hy2]
        exact ⟨hc1, hc2⟩
  have hboundary_ne : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      x₁ ≤ w + 1 → x₂ ≤ w + 1 → y₁ < 2 * r + 2 → y₂ < 2 * r + 2 →
      adjacent (x₁, y₁) (x₂, y₂) →
      inS x₁ y₁ ≠ inS x₂ y₂ →
      colour a x₁ y₁ ≠ colour a x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₂ hy₁ hy₂ hadj hne
    cases h1 : inS x₁ y₁ <;> cases h2 : inS x₂ y₂
    · exact (hne (h1.trans h2.symm)).elim
    · have hadj' : adjacent (x₂, y₂) (x₁, y₁) := by
        rcases hadj with h | h | h | h <;> simp_all [adjacent]
      have ⟨hc2, hc1⟩ := hboundary_colour hx₂ hx₁ hy₂ hy₁ hadj' h2 h1
      rw [hc1, hc2]; decide
    · have ⟨hc1, hc2⟩ := hboundary_colour hx₁ hx₂ hy₁ hy₂ hadj h1 h2
      rw [hc1, hc2]; decide
    · exact (hne (h1.trans h2.symm)).elim
  let V := Fin (w + 3) × Fin (2 * r + 1)
  let dirAdj : V → V → Prop := fun u v =>
    (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val ∧ inS u.1.val u.2.val ≠ inS u.1.val (u.2.val + 1)) ∨
    (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1 ∧ 0 < u.1.val ∧ u.1.val < w + 2 ∧
      inS (u.1.val - 1) (u.2.val + 1) ≠ inS u.1.val (u.2.val + 1))
  let G : SimpleGraph V :=
    { Adj := fun u v => dirAdj u v ∨ dirAdj v u
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with (⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) | (⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) <;> omega⟩ }
  let emb : V → Vertex := fun v => (v.1.val, v.2.val + 1)
  have hG_to_pos : ∀ {u v : V}, G.Adj u v →
      positiveEdge a (emb u) (emb v) ∨ positiveEdge a (emb v) (emb u) := by
    have hdir : ∀ {u v : V}, dirAdj u v → positiveEdge a (emb u) (emb v) := by
      intro u v h
      have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
      rcases h with ⟨hx, hy, hne⟩ | ⟨hx, hy, hpos, hlt, hne⟩
      · left
        have hcol := hboundary_ne (x₁ := u.1.val) (y₁ := u.2.val) (x₂ := u.1.val) (y₂ := u.2.val + 1)
          (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) hne
        refine ⟨by simp [emb, hx, hy], by simp [emb]; omega, by simp [emb], by simp [emb]; omega, ?_⟩
        simpa [emb] using hcol
      · right
        have hcol := hboundary_ne (x₁ := u.1.val - 1) (y₁ := u.2.val + 1) (x₂ := u.1.val) (y₂ := u.2.val + 1)
          (by omega) (by omega) (by omega) (by omega) (Or.inl (by simp; omega)) hne
        refine ⟨by simp [emb, hx, hy], by dsimp [emb]; omega, by dsimp [emb]; omega, by dsimp [emb]; omega, by dsimp [emb]; omega, ?_⟩
        simpa [emb] using hcol
    intro u v h
    rcases h with h | h
    · exact Or.inl (hdir h)
    · exact Or.inr (hdir h)
  let vStart : V := (⟨0, by omega⟩, ⟨r, by omega⟩)
  let vGoal : V := (⟨w + 2, by omega⟩, ⟨r, by omega⟩)
  have hdeg_left : ∀ y : Fin (2 * r + 1),
      (G.neighborFinset (⟨0, by omega⟩, y)).card = if y.val = r then 1 else 0 := by
    intro y
    have hside : inS 0 y.val ≠ inS 0 (y.val + 1) ↔ y.val = r := by
      rw [hinS_side 0 y.val (Or.inl rfl), hinS_side 0 (y.val + 1) (Or.inl rfl)]
      by_cases hy : y.val = r
      · rw [hy]; simp
      · by_cases hlt : y.val < r
        · have h1 : y.val ≤ r := by omega
          have h2 : y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
        · have h1 : ¬ y.val ≤ r := by omega
          have h2 : ¬ y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
    by_cases hy : y.val = r
    · rw [if_pos hy]
      have hset : G.neighborFinset (⟨0, by omega⟩, y) = {(⟨1, by omega⟩, y)} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, G, dirAdj]
        constructor
        · rintro ((⟨hx, hy', _⟩ | ⟨_, _, hpos, _, _⟩) | (⟨hx, _, _⟩ | ⟨_, _, hpos, _, _⟩))
          · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · omega
          · omega
          · omega
        · rintro rfl
          left; left
          exact ⟨rfl, rfl, hside.mpr hy⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hy]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [SimpleGraph.mem_neighborFinset, G, dirAdj] at hv
      rcases hv with (⟨_, _, hne⟩ | ⟨_, _, hpos, _, _⟩) | (⟨hx, _, _⟩ | ⟨_, _, hpos, _, _⟩)
      · exact hy (hside.mp hne)
      · omega
      · omega
      · omega
  have hdeg_right : ∀ y : Fin (2 * r + 1),
      (G.neighborFinset (⟨w + 2, by omega⟩, y)).card = if y.val = r then 1 else 0 := by
    intro y
    have hside : inS (w + 1) y.val ≠ inS (w + 1) (y.val + 1) ↔ y.val = r := by
      rw [hinS_side (w + 1) y.val (Or.inr (by omega)), hinS_side (w + 1) (y.val + 1) (Or.inr (by omega))]
      by_cases hy : y.val = r
      · rw [hy]; simp
      · by_cases hlt : y.val < r
        · have h1 : y.val ≤ r := by omega
          have h2 : y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
        · have h1 : ¬ y.val ≤ r := by omega
          have h2 : ¬ y.val + 1 ≤ r := by omega
          simp [h1, h2, hy]
    by_cases hy : y.val = r
    · rw [if_pos hy]
      have hset : G.neighborFinset (⟨w + 2, by omega⟩, y) = {(⟨w + 1, by omega⟩, y)} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, G, dirAdj]
        constructor
        · rintro ((⟨hx, _, _⟩ | ⟨_, _, _, hlt, _⟩) | (⟨hx, hy', _⟩ | ⟨_, _, _, hlt, _⟩))
          · have := v.1.isLt; omega
          · omega
          · exact Prod.ext (Fin.ext (by simp only at hx ⊢; omega))
              (Fin.ext (by simp only at hy' ⊢; omega))
          · omega
        · rintro rfl
          right; left
          exact ⟨rfl, rfl, hside.mpr hy⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hy]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      simp only [SimpleGraph.mem_neighborFinset, G, dirAdj] at hv
      have := v.1.isLt
      rcases hv with (⟨hx, _, _⟩ | ⟨_, _, _, hlt, _⟩) | (⟨hx, hy', hne⟩ | ⟨_, _, _, hlt, _⟩)
      · omega
      · omega
      · have hvx : v.1.val = w + 1 := by omega
        have hvy : v.2.val = y.val := by omega
        rw [hvx, hvy] at hne
        exact hy (hside.mp hne)
      · omega
  have hdeg_int : ∀ (x : Fin (w + 3)) (y : Fin (2 * r + 1)),
      0 < x.val → x.val < w + 2 → Even (G.neighborFinset (x, y)).card := by
    intro x y hx0 hxw
    let sL : Finset V := if inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
      then {(⟨x.val - 1, by omega⟩, y)} else ∅
    let sR : Finset V := if inS x.val y.val ≠ inS x.val (y.val + 1)
      then {(⟨x.val + 1, by omega⟩, y)} else ∅
    let sD : Finset V := if h : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
      then {(x, ⟨y.val - 1, by omega⟩)} else ∅
    let sU : Finset V := if h : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
      then {(x, ⟨y.val + 1, h.1⟩)} else ∅
    have hunion : G.neighborFinset (x, y) = sL ∪ sR ∪ sD ∪ sU := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, G, dirAdj]
      constructor
      · rintro ((⟨hx, hy, hne⟩ | ⟨hx, hy, _, _, hne⟩) | (⟨hx, hy, hne⟩ | ⟨hx, hy, _, _, hne⟩))
        · left; left; right
          simp only [sR, if_pos hne, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · right
          have hcond : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) :=
            ⟨by omega, hne⟩
          simp only [sU, dif_pos hcond, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · left; left; left
          have hvx : v.1.val = x.val - 1 := by omega
          have hvy : v.2.val = y.val := by omega
          rw [hvx, hvy] at hne
          simp only [sL, if_pos hne, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · left; right
          have hvx : v.1.val = x.val := by omega
          have hvy : v.2.val + 1 = y.val := by omega
          rw [hvx, hvy] at hne
          have hcond : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val := ⟨by omega, hne⟩
          simp only [sD, dif_pos hcond, Finset.mem_singleton]
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by dsimp; omega))
      · rintro (((h | h) | h) | h)
        · by_cases hc : inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
          · simp only [sL, if_pos hc, Finset.mem_singleton] at h
            subst h; right; left; exact ⟨by dsimp; omega, rfl, hc⟩
          · simp [sL, if_neg hc] at h
        · by_cases hc : inS x.val y.val ≠ inS x.val (y.val + 1)
          · simp only [sR, if_pos hc, Finset.mem_singleton] at h
            subst h; left; left; exact ⟨rfl, rfl, hc⟩
          · simp [sR, if_neg hc] at h
        · by_cases hc : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
          · simp only [sD, dif_pos hc, Finset.mem_singleton] at h
            subst h; right; right
            refine ⟨rfl, by dsimp; omega, hx0, hxw, ?_⟩
            simpa [show y.val - 1 + 1 = y.val by omega] using hc.2
          · simp [sD, dif_neg hc] at h
        · by_cases hc : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
          · simp only [sU, dif_pos hc, Finset.mem_singleton] at h
            subst h; left; right
            exact ⟨rfl, rfl, hx0, hxw, hc.2⟩
          · simp [sU, dif_neg hc] at h
    have hsL_sub : ∀ v ∈ sL, v.1.val = x.val - 1 := by
      intro v hv; dsimp only [sL] at hv
      by_cases h : inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1)
      · rw [if_pos h, Finset.mem_singleton] at hv; subst hv; rfl
      · rw [if_neg h] at hv; simp at hv
    have hsR_sub : ∀ v ∈ sR, v.1.val = x.val + 1 := by
      intro v hv; dsimp only [sR] at hv
      by_cases h : inS x.val y.val ≠ inS x.val (y.val + 1)
      · rw [if_pos h, Finset.mem_singleton] at hv; subst hv; rfl
      · rw [if_neg h] at hv; simp at hv
    have hsD_sub : ∀ v ∈ sD, v.1.val = x.val ∧ v.2.val = y.val - 1 := by
      intro v hv; dsimp only [sD] at hv
      by_cases h : 0 < y.val ∧ inS (x.val - 1) y.val ≠ inS x.val y.val
      · rw [dif_pos h, Finset.mem_singleton] at hv; subst hv; exact ⟨rfl, rfl⟩
      · rw [dif_neg h] at hv; simp at hv
    have hsU_sub : ∀ v ∈ sU, v.1.val = x.val ∧ v.2.val = y.val + 1 := by
      intro v hv; dsimp only [sU] at hv
      by_cases h : y.val + 1 < 2 * r + 1 ∧ inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
      · rw [dif_pos h, Finset.mem_singleton] at hv; subst hv; exact ⟨rfl, rfl⟩
      · rw [dif_neg h] at hv; simp at hv
    have hd1 : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := hsL_sub v h1; have := hsR_sub v h2; omega
    have hd2 : Disjoint (sL ∪ sR) sD := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hD := (hsD_sub v h2).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := hsL_sub v h1; omega
      · have := hsR_sub v h1; omega
    have hd3 : Disjoint (sL ∪ sR ∪ sD) sU := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have ⟨hUx, hUy⟩ := hsU_sub v h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · have := hsL_sub v h1; omega
        · have := hsR_sub v h1; omega
      · have ⟨_, hDy⟩ := hsD_sub v h1; omega
    rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
    have hcL : sL.card = if inS (x.val - 1) y.val ≠ inS (x.val - 1) (y.val + 1) then 1 else 0 := by
      dsimp only [sL]; split_ifs <;> simp
    have hcR : sR.card = if inS x.val y.val ≠ inS x.val (y.val + 1) then 1 else 0 := by
      dsimp only [sR]; split_ifs <;> simp
    have hcD : sD.card = if inS (x.val - 1) y.val ≠ inS x.val y.val then 1 else 0 := by
      dsimp only [sD]
      by_cases hy0 : 0 < y.val
      · by_cases hne : inS (x.val - 1) y.val ≠ inS x.val y.val
        · simp [hy0, hne]
        · simp [hy0, hne]
      · have hyz : y.val = 0 := by omega
        have heq : inS (x.val - 1) y.val = inS x.val y.val := by
          rw [hyz, hinS_bot, hinS_bot]
        simp [hy0, heq]
    have hcU : sU.card = if inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) then 1 else 0 := by
      dsimp only [sU]
      by_cases hy1 : y.val + 1 < 2 * r + 1
      · by_cases hne : inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1)
        · simp [hy1, hne]
        · simp [hy1, hne]
      · have hyt : y.val + 1 = 2 * r + 1 := by omega
        have heq : inS (x.val - 1) (y.val + 1) = inS x.val (y.val + 1) := by
          rw [hyt, hinS_top, hinS_top]
        simp [hy1, heq]
    rw [hcL, hcR, hcD, hcU]
    have h4 := four_bool_xor_even (inS (x.val - 1) y.val) (inS x.val y.val)
      (inS x.val (y.val + 1)) (inS (x.val - 1) (y.val + 1))
    have hswap : (if inS (x.val - 1) (y.val + 1) ≠ inS x.val (y.val + 1) then 1 else 0) =
        (if inS x.val (y.val + 1) ≠ inS (x.val - 1) (y.val + 1) then 1 else 0) := by
      cases inS (x.val - 1) (y.val + 1) <;> cases inS x.val (y.val + 1) <;> decide
    rw [hswap]
    exact h4
  -- Handshaking lemma on the connected component of vStart in G
  have hreach : G.Reachable vStart vGoal := by
    refine reachable_of_unique_odd_deg G vStart vGoal ?_ ?_
    · simpa [vStart] using hdeg_left ⟨r, by omega⟩
    · rintro ⟨x, y⟩ hvne hvgne
      by_cases hx0 : x.val = 0
      · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx0
        have hyne : y.val ≠ r := fun hyr => hvne (Prod.ext hx' (Fin.ext hyr))
        rw [hx', hdeg_left y, if_neg hyne]
        exact ⟨0, rfl⟩
      · by_cases hxw : x.val = w + 2
        · have hx' : x = ⟨w + 2, by omega⟩ := Fin.ext hxw
          have hyne : y.val ≠ r := fun hyr => hvgne (Prod.ext hx' (Fin.ext hyr))
          rw [hx', hdeg_right y, if_neg hyne]
          exact ⟨0, rfl⟩
        · exact hdeg_int x y (by omega) (by have := x.isLt; omega)
  -- Convert G.Reachable vStart vGoal to crossing a
  obtain ⟨walk⟩ := hreach
  have hwalk : ∀ {u v : V}, G.Walk u v →
      Relation.ReflTransGen (fun p q => positiveEdge a p q ∨ positiveEdge a q p) (emb u) (emb v) := by
    intro u v p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head (hG_to_pos hadj) ih
  exact hwalk walk
