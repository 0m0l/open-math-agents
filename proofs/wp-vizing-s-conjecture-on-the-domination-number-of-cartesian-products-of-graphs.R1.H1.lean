import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1

namespace OMA.P_vizing_R1_H1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs
open OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1
open SimpleGraph

private lemma exists_nonadj_of_dom_ge_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : 2 ≤ dominationNumber G) (v : V) : ∃ u : V, u ≠ v ∧ ¬ G.Adj v u := by
  by_contra h
  push Not at h
  have hdom : IsDominatingSet G (({v} : Finset V) : Set V) := by
    intro u
    by_cases huv : u = v
    · exact Or.inl (by simp [huv])
    · exact Or.inr ⟨v, by simp, (h u huv).symm⟩
  have hle := le_card G {v} hdom
  simp at hle
  omega

private lemma exists_bipartite_nonedge_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : 2 ≤ dominationNumber G) :
    ∃ P : V → Prop,
      (∀ v : V, P v → ∃ u : V, ¬ P u ∧ u ≠ v ∧ ¬ G.Adj v u) ∧
      (∀ v : V, ¬ P v → ∃ u : V, P u ∧ u ≠ v ∧ ¬ G.Adj v u) := by
  classical
  let IsValid (R : Finset (Sym2 V)) : Prop :=
    (∀ e ∈ R, ¬ e.IsDiag ∧ ∀ x y, e = s(x, y) → ¬ G.Adj x y) ∧
    (∀ v : V, ∃ e ∈ R, v ∈ e)
  have hex : ∃ R : Finset (Sym2 V), IsValid R := by
    let R0 : Finset (Sym2 V) :=
      Finset.univ.filter (fun e : Sym2 V => ¬ e.IsDiag ∧ ∀ x y, e = s(x, y) → ¬ G.Adj x y)
    refine ⟨R0, ?_, ?_⟩
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro v
      obtain ⟨u, huv, hna⟩ := exists_nonadj_of_dom_ge_two G hG v
      refine ⟨s(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · simp [huv.symm]
      · intro x y hxy
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hna
        · exact fun hadj => hna hadj.symm
  let validSets : Finset (Finset (Sym2 V)) := Finset.univ.filter IsValid
  have hne : validSets.Nonempty := by
    obtain ⟨R, hR⟩ := hex
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩
  obtain ⟨R, hRmem, hRmin⟩ := Finset.exists_min_image validSets Finset.card hne
  have hRvalid : IsValid R := (Finset.mem_filter.mp hRmem).2
  have hRdeg : ∀ x y : V, s(x, y) ∈ R →
      (R.filter (fun e => x ∈ e)).card = 1 ∨ (R.filter (fun e => y ∈ e)).card = 1 := by
    intro x y hxy
    by_contra hboth
    push Not at hboth
    have hx_ge : 2 ≤ (R.filter (fun e => x ∈ e)).card := by
      have hpos : 0 < (R.filter (fun e => x ∈ e)).card :=
        Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨hxy, by simp⟩⟩
      omega
    have hy_ge : 2 ≤ (R.filter (fun e => y ∈ e)).card := by
      have hpos : 0 < (R.filter (fun e => y ∈ e)).card :=
        Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨hxy, by simp⟩⟩
      omega
    have hR'valid : IsValid (R.erase s(x, y)) := by
      refine ⟨fun e he => hRvalid.1 e (Finset.mem_of_mem_erase he), fun v => ?_⟩
      by_cases hvx : v = x
      · subst hvx
        have hgt : 1 < (R.filter (fun e => v ∈ e)).card := by omega
        obtain ⟨e1, he1, e2, he2, hne12⟩ := Finset.one_lt_card.mp hgt
        by_cases h1 : e1 = s(v, y)
        · refine ⟨e2, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp he2).1⟩,
            (Finset.mem_filter.mp he2).2⟩
          intro h2; exact hne12 (h1.trans h2.symm)
        · exact ⟨e1, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp he1).1⟩,
            (Finset.mem_filter.mp he1).2⟩
      · by_cases hvy : v = y
        · subst hvy
          have hgt : 1 < (R.filter (fun e => v ∈ e)).card := by omega
          obtain ⟨e1, he1, e2, he2, hne12⟩ := Finset.one_lt_card.mp hgt
          by_cases h1 : e1 = s(x, v)
          · refine ⟨e2, Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp he2).1⟩,
              (Finset.mem_filter.mp he2).2⟩
            intro h2; exact hne12 (h1.trans h2.symm)
          · exact ⟨e1, Finset.mem_erase.mpr ⟨h1, (Finset.mem_filter.mp he1).1⟩,
              (Finset.mem_filter.mp he1).2⟩
        · obtain ⟨e, heR, hve⟩ := hRvalid.2 v
          refine ⟨e, Finset.mem_erase.mpr ⟨?_, heR⟩, hve⟩
          intro hEq
          rw [hEq, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl <;> contradiction
    have hmem' : R.erase s(x, y) ∈ validSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'valid⟩
    have hle := hRmin _ hmem'
    have hlt := Finset.card_erase_lt_of_mem hxy
    omega
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let deg (v : V) : ℕ := (R.filter (fun e => v ∈ e)).card
  let P (v : V) : Prop :=
    2 ≤ deg v ∨ (deg v = 1 ∧ ∃ u : V, s(v, u) ∈ R ∧ deg u = 1 ∧ (idx v).val < (idx u).val)
  have hdeg_pos : ∀ v : V, 1 ≤ deg v := by
    intro v
    obtain ⟨e, heR, hve⟩ := hRvalid.2 v
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, hve⟩⟩
  have hdeg1_uniq : ∀ v u1 u2 : V, deg v = 1 → s(v, u1) ∈ R → s(v, u2) ∈ R → u1 = u2 := by
    intro v u1 u2 hd h1 h2
    have hcard : (R.filter (fun e => v ∈ e)).card = 1 := hd
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard
    have hm1 : s(v, u1) ∈ ({e0} : Finset (Sym2 V)) := by
      rw [← he0]; exact Finset.mem_filter.mpr ⟨h1, by simp⟩
    have hm2 : s(v, u2) ∈ ({e0} : Finset (Sym2 V)) := by
      rw [← he0]; exact Finset.mem_filter.mpr ⟨h2, by simp⟩
    have heq : s(v, u1) = s(v, u2) := by
      rw [Finset.mem_singleton.mp hm1, Finset.mem_singleton.mp hm2]
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨hvu2, hvu1⟩
    · exact h
    · exact hvu1.trans hvu2
  have hedge_cross : ∀ x y : V, s(x, y) ∈ R → (P x ↔ ¬ P y) := by
    intro x y hxy
    have hxy_valid := hRvalid.1 _ hxy
    have hne_xy : x ≠ y := by
      intro h; subst h; exact hxy_valid.1 (by simp)
    have hidx_ne : (idx x).val ≠ (idx y).val := fun h =>
      hne_xy (idx.injective (Fin.ext h))
    have hyx : s(y, x) ∈ R := by rwa [Sym2.eq_swap]
    rcases hRdeg x y hxy with hx1 | hy1
    · by_cases hy2 : 2 ≤ deg y
      · have hPy : P y := Or.inl hy2
        have hnPx : ¬ P x := by
          rintro (hx2 | ⟨_, u, hxu, hu1, _⟩)
          · change 2 ≤ (R.filter (fun e => x ∈ e)).card at hx2; omega
          · have huy : u = y := hdeg1_uniq x u y hx1 hxu hxy
            subst huy
            change 2 ≤ (R.filter (fun e => u ∈ e)).card at hy2
            change (R.filter (fun e => u ∈ e)).card = 1 at hu1
            omega
        exact ⟨fun h => (hnPx h).elim, fun h => (h hPy).elim⟩
      · have hy1' : deg y = 1 := by have := hdeg_pos y; omega
        have hPx_iff : P x ↔ (idx x).val < (idx y).val := by
          constructor
          · rintro (hx2 | ⟨_, u, hxu, _, hlt⟩)
            · change 2 ≤ (R.filter (fun e => x ∈ e)).card at hx2; omega
            · have huy : u = y := hdeg1_uniq x u y hx1 hxu hxy
              rwa [← huy]
          · intro hlt
            exact Or.inr ⟨hx1, y, hxy, hy1', hlt⟩
        have hPy_iff : P y ↔ (idx y).val < (idx x).val := by
          constructor
          · rintro (hy2' | ⟨_, u, hyu, _, hlt⟩)
            · omega
            · have hux : u = x := hdeg1_uniq y u x hy1' hyu hyx
              rwa [← hux]
          · intro hlt
            exact Or.inr ⟨hy1', x, hyx, hx1, hlt⟩
        rw [hPx_iff, hPy_iff]
        omega
    · by_cases hx2 : 2 ≤ deg x
      · have hPx : P x := Or.inl hx2
        have hnPy : ¬ P y := by
          rintro (hy2 | ⟨_, u, hyu, hu1, _⟩)
          · change 2 ≤ (R.filter (fun e => y ∈ e)).card at hy2; omega
          · have hux : u = x := hdeg1_uniq y u x hy1 hyu hyx
            subst hux
            change 2 ≤ (R.filter (fun e => u ∈ e)).card at hx2
            change (R.filter (fun e => u ∈ e)).card = 1 at hu1
            omega
        exact ⟨fun _ => hnPy, fun _ => hPx⟩
      · have hx1' : deg x = 1 := by have := hdeg_pos x; omega
        have hPx_iff : P x ↔ (idx x).val < (idx y).val := by
          constructor
          · rintro (hx2' | ⟨_, u, hxu, _, hlt⟩)
            · omega
            · have huy : u = y := hdeg1_uniq x u y hx1' hxu hxy
              rwa [← huy]
          · intro hlt
            exact Or.inr ⟨hx1', y, hxy, hy1, hlt⟩
        have hPy_iff : P y ↔ (idx y).val < (idx x).val := by
          constructor
          · rintro (hy2' | ⟨_, u, hyu, _, hlt⟩)
            · change 2 ≤ (R.filter (fun e => y ∈ e)).card at hy2'; omega
            · have hux : u = x := hdeg1_uniq y u x hy1 hyu hyx
              rwa [← hux]
          · intro hlt
            exact Or.inr ⟨hy1, x, hyx, hx1', hlt⟩
        rw [hPx_iff, hPy_iff]
        omega
  have hex_edge : ∀ v : V, ∃ u : V, s(v, u) ∈ R := by
    intro v
    obtain ⟨e, heR, hve⟩ := hRvalid.2 v
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨u, heR⟩
  refine ⟨P, ?_, ?_⟩
  · intro v hPv
    obtain ⟨u, hvu⟩ := hex_edge v
    have hvalid := hRvalid.1 _ hvu
    have hne : u ≠ v := fun h => by subst h; exact hvalid.1 (by simp)
    exact ⟨u, (hedge_cross v u hvu).mp hPv, hne, hvalid.2 v u rfl⟩
  · intro v hnPv
    obtain ⟨u, hvu⟩ := hex_edge v
    have hvalid := hRvalid.1 _ hvu
    have hne : u ≠ v := fun h => by subst h; exact hvalid.1 (by simp)
    have hPu : P u := by
      by_contra hnPu
      exact hnPv ((hedge_cross v u hvu).mpr hnPu)
    exact ⟨u, hPu, hne, hvalid.2 v u rfl⟩

private lemma two_mul_le_box_of_left_ge_two {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : 2 ≤ dominationNumber G) :
    2 * dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  have hVne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    have h0 := eq_zero_of_isEmpty G
    omega
  obtain ⟨P, hP1, hP2⟩ := exists_bipartite_nonedge_cover G hG
  have hC1_ne : ∃ v : V, P v := by
    obtain ⟨v0⟩ := hVne
    by_cases h : P v0
    · exact ⟨v0, h⟩
    · obtain ⟨u, hu, _, _⟩ := hP2 v0 h
      exact ⟨u, hu⟩
  have hC2_ne : ∃ v : V, ¬ P v := by
    obtain ⟨v0⟩ := hVne
    by_cases h : P v0
    · obtain ⟨u, hu, _, _⟩ := hP1 v0 h
      exact ⟨u, hu⟩
    · exact ⟨v0, h⟩
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  let d1 (w : W) : ℕ := (D.filter (fun p => P p.1 ∧ p.2 = w)).card
  let d2 (w : W) : ℕ := (D.filter (fun p => ¬ P p.1 ∧ p.2 = w)).card
  let A1 : Finset W := Finset.univ.filter (fun w => 1 ≤ d1 w ∨ 2 ≤ d2 w)
  let A2 : Finset W := Finset.univ.filter (fun w => 1 ≤ d2 w ∨ 2 ≤ d1 w)
  have hA1_dom : IsDominatingSet H (A1 : Set W) := by
    intro w
    by_cases hw : w ∈ A1
    · exact Or.inl hw
    · right
      have hnot : ¬ (1 ≤ d1 w ∨ 2 ≤ d2 w) := by
        simpa [A1] using hw
      have hd1 : d1 w = 0 := by omega
      have hd2 : d2 w ≤ 1 := by omega
      have hno1 : ∀ v : V, P v → (v, w) ∉ D := by
        intro v hPv hvD
        have hpos : 0 < d1 w :=
          Finset.card_pos.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨hvD, hPv, rfl⟩⟩
        omega
      have hex_v : ∃ v : V, P v ∧ (v, w) ∉ D ∧ ∀ s ∈ D, s.2 = w → ¬ G.Adj v s.1 := by
        by_cases hd20 : d2 w = 0
        · obtain ⟨v, hPv⟩ := hC1_ne
          refine ⟨v, hPv, hno1 v hPv, fun s hs hsw => ?_⟩
          by_cases hPs : P s.1
          · exact False.elim (hno1 s.1 hPs (by rwa [← hsw]))
          · have hpos : 0 < d2 w :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hPs, hsw⟩⟩
            omega
        · have hd21 : d2 w = 1 := by omega
          obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hd21
          have hs0_mem : s0 ∈ D.filter (fun p => ¬ P p.1 ∧ p.2 = w) := by
            rw [hs0]; simp
          have hs0_nP : ¬ P s0.1 := (Finset.mem_filter.mp hs0_mem).2.1
          obtain ⟨v, hPv, _, hna⟩ := hP2 s0.1 hs0_nP
          refine ⟨v, hPv, hno1 v hPv, fun s hs hsw => ?_⟩
          by_cases hPs : P s.1
          · exact False.elim (hno1 s.1 hPs (by rwa [← hsw]))
          · have hs_mem : s ∈ ({s0} : Finset (V × W)) := by
              rw [← hs0]; exact Finset.mem_filter.mpr ⟨hs, hPs, hsw⟩
            have hseq : s = s0 := Finset.mem_singleton.mp hs_mem
            rw [hseq]
            exact fun hadj => hna hadj.symm
      obtain ⟨v, hPv, hvD, hno_slice⟩ := hex_v
      rcases hD (v, w) with hv | ⟨s, hsD, hadj⟩
      · exact False.elim (hvD hv)
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hadjG, hsw⟩ | ⟨hadjH, hv1⟩
        · exact False.elim (hno_slice s hsD hsw.symm hadjG)
        · refine ⟨s.2, ?_, hadjH⟩
          simp only [Finset.mem_coe, A1, Finset.mem_filter, Finset.mem_univ, true_and]
          left
          exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsD, hv1 ▸ hPv, rfl⟩⟩
  have hA2_dom : IsDominatingSet H (A2 : Set W) := by
    intro w
    by_cases hw : w ∈ A2
    · exact Or.inl hw
    · right
      have hnot : ¬ (1 ≤ d2 w ∨ 2 ≤ d1 w) := by
        simpa [A2] using hw
      have hd2 : d2 w = 0 := by omega
      have hd1 : d1 w ≤ 1 := by omega
      have hno2 : ∀ v : V, ¬ P v → (v, w) ∉ D := by
        intro v hnPv hvD
        have hpos : 0 < d2 w :=
          Finset.card_pos.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨hvD, hnPv, rfl⟩⟩
        omega
      have hex_v : ∃ v : V, ¬ P v ∧ (v, w) ∉ D ∧ ∀ s ∈ D, s.2 = w → ¬ G.Adj v s.1 := by
        by_cases hd10 : d1 w = 0
        · obtain ⟨v, hnPv⟩ := hC2_ne
          refine ⟨v, hnPv, hno2 v hnPv, fun s hs hsw => ?_⟩
          by_cases hPs : P s.1
          · have hpos : 0 < d1 w :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hPs, hsw⟩⟩
            omega
          · exact False.elim (hno2 s.1 hPs (by rwa [← hsw]))
        · have hd11 : d1 w = 1 := by omega
          obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp hd11
          have hs0_mem : s0 ∈ D.filter (fun p => P p.1 ∧ p.2 = w) := by
            rw [hs0]; simp
          have hs0_P : P s0.1 := (Finset.mem_filter.mp hs0_mem).2.1
          obtain ⟨v, hnPv, _, hna⟩ := hP1 s0.1 hs0_P
          refine ⟨v, hnPv, hno2 v hnPv, fun s hs hsw => ?_⟩
          by_cases hPs : P s.1
          · have hs_mem : s ∈ ({s0} : Finset (V × W)) := by
              rw [← hs0]; exact Finset.mem_filter.mpr ⟨hs, hPs, hsw⟩
            have hseq : s = s0 := Finset.mem_singleton.mp hs_mem
            rw [hseq]
            exact fun hadj => hna hadj.symm
          · exact False.elim (hno2 s.1 hPs (by rwa [← hsw]))
      obtain ⟨v, hnPv, hvD, hno_slice⟩ := hex_v
      rcases hD (v, w) with hv | ⟨s, hsD, hadj⟩
      · exact False.elim (hvD hv)
      · rw [boxProd_adj] at hadj
        rcases hadj with ⟨hadjG, hsw⟩ | ⟨hadjH, hv1⟩
        · exact False.elim (hno_slice s hsD hsw.symm hadjG)
        · refine ⟨s.2, ?_, hadjH⟩
          simp only [Finset.mem_coe, A2, Finset.mem_filter, Finset.mem_univ, true_and]
          left
          exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsD, hv1 ▸ hnPv, rfl⟩⟩
  have hsum_A : A1.card + A2.card ≤ D.card := by
    have hcard_D : D.card = ∑ w : W, (d1 w + d2 w) := by
      have hfiber : ∀ w : W, d1 w + d2 w = (D.filter (fun p => p.2 = w)).card := by
        intro w
        have hdisj : Disjoint (D.filter (fun p => P p.1 ∧ p.2 = w))
            (D.filter (fun p => ¬ P p.1 ∧ p.2 = w)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2.1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      simp_rw [hfiber]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro w1 _ w2 _ hne
        change Disjoint (D.filter (fun p => p.2 = w1)) (D.filter (fun p => p.2 = w2))
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hcard_D]
    have hA1c : A1.card = ∑ w : W, if 1 ≤ d1 w ∨ 2 ≤ d2 w then 1 else 0 :=
      Finset.card_filter _ _
    have hA2c : A2.card = ∑ w : W, if 1 ≤ d2 w ∨ 2 ≤ d1 w then 1 else 0 :=
      Finset.card_filter _ _
    rw [hA1c, hA2c, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs <;> omega
  have h1 := le_card H A1 hA1_dom
  have h2 := le_card H A2 hA2_dom
  omega

private lemma box_dom_comm {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    dominationNumber (H □ G) ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  refine le_trans (le_card (H □ G) (D.image Prod.swap) ?_) (hDc ▸ Finset.card_image_le)
  intro ⟨w, v⟩
  rcases hD (v, w) with hv | ⟨⟨sv, sw⟩, hsD, hadj⟩
  · left
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨(v, w), hv, rfl⟩
  · right
    refine ⟨(sw, sv), ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨(sv, sw), hsD, rfl⟩
    · rw [boxProd_adj] at hadj ⊢
      rcases hadj with ⟨hG, hsw⟩ | ⟨hH, hsv⟩
      · exact Or.inr ⟨hG, hsw⟩
      · exact Or.inl ⟨hH, hsv⟩

end OMA.P_vizing_R1_H1

open OMA.P_vizing_R1_H1 in
theorem OMA.solution :
    OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1.H1 := by
  intro V W _ _ G H h
  rcases h with hG | hH
  · rw [hG]
    exact two_mul_le_box_of_left_ge_two G H (by omega)
  · rw [hH, mul_comm]
    exact le_trans (two_mul_le_box_of_left_ge_two H G (by omega)) (box_dom_comm G H)
