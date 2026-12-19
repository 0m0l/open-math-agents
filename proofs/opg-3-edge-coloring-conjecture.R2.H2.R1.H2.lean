import OMAReductions.R_opg_3_edge_coloring_conjecture_R2_H2_R1
import Mathlib

private lemma flow_triple_split {x y z : ℤ}
    (hx : 0 < |x| ∧ |x| < 4) (hy : 0 < |y| ∧ |y| < 4) (hz : 0 < |z| ∧ |z| < 4)
    (hsum : x + y + z = 0) :
    (|x| = 2 ∧ |y| ≠ 2 ∧ |z| ≠ 2) ∨
    (|x| ≠ 2 ∧ |y| = 2 ∧ |z| ≠ 2) ∨
    (|x| ≠ 2 ∧ |y| ≠ 2 ∧ |z| = 2) := by
  have hx0 : x ≠ 0 := abs_pos.mp hx.1
  have hx4 : -4 < x ∧ x < 4 := abs_lt.mp hx.2
  have hy0 : y ≠ 0 := abs_pos.mp hy.1
  have hy4 : -4 < y ∧ y < 4 := abs_lt.mp hy.2
  have hz0 : z ≠ 0 := abs_pos.mp hz.1
  have hz4 : -4 < z ∧ z < 4 := abs_lt.mp hz.2
  simp only [ne_eq, abs_eq (by norm_num : (0 : ℤ) ≤ 2)]
  omega

private lemma flow_triple_mod {x y z : ℤ}
    (hx : |x| = 2) (hy : 0 < |y| ∧ |y| < 4) (hy2 : |y| ≠ 2)
    (hz : 0 < |z| ∧ |z| < 4) (hz2 : |z| ≠ 2) (hsum : x + y + z = 0) :
    y % 4 = z % 4 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at hx
  rw [ne_eq, abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at hy2 hz2
  have hy0 : y ≠ 0 := abs_pos.mp hy.1
  have hy4 : -4 < y ∧ y < 4 := abs_lt.mp hy.2
  have hz0 : z ≠ 0 := abs_pos.mp hz.1
  have hz4 : -4 < z ∧ z < 4 := abs_lt.mp hz.2
  omega

private lemma flow_odd_neg_mod {w : ℤ} (hw : 0 < |w| ∧ |w| < 4) (hw2 : |w| ≠ 2) :
    decide ((-1 * w) % 4 = 1) ≠ decide ((1 * w) % 4 = 1) := by
  rw [ne_eq, abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at hw2
  have hw0 : w ≠ 0 := abs_pos.mp hw.1
  have hw4 : -4 < w ∧ w < 4 := abs_lt.mp hw.2
  have hcases : w = -3 ∨ w = -1 ∨ w = 1 ∨ w = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private lemma bool_other_false {a b : Bool} (hne : a ≠ b) (ha : ¬ a = false) : b = false := by
  cases a <;> cases b <;> trivial

private lemma bool_other_true {a b : Bool} (hne : a ≠ b) (ha : ¬ a = true) : b = true := by
  cases a <;> cases b <;> trivial

private lemma bip_two_reg_matching {V₀ V₁ O : Type*}
    [Fintype V₀] [Fintype V₁] [Fintype O] [DecidableEq V₀] [DecidableEq V₁]
    (ep₀ : O → V₀) (ep₁ : O → V₁)
    (h₀ : ∀ u : V₀, (Finset.univ.filter fun e => ep₀ e = u).card = 2)
    (h₁ : ∀ w : V₁, (Finset.univ.filter fun e => ep₁ e = w).card = 2) :
    ∃ (m : V₀ → V₁) (pick : V₀ → O),
      Function.Bijective m ∧ (∀ u, ep₀ (pick u) = u) ∧ (∀ u, ep₁ (pick u) = m u) := by
  classical
  let F₀ (u : V₀) : Finset O := Finset.univ.filter fun e => ep₀ e = u
  let F₁ (w : V₁) : Finset O := Finset.univ.filter fun e => ep₁ e = w
  have hbi₀ (S : Finset V₀) : (S.biUnion F₀).card = 2 * S.card := by
    rw [Finset.card_biUnion]
    · simp [F₀, h₀, mul_comm]
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hbi₁ (T : Finset V₁) : (T.biUnion F₁).card = 2 * T.card := by
    rw [Finset.card_biUnion]
    · simp [F₁, h₁, mul_comm]
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  let N (u : V₀) : Finset V₁ := (F₀ u).image ep₁
  have hHall (S : Finset V₀) : S.card ≤ (S.biUnion N).card := by
    have hsub : S.biUnion F₀ ⊆ (S.biUnion N).biUnion F₁ := by
      intro e he
      rw [Finset.mem_biUnion] at he ⊢
      obtain ⟨u, huS, heu⟩ := he
      refine ⟨ep₁ e, Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image_of_mem _ heu⟩, ?_⟩
      simp [F₁]
    have hle := Finset.card_le_card hsub
    rw [hbi₀, hbi₁] at hle
    omega
  obtain ⟨m, hm_inj, hm_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hcard_eq : Fintype.card V₀ = Fintype.card V₁ := by
    have h0' : (Finset.univ.biUnion F₀ : Finset O) = Finset.univ := by ext e; simp [F₀]
    have h1' : (Finset.univ.biUnion F₁ : Finset O) = Finset.univ := by ext e; simp [F₁]
    have hc0 := hbi₀ Finset.univ
    have hc1 := hbi₁ Finset.univ
    rw [h0'] at hc0
    rw [h1'] at hc1
    simp only [Finset.card_univ] at hc0 hc1
    omega
  have hm_bij : Function.Bijective m :=
    (Fintype.bijective_iff_injective_and_card m).mpr ⟨hm_inj, hcard_eq⟩
  have hpick_ex (u : V₀) : ∃ e : O, ep₀ e = u ∧ ep₁ e = m u := by
    obtain ⟨e, heF, hem⟩ := Finset.mem_image.mp (hm_mem u)
    exact ⟨e, (Finset.mem_filter.mp heF).2, hem⟩
  exact ⟨m, fun u => Classical.choose (hpick_ex u), hm_bij,
    fun u => (Classical.choose_spec (hpick_ex u)).1,
    fun u => (Classical.choose_spec (hpick_ex u)).2⟩

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R2_H2_R1.H2 := by
  intro V E _ _ _ src tgt hloop hdeg ⟨f, hnz, hcons⟩
  classical
  let Inc (v : V) : Finset E := Finset.univ.filter fun e => src e = v ∨ tgt e = v
  let inc (v : V) (e : E) : ℤ :=
    (if tgt e = v then (1 : ℤ) else 0) - (if src e = v then (1 : ℤ) else 0)
  let E_even : Finset E := Finset.univ.filter fun e => |f e| = 2
  let E_odd : Finset E := Finset.univ.filter fun e => |f e| ≠ 2
  have hInc_card (v : V) : (Inc v).card = 3 := by
    have hu : Inc v = (Finset.univ.filter fun e => src e = v) ∪
        (Finset.univ.filter fun e => tgt e = v) := by
      ext e; simp [Inc]
    rw [hu, Finset.card_union_of_disjoint]
    · exact hdeg v
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hloop e (h1.trans h2.symm)
  have hInc_sum (v : V) : ∑ e ∈ Inc v, inc v e * f e = 0 := by
    have hsub : ∑ e ∈ Inc v, inc v e * f e = ∑ e : E, inc v e * f e := by
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
      simp [inc, he.1, he.2]
    rw [hsub]
    have h1 : (∑ e : E, inc v e * f e) =
        (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e) -
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [inc]; split_ifs <;> ring
    linarith [hcons v]
  have hinc_pm {v : V} {e : E} (he : e ∈ Inc v) : inc v e = 1 ∨ inc v e = -1 := by
    simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with hs | ht
    · have ht : tgt e ≠ v := fun h => hloop e (hs.trans h.symm)
      exact Or.inr (by simp [inc, hs, ht])
    · have hs : src e ≠ v := fun h => hloop e (h.trans ht.symm)
      exact Or.inl (by simp [inc, hs, ht])
  have hw_abs {v : V} {e : E} (he : e ∈ Inc v) : |inc v e * f e| = |f e| := by
    rcases hinc_pm he with h | h <;> simp [h]
  have hinc_tgt (e : E) : inc (tgt e) e = 1 := by simp [inc, hloop e]
  have hinc_src (e : E) : inc (src e) e = -1 := by
    have h : tgt e ≠ src e := (hloop e).symm
    simp [inc, h]
  have hv_decomp (v : V) : ∃ a b c : E,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Inc v = {a, b, c} ∧ |f a| = 2 ∧ |f b| ≠ 2 ∧ |f c| ≠ 2 := by
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hIv⟩ := Finset.card_eq_three.mp (hInc_card v)
    have he₁ : e₁ ∈ Inc v := by simp [hIv]
    have he₂ : e₂ ∈ Inc v := by simp [hIv]
    have he₃ : e₃ ∈ Inc v := by simp [hIv]
    have hsum : inc v e₁ * f e₁ + inc v e₂ * f e₂ + inc v e₃ * f e₃ = 0 := by
      have hs := hInc_sum v
      rw [hIv] at hs
      simpa [h12, h13, h23, add_assoc] using hs
    have h1b : 0 < |inc v e₁ * f e₁| ∧ |inc v e₁ * f e₁| < 4 := by rw [hw_abs he₁]; exact hnz e₁
    have h2b : 0 < |inc v e₂ * f e₂| ∧ |inc v e₂ * f e₂| < 4 := by rw [hw_abs he₂]; exact hnz e₂
    have h3b : 0 < |inc v e₃ * f e₃| ∧ |inc v e₃ * f e₃| < 4 := by rw [hw_abs he₃]; exact hnz e₃
    have hsp := flow_triple_split h1b h2b h3b hsum
    rw [hw_abs he₁, hw_abs he₂, hw_abs he₃] at hsp
    rcases hsp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨e₁, e₂, e₃, h12, h13, h23, hIv, h1, h2, h3⟩
    · refine ⟨e₂, e₁, e₃, h12.symm, h23, h13, ?_, h2, h1, h3⟩
      rw [hIv]; ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · refine ⟨e₃, e₁, e₂, h13.symm, h23.symm, h12, ?_, h3, h1, h2⟩
      rw [hIv]; ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hv_even (v : V) : ∃ a : E, Inc v ∩ E_even = {a} := by
    obtain ⟨a, b, c, _, _, _, hIv, ha, hb, hc⟩ := hv_decomp v
    refine ⟨a, ?_⟩
    ext x
    simp only [Finset.mem_inter, hIv, Finset.mem_insert, Finset.mem_singleton, E_even,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | rfl, h2⟩
      · rfl
      · exact absurd h2 hb
      · exact absurd h2 hc
    · rintro rfl
      exact ⟨Or.inl rfl, ha⟩
  have hv_odd_card (v : V) : (Inc v ∩ E_odd).card = 2 := by
    obtain ⟨a, b, c, _, _, hbc, hIv, ha, hb, hc⟩ := hv_decomp v
    have hset : Inc v ∩ E_odd = {b, c} := by
      ext x
      simp only [Finset.mem_inter, hIv, Finset.mem_insert, Finset.mem_singleton, E_odd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · exact absurd ha h2
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
    rw [hset, Finset.card_pair hbc]
  have hv_mod (v : V) {e₁ e₂ : E} (h1 : e₁ ∈ Inc v ∩ E_odd) (h2 : e₂ ∈ Inc v ∩ E_odd) :
      (inc v e₁ * f e₁) % 4 = (inc v e₂ * f e₂) % 4 := by
    obtain ⟨a, b, c, hab, hac, hbc, hIv, ha, hb, hc⟩ := hv_decomp v
    have hset : Inc v ∩ E_odd = {b, c} := by
      ext x
      simp only [Finset.mem_inter, hIv, Finset.mem_insert, Finset.mem_singleton, E_odd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2'⟩
        · exact absurd ha h2'
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
    have haI : a ∈ Inc v := by simp [hIv]
    have hbI : b ∈ Inc v := by simp [hIv]
    have hcI : c ∈ Inc v := by simp [hIv]
    have hsum : inc v a * f a + inc v b * f b + inc v c * f c = 0 := by
      have hs := hInc_sum v
      rw [hIv] at hs
      simpa [hab, hac, hbc, add_assoc] using hs
    have hbc_mod : (inc v b * f b) % 4 = (inc v c * f c) % 4 :=
      flow_triple_mod ((hw_abs haI).trans ha)
        (by rw [hw_abs hbI]; exact hnz b) (by rw [hw_abs hbI]; exact hb)
        (by rw [hw_abs hcI]; exact hnz c) (by rw [hw_abs hcI]; exact hc) hsum
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [hbc_mod]
  obtain ⟨side, hside_def⟩ : ∃ s : V → Bool,
      s = fun v => decide (∃ e ∈ Inc v ∩ E_odd, (inc v e * f e) % 4 = 1) := ⟨_, rfl⟩
  have hside_eq {v : V} {e : E} (he : e ∈ Inc v ∩ E_odd) :
      side v = decide ((inc v e * f e) % 4 = 1) := by
    rw [congrFun hside_def v]
    simp only [decide_eq_decide]
    exact ⟨fun ⟨e', he', h1⟩ => (hv_mod v he he').trans h1, fun h1 => ⟨e, he, h1⟩⟩
  have hside_ne {e : E} (he : e ∈ E_odd) : side (src e) ≠ side (tgt e) := by
    have hs : e ∈ Inc (src e) ∩ E_odd :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, he⟩
    have ht : e ∈ Inc (tgt e) ∩ E_odd :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, he⟩
    rw [hside_eq hs, hside_eq ht, hinc_src, hinc_tgt]
    exact flow_odd_neg_mod (hnz e) (Finset.mem_filter.mp he).2
  let ep₀ (e : {e : E // e ∈ E_odd}) : {v : V // side v = false} :=
    if h : side (src e.1) = false then ⟨src e.1, h⟩
    else ⟨tgt e.1, bool_other_false (hside_ne e.2) h⟩
  let ep₁ (e : {e : E // e ∈ E_odd}) : {v : V // side v = true} :=
    if h : side (src e.1) = true then ⟨src e.1, h⟩
    else ⟨tgt e.1, bool_other_true (hside_ne e.2) h⟩
  have hep₀ (e : {e : E // e ∈ E_odd}) (u : {v : V // side v = false}) :
      ep₀ e = u ↔ e.1 ∈ Inc u.1 := by
    rw [Subtype.ext_iff]
    simp only [ep₀, Inc, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · refine ⟨fun hu => Or.inl hu, fun hu => hu.elim id fun ht => ?_⟩
      exfalso; exact hside_ne e.2 (h.trans (ht.symm ▸ u.2).symm)
    · refine ⟨fun hu => Or.inr hu, fun hu => hu.elim (fun hs => ?_) id⟩
      exfalso; exact h (hs.symm ▸ u.2)
  have hep₁ (e : {e : E // e ∈ E_odd}) (w : {v : V // side v = true}) :
      ep₁ e = w ↔ e.1 ∈ Inc w.1 := by
    rw [Subtype.ext_iff]
    simp only [ep₁, Inc, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · refine ⟨fun hw => Or.inl hw, fun hw => hw.elim id fun ht => ?_⟩
      exfalso; exact hside_ne e.2 (h.trans (ht.symm ▸ w.2).symm)
    · refine ⟨fun hw => Or.inr hw, fun hw => hw.elim (fun hs => ?_) id⟩
      exfalso; exact h (hs.symm ▸ w.2)
  have hF₀_card (u : {v : V // side v = false}) :
      (Finset.univ.filter fun e => ep₀ e = u).card = 2 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    have himg : (Finset.univ.filter fun e => ep₀ e = u).image Subtype.val =
        Inc u.1 ∩ E_odd := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨e, heu, rfl⟩
        exact ⟨(hep₀ e u).mp heu, e.2⟩
      · rintro ⟨hdI, hdO⟩
        exact ⟨⟨d, hdO⟩, (hep₀ ⟨d, hdO⟩ u).mpr hdI, rfl⟩
    rw [himg, hv_odd_card]
  have hF₁_card (w : {v : V // side v = true}) :
      (Finset.univ.filter fun e => ep₁ e = w).card = 2 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    have himg : (Finset.univ.filter fun e => ep₁ e = w).image Subtype.val =
        Inc w.1 ∩ E_odd := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨e, hew, rfl⟩
        exact ⟨(hep₁ e w).mp hew, e.2⟩
      · rintro ⟨hdI, hdO⟩
        exact ⟨⟨d, hdO⟩, (hep₁ ⟨d, hdO⟩ w).mpr hdI, rfl⟩
    rw [himg, hv_odd_card]
  obtain ⟨m, pick, hm_bij, hpick₀, hpick₁⟩ := bip_two_reg_matching ep₀ ep₁ hF₀_card hF₁_card
  let M₁ : Finset E := Finset.univ.image fun u => (pick u).1
  have hM₁_sub : M₁ ⊆ E_odd := by
    intro d hd
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd
    exact (pick u).2
  have hv_M₁ (v : V) : ∃ b : E, Inc v ∩ M₁ = {b} := by
    cases h : side v
    · let u₀ : {v : V // side v = false} := ⟨v, h⟩
      refine ⟨(pick u₀).1, ?_⟩
      ext d
      simp only [Finset.mem_inter, M₁, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hdI, u, rfl⟩
        have hu : ep₀ (pick u) = u₀ := (hep₀ (pick u) u₀).mpr hdI
        rw [(hpick₀ u).symm.trans hu]
      · rintro rfl
        exact ⟨(hep₀ (pick u₀) u₀).mp (hpick₀ u₀), u₀, rfl⟩
    · let w₀ : {v : V // side v = true} := ⟨v, h⟩
      obtain ⟨u₀, hu₀⟩ := hm_bij.2 w₀
      refine ⟨(pick u₀).1, ?_⟩
      ext d
      simp only [Finset.mem_inter, M₁, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hdI, u, rfl⟩
        have hw : ep₁ (pick u) = w₀ := (hep₁ (pick u) w₀).mpr hdI
        have hmu : m u = m u₀ := (hpick₁ u).symm.trans (hw.trans hu₀.symm)
        rw [hm_bij.1 hmu]
      · rintro rfl
        exact ⟨(hep₁ (pick u₀) w₀).mp ((hpick₁ u₀).trans hu₀), u₀, rfl⟩
  let c (e : E) : Fin 3 := if e ∈ E_even then 0 else if e ∈ M₁ then 1 else 2
  refine ⟨c, fun d₁ d₂ hne hshare hceq => ?_⟩
  have hcomm : ∃ v : V, d₁ ∈ Inc v ∧ d₂ ∈ Inc v := by
    rcases hshare with h | h | h | h
    · exact ⟨src d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩⟩
    · exact ⟨src d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩⟩
    · exact ⟨tgt d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h.symm⟩⟩
    · exact ⟨tgt d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h.symm⟩⟩
  obtain ⟨v, hd₁, hd₂⟩ := hcomm
  obtain ⟨a, ha⟩ := hv_even v
  obtain ⟨b, hb⟩ := hv_M₁ v
  by_cases h1e : d₁ ∈ E_even <;> by_cases h2e : d₂ ∈ E_even
  · have h1a : d₁ = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨hd₁, h1e⟩)
    have h2a : d₂ = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr ⟨hd₂, h2e⟩)
    exact hne (h1a.trans h2a.symm)
  · simp only [c, h1e, h2e, if_true, if_false] at hceq
    split_ifs at hceq <;> exact absurd hceq (by decide)
  · simp only [c, h1e, h2e, if_true, if_false] at hceq
    split_ifs at hceq <;> exact absurd hceq (by decide)
  · simp only [c, h1e, h2e, if_false] at hceq
    by_cases h1m : d₁ ∈ M₁ <;> by_cases h2m : d₂ ∈ M₁
    · have h1b : d₁ = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_inter.mpr ⟨hd₁, h1m⟩)
      have h2b : d₂ = b := Finset.mem_singleton.mp (hb ▸ Finset.mem_inter.mpr ⟨hd₂, h2m⟩)
      exact hne (h1b.trans h2b.symm)
    · simp [h1m, h2m] at hceq
    · simp [h1m, h2m] at hceq
    · have ha_mem : a ∈ Inc v ∩ E_even := ha ▸ Finset.mem_singleton_self a
      have hb_mem : b ∈ Inc v ∩ M₁ := hb ▸ Finset.mem_singleton_self b
      have haI : a ∈ Inc v := (Finset.mem_inter.mp ha_mem).1
      have haE : a ∈ E_even := (Finset.mem_inter.mp ha_mem).2
      have hbI : b ∈ Inc v := (Finset.mem_inter.mp hb_mem).1
      have hbM : b ∈ M₁ := (Finset.mem_inter.mp hb_mem).2
      have hbO : b ∈ E_odd := hM₁_sub hbM
      have hab : a ≠ b := fun h =>
        (Finset.mem_filter.mp hbO).2 (h ▸ (Finset.mem_filter.mp haE).2)
      have had₁ : a ≠ d₁ := fun h => h1e (h ▸ haE)
      have had₂ : a ≠ d₂ := fun h => h2e (h ▸ haE)
      have hbd₁ : b ≠ d₁ := fun h => h1m (h ▸ hbM)
      have hbd₂ : b ≠ d₂ := fun h => h2m (h ▸ hbM)
      have hsub : ({a, b, d₁, d₂} : Finset E) ⊆ Inc v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({a, b, d₁, d₂} : Finset E).card = 4 := by
        simp [hab, had₁, had₂, hbd₁, hbd₂, hne]
      have hle := Finset.card_le_card hsub
      rw [hcard4, hInc_card v] at hle
      omega
