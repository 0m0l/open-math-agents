import OMAReductions.R_arxiv_2312_15956_R1

-- Credit: @dynamicwebpaige
/- Complete proof of H1 for arxiv-2312.15956:
   Exact algebraic rainbow Turan densities for all matchings (density 0) and all stars
   K_{1,m} (density ((m - 1) / k)^2) with 2 <= m <= k.
   1. Matchings: greedy edge selection shows rainbowExtremal <= 2 * m * n for n >= v,
      squeezing the normalized density to 0.
   2. Stars K_{1,m}:
      - Upper bound: vertices of degree >= m in color i can appear in at most m - 1 colors,
        giving a color graph with at most ((m - 1) * n / k).choose 2 + m * n edges.
      - Lower bound: cyclic union of m - 1 blocks of size n / k gives a complete graph of
        size (m - 1) * (n / k) in each color with every vertex covered by at most m - 1 colors,
        hence rainbow-free with ((m - 1) * (n / k)).choose 2 edges per color.
      - Both bounds converge to ((m - 1) / k)^2, which is rational hence algebraic over Q. -/

namespace OMA.Proof_arxiv_2312_15956_R1_H1

open Filter
open scoped Topology

private lemma two_mul_choose_two (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  induction x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    rcases n with _ | k
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_cast_real (x : ℕ) :
    ((x.choose 2 : ℕ) : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  rcases x with _ | n
  · simp
  · have h := two_mul_choose_two (n + 1)
    have hR : (2 : ℝ) * (((n + 1).choose 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast h
    have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by
      push_cast
      ring
    rw [hsub]
    linarith

private lemma tendsto_inv_nat_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_choose_two_div {a : ℕ → ℕ} {α : ℝ}
    (ha : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => ((a n).choose 2 : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 (α ^ 2)) := by
  have hnum :
      Tendsto (fun n : ℕ => ((a n : ℝ) / (n : ℝ)) * ((a n : ℝ) / (n : ℝ) - 1 / (n : ℝ)))
        atTop (𝓝 (α * (α - 0))) :=
    ha.mul (ha.sub tendsto_inv_nat_zero)
  have hden :
      Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_nat_zero
  have hquot := hnum.div hden (by norm_num)
  have hlim : α * (α - 0) / (1 - 0) = α ^ 2 := by ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [Pi.div_apply]
  rw [choose_two_cast_real (a n), choose_two_cast_real n]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma tendsto_linear_div_choose_two (c : ℝ) :
    Tendsto (fun n : ℕ => (c * (n : ℝ)) / (n.choose 2 : ℝ)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun n : ℕ => (2 * c) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_nat_zero
  have hquot := hnum.div hden (by norm_num)
  have hlim : (0 : ℝ) / (1 - 0) = 0 := by norm_num
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [Pi.div_apply]
  rw [choose_two_cast_real n]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma tendsto_mul_div_cast (p k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((p * n / k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((p : ℝ) / (k : ℝ))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlo : Tendsto (fun n : ℕ => (p : ℝ) / (k : ℝ) - 1 / (n : ℝ)) atTop
      (𝓝 ((p : ℝ) / (k : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (p : ℝ) / (k : ℝ))).sub tendsto_inv_nat_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdivmod : k * (p * n / k) + (p * n) % k = p * n := Nat.div_add_mod (p * n) k
    have hmodlt : (p * n) % k < k := Nat.mod_lt (p * n) hk
    have hnat : p * n ≤ k * (p * n / k) + k := by omega
    have hR : (p : ℝ) * (n : ℝ) ≤ (k : ℝ) * ((p * n / k : ℕ) : ℝ) + (k : ℝ) := by
      exact_mod_cast hnat
    have hmul : ((p : ℝ) / (k : ℝ) - 1 / (n : ℝ)) * ((k : ℝ) * (n : ℝ)) ≤
        (((p * n / k : ℕ) : ℝ) / (n : ℝ)) * ((k : ℝ) * (n : ℝ)) := by
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
      field_simp
      linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hkR hnR)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnat : k * (p * n / k) ≤ p * n := Nat.mul_div_le (p * n) k
    have hR : (k : ℝ) * ((p * n / k : ℕ) : ℝ) ≤ (p : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    have hmul : (((p * n / k : ℕ) : ℝ) / (n : ℝ)) * ((k : ℝ) * (n : ℝ)) ≤
        ((p : ℝ) / (k : ℝ)) * ((k : ℝ) * (n : ℝ)) := by
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
      field_simp
      linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hkR hnR)

private lemma tendsto_mul_natDiv_cast (p k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((p * (n / k) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((p : ℝ) / (k : ℝ))) := by
  have h1 := tendsto_mul_div_cast 1 k hk
  have h2 := h1.const_mul (p : ℝ)
  have hlim : (p : ℝ) * ((1 : ℕ) / (k : ℝ)) = (p : ℝ) / (k : ℝ) := by
    push_cast
    ring
  rw [hlim] at h2
  refine h2.congr fun n => ?_
  simp only [one_mul, Nat.cast_mul]
  ring

private lemma mod_add_cancel {k a b t : ℕ} (ha : a < k) (hb : b < k) (ht : t < k)
    (h : (a + t) % k = (b + t) % k) : a = b := by
  have h1 : (a + t) % k = if a + t < k then a + t else a + t - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (b + t) % k = if b + t < k then b + t else b + t - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma sym2_pair_injOn {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    [DecidableRel G.Adj] (hE : E ⊆ G.edgeFinset) :
    Set.InjOn
      (Sym2.lift ⟨fun x y => ({x, y} : Finset (Fin n)), fun x y => Finset.pair_comm x y⟩)
      (E : Set (Sym2 (Fin n))) := by
  intro e₁ he₁ e₂ _ heq
  have h₁ : e₁ ∈ G.edgeFinset := hE he₁
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hadj₁ : G.Adj x₁ y₁ := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp h₁)
      have hne₁ : x₁ ≠ y₁ := G.ne_of_adj hadj₁
      simp only [Sym2.lift_mk] at heq
      have hx₁ : x₁ ∈ ({x₂, y₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
      have hy₁ : y₁ ∈ ({x₂, y₂} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
      rcases hx₁ with rfl | rfl
      · rcases hy₁ with h | rfl
        · exact False.elim (hne₁ h.symm)
        · rfl
      · rcases hy₁ with rfl | h
        · exact Sym2.eq_swap
        · exact False.elim (hne₁ h.symm)

private lemma card_edges_within_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) :
    (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ U)).card ≤ U.card.choose 2 := by
  let E₁ : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ U)
  let φ : Sym2 (Fin n) → Finset (Fin n) :=
    Sym2.lift ⟨fun x y => ({x, y} : Finset (Fin n)), fun x y => Finset.pair_comm x y⟩
  have hinj : Set.InjOn φ (E₁ : Set (Sym2 (Fin n))) :=
    sym2_pair_injOn G E₁ (Finset.filter_subset _ _)
  have hmaps : Set.MapsTo φ (E₁ : Set (Sym2 (Fin n))) ((U.powersetCard 2 : Finset _) : Set _) := by
    intro e he
    have he' : e ∈ G.edgeFinset ∧ ∀ u ∈ e, u ∈ U := Finset.mem_filter.mp he
    revert he'
    refine Sym2.ind ?_ e
    intro x y hxy
    have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hxy.1
    have hne : x ≠ y := G.ne_of_adj hadj
    have hxU : x ∈ U := hxy.2 x (Sym2.mem_mk_left x y)
    have hyU : y ∈ U := hxy.2 y (Sym2.mem_mk_right x y)
    simp only [Finset.mem_coe, Finset.mem_powersetCard, φ, Sym2.lift_mk]
    refine ⟨?_, Finset.card_pair hne⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hcard : E₁.card ≤ (U.powersetCard 2).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  simpa [Finset.card_powersetCard] using hcard

private def completeOn {n : ℕ} (W : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ u ∈ W ∧ w ∈ W
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma completeOn_edgeSet_ncard {n : ℕ} (W : Finset (Fin n)) :
    (completeOn W).edgeSet.ncard = W.card.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let φ : Sym2 (Fin n) → Finset (Fin n) :=
    Sym2.lift ⟨fun x y => ({x, y} : Finset (Fin n)), fun x y => Finset.pair_comm x y⟩
  have hinj : Set.InjOn φ ((completeOn W).edgeFinset : Set (Sym2 (Fin n))) :=
    sym2_pair_injOn (completeOn W) (completeOn W).edgeFinset (Finset.Subset.refl _)
  have himg : (completeOn W).edgeFinset.image φ = W.powersetCard 2 := by
    ext P
    simp only [Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨e, he, rfl⟩
      revert he
      refine Sym2.ind ?_ e
      intro x y hxy
      have hadj : x ≠ y ∧ x ∈ W ∧ y ∈ W := SimpleGraph.mem_edgeFinset.mp hxy
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [φ, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hadj.2.1
        · exact hadj.2.2
      · simp [φ, Finset.card_pair hadj.1]
    · rintro ⟨hPW, hPcard⟩
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hPcard
      have hxW : x ∈ W := hPW (Finset.mem_insert_self x {y})
      have hyW : y ∈ W := hPW (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      refine ⟨s(x, y), ?_, by simp [φ]⟩
      rw [SimpleGraph.mem_edgeFinset]
      change x ≠ y ∧ x ∈ W ∧ y ∈ W
      exact ⟨hne, hxW, hyW⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard]

private lemma matching_upper_bound {v m k n : ℕ} (left right : Fin m → Fin v)
    (hm : 2 ≤ m) (hloop : ∀ e, left e ≠ right e) (hmk : m ≤ k) (hvn : v ≤ n)
    (hmatch : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂)
    (G : Fin k → SimpleGraph (Fin n))
    (hfree : ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
      ∀ e, (G (color e)).Adj (place (left e)) (place (right e)))) :
    ∃ i : Fin k, (G i).edgeSet.ncard ≤ 2 * m * n := by
  classical
  by_contra hall
  simp only [not_exists, not_le] at hall
  have hbuild : ∀ j : ℕ, (hj : j ≤ m) →
      ∃ (a b : Fin j → Fin n),
        (∀ r : Fin j, (G ⟨r.1, lt_of_lt_of_le r.2 (hj.trans hmk)⟩).Adj (a r) (b r)) ∧
        (∀ r₁ r₂ : Fin j, r₁ ≠ r₂ →
          a r₁ ≠ a r₂ ∧ a r₁ ≠ b r₂ ∧ b r₁ ≠ a r₂ ∧ b r₁ ≠ b r₂) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun r => r.elim0, fun r₁ => r₁.elim0⟩
    | succ j ih =>
      intro hj1
      obtain ⟨a, b, hadj, hdisj⟩ := ih (by omega)
      let S : Finset (Fin n) := Finset.univ.image a ∪ Finset.univ.image b
      have hScard : S.card ≤ 2 * j := by
        calc S.card
            ≤ (Finset.univ.image a).card + (Finset.univ.image b).card := Finset.card_union_le _ _
          _ ≤ (Finset.univ : Finset (Fin j)).card + (Finset.univ : Finset (Fin j)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * j := by simp; omega
      let i : Fin k := ⟨j, by omega⟩
      have hex : ∃ u w : Fin n, (G i).Adj u w ∧ u ∉ S ∧ w ∉ S := by
        by_contra hno
        let T : Finset (Sym2 (Fin n)) :=
          (S ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => s(p.1, p.2))
        have hsub : (G i).edgeFinset ⊆ T := by
          intro e he
          revert he
          refine Sym2.ind ?_ e
          intro u w huw
          have huw_adj : (G i).Adj u w := SimpleGraph.mem_edgeFinset.mp huw
          by_cases huS : u ∈ S
          · exact Finset.mem_image.mpr
              ⟨(u, w), Finset.mem_product.mpr ⟨huS, Finset.mem_univ w⟩, rfl⟩
          · have hwS : w ∈ S := by
              by_contra hwNot
              exact hno ⟨u, w, huw_adj, huS, hwNot⟩
            exact Finset.mem_image.mpr
              ⟨(w, u), Finset.mem_product.mpr ⟨hwS, Finset.mem_univ u⟩, Sym2.eq_swap⟩
        have hle_T : (G i).edgeSet.ncard ≤ 2 * m * n := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          calc (G i).edgeFinset.card
              ≤ T.card := Finset.card_le_card hsub
            _ ≤ (S ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
            _ = S.card * n := by simp [Finset.card_product]
            _ ≤ (2 * j) * n := Nat.mul_le_mul_right n hScard
            _ ≤ (2 * m) * n := Nat.mul_le_mul_right n (by omega)
        have hgt := hall i
        omega
      obtain ⟨u, w, huw, huS, hwS⟩ := hex
      let a' : Fin (j + 1) → Fin n := fun r => if h : r.1 < j then a ⟨r.1, h⟩ else u
      let b' : Fin (j + 1) → Fin n := fun r => if h : r.1 < j then b ⟨r.1, h⟩ else w
      refine ⟨a', b', ?_, ?_⟩
      · intro r
        by_cases hr : r.1 < j
        · simp only [a', b', dif_pos hr]
          exact hadj ⟨r.1, hr⟩
        · simp only [a', b', dif_neg hr]
          have hreq : (⟨r.1, lt_of_lt_of_le r.2 (hj1.trans hmk)⟩ : Fin k) = i :=
            Fin.ext (show r.1 = j by have := r.2; omega)
          rw [hreq]
          exact huw
      · intro r₁ r₂ hne
        by_cases h₁ : r₁.1 < j <;> by_cases h₂ : r₂.1 < j
        · simp only [a', b', dif_pos h₁, dif_pos h₂]
          exact hdisj ⟨r₁.1, h₁⟩ ⟨r₂.1, h₂⟩
            (fun h => hne (Fin.ext (congrArg (Fin.val : Fin j → ℕ) h)))
        · simp only [a', b', dif_pos h₁, dif_neg h₂]
          have haS : a ⟨r₁.1, h₁⟩ ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ _))
          have hbS : b ⟨r₁.1, h₁⟩ ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ _))
          exact ⟨fun h => huS (h ▸ haS), fun h => hwS (h ▸ haS),
            fun h => huS (h ▸ hbS), fun h => hwS (h ▸ hbS)⟩
        · simp only [a', b', dif_neg h₁, dif_pos h₂]
          have haS : a ⟨r₂.1, h₂⟩ ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ _))
          have hbS : b ⟨r₂.1, h₂⟩ ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ _))
          exact ⟨fun h => huS (h.symm ▸ haS), fun h => huS (h.symm ▸ hbS),
            fun h => hwS (h.symm ▸ haS), fun h => hwS (h.symm ▸ hbS)⟩
        · exfalso
          exact hne (Fin.ext (by omega))
  obtain ⟨a, b, hadj, hdisj⟩ := hbuild m le_rfl
  have hv_pos : 0 < v := Fin.pos (left ⟨0, by omega⟩)
  have hn_pos : 0 < n := lt_of_lt_of_le hv_pos hvn
  let A : Finset (Fin v) := Finset.univ.image left ∪ Finset.univ.image right
  let f : Fin v → Fin n := fun x =>
    if hL : ∃ e : Fin m, left e = x then a hL.choose
    else if hR : ∃ e : Fin m, right e = x then b hR.choose
    else ⟨0, hn_pos⟩
  have hf_left : ∀ e : Fin m, f (left e) = a e := by
    intro e
    have hL : ∃ e' : Fin m, left e' = left e := ⟨e, rfl⟩
    simp only [f, dif_pos hL]
    have heq : hL.choose = e := by
      by_contra hne
      exact (hmatch hL.choose e hne).1 hL.choose_spec
    rw [heq]
  have hf_right : ∀ e : Fin m, f (right e) = b e := by
    intro e
    have hnotL : ¬ ∃ e' : Fin m, left e' = right e := by
      rintro ⟨e', he'⟩
      by_cases h : e' = e
      · subst h
        exact hloop e' he'
      · exact (hmatch e' e h).2.1 he'
    have hR : ∃ e' : Fin m, right e' = right e := ⟨e, rfl⟩
    simp only [f, dif_neg hnotL, dif_pos hR]
    have heq : hR.choose = e := by
      by_contra hne
      exact (hmatch hR.choose e hne).2.2.2 hR.choose_spec
    rw [heq]
  have hfinj : Set.InjOn f (A : Set (Fin v)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : (∃ e₁, left e₁ = x₁) ∨ (∃ e₁, right e₁ = x₁) := by
      simpa [A] using hx₁
    have hx₂' : (∃ e₂, left e₂ = x₂) ∨ (∃ e₂, right e₂ = x₂) := by
      simpa [A] using hx₂
    rcases hx₁' with ⟨e₁, rfl⟩ | ⟨e₁, rfl⟩ <;> rcases hx₂' with ⟨e₂, rfl⟩ | ⟨e₂, rfl⟩
    · rw [hf_left, hf_left] at heq
      by_contra hne
      have he : e₁ ≠ e₂ := fun h => hne (congrArg left h)
      exact (hdisj e₁ e₂ he).1 heq
    · rw [hf_left, hf_right] at heq
      exfalso
      by_cases he : e₁ = e₂
      · subst he
        exact (G ⟨e₁.1, by omega⟩).ne_of_adj (hadj e₁) heq
      · exact (hdisj e₁ e₂ he).2.1 heq
    · rw [hf_right, hf_left] at heq
      exfalso
      by_cases he : e₁ = e₂
      · subst he
        exact (G ⟨e₁.1, by omega⟩).ne_of_adj (hadj e₁) heq.symm
      · exact (hdisj e₁ e₂ he).2.2.1 heq
    · rw [hf_right, hf_right] at heq
      by_contra hne
      have he : e₁ ≠ e₂ := fun h => hne (congrArg right h)
      exact (hdisj e₁ e₂ he).2.2.2 heq
  obtain ⟨place, hplace⟩ := OMA.R_arxiv_2312_15956_R1.exists_embedding_extending hvn A f hfinj
  have hpl : ∀ e : Fin m, place (left e) = a e := by
    intro e
    rw [hplace (left e) (Finset.mem_union_left _ (Finset.mem_image_of_mem left (Finset.mem_univ e))),
      hf_left e]
  have hpr : ∀ e : Fin m, place (right e) = b e := by
    intro e
    rw [hplace (right e) (Finset.mem_union_right _ (Finset.mem_image_of_mem right (Finset.mem_univ e))),
      hf_right e]
  apply hfree
  refine ⟨place, Fin.castLEEmb hmk, fun e => ?_⟩
  rw [hpl e, hpr e]
  exact hadj e

private lemma solve_matching {v m k : ℕ} (left right : Fin m → Fin v)
    (hm : 2 ≤ m) (hloop : ∀ e, left e ≠ right e) (hmk : m ≤ k)
    (hmatch : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      left e₁ ≠ left e₂ ∧ left e₁ ≠ right e₂ ∧ right e₁ ≠ left e₂ ∧ right e₁ ≠ right e₂) :
    ∃ density : ℝ, IsAlgebraic ℚ density ∧
      Tendsto
        (fun n : ℕ =>
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
        atTop (𝓝 density) := by
  refine ⟨0, isAlgebraic_zero, ?_⟩
  have hlo : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hhi : Tendsto (fun n : ℕ => ((2 * m : ℝ) * (n : ℝ)) / (n.choose 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_linear_div_choose_two (2 * m : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop v] with n hn
    have hsup :
        sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
          ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
              ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
          ∀ i, d ≤ (G i).edgeSet.ncard} ≤ 2 * m * n := by
      apply csSup_le
      · exact ⟨0, OMA.R_arxiv_2312_15956_R1.zero_mem_rainbow_set (by omega) left right⟩
      · rintro d ⟨G, hfree, hle⟩
        obtain ⟨i, hi⟩ := matching_upper_bound left right hm hloop hmk hn hmatch G hfree
        exact (hle i).trans hi
    have hsupR :
        ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
          ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
              ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
          ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) ≤ (2 * m : ℝ) * (n : ℝ) := by
      have hcast :
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) ≤ ((2 * m * n : ℕ) : ℝ) := by
        exact_mod_cast hsup
      simpa [Nat.cast_mul] using hcast
    exact div_le_div_of_nonneg_right hsupR (Nat.cast_nonneg _)

private lemma star_upper_bound {v m k n : ℕ} (left right : Fin m → Fin v)
    (hm : 2 ≤ m) (hmk : m ≤ k) (hvn : v ≤ n)
    (c : Fin v) (leaf : Fin m ↪ Fin v) (hleaf_ne : ∀ e, leaf e ≠ c)
    (hedge : ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e))
    (G : Fin k → SimpleGraph (Fin n))
    (hfree : ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
      ∀ e, (G (color e)).Adj (place (left e)) (place (right e)))) :
    ∃ i₀ : Fin k, (G i₀).edgeSet.ncard ≤ ((m - 1) * n / k).choose 2 + m * n := by
  classical
  let V : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun x : Fin n => m ≤ (G i).degree x)
  have hcol_le : ∀ x : Fin n, (Finset.univ.filter (fun i : Fin k => x ∈ V i)).card ≤ m - 1 := by
    intro x
    let C : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => x ∈ V i)
    change C.card ≤ m - 1
    by_contra hgt
    have hCcard : m ≤ C.card := by omega
    have hCfin : m ≤ Fintype.card {i : Fin k // i ∈ C} := by
      rw [Fintype.card_coe]
      exact hCcard
    let eC : {i : Fin k // i ∈ C} ≃ Fin (Fintype.card {i : Fin k // i ∈ C}) := Fintype.equivFin _
    let color : Fin m ↪ Fin k :=
      ((Fin.castLEEmb hCfin).trans eC.symm.toEmbedding).trans (Function.Embedding.subtype _)
    have hcolor_deg : ∀ e : Fin m, m ≤ ((G (color e)).neighborFinset x).card := by
      intro e
      have hmem : color e ∈ C := (eC.symm (Fin.castLE hCfin e)).2
      have hxV : x ∈ V (color e) := (Finset.mem_filter.mp hmem).2
      have hdeg : m ≤ (G (color e)).degree x := (Finset.mem_filter.mp hxV).2
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
    have hpick : ∀ j : ℕ, (hj : j ≤ m) →
        ∃ y : Fin j → Fin n,
          Function.Injective y ∧
          ∀ r : Fin j, (G (color ⟨r.1, lt_of_lt_of_le r.2 hj⟩)).Adj x (y r) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun a => a.elim0, fun r => r.elim0⟩
      | succ j ih =>
        intro hj1
        obtain ⟨y, hy_inj, hy_adj⟩ := ih (by omega)
        let used : Finset (Fin n) := Finset.univ.image y
        have hused : used.card ≤ j := by
          calc used.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_image_le
            _ = j := by simp
        let N : Finset (Fin n) := (G (color ⟨j, by omega⟩)).neighborFinset x
        have hNcard : m ≤ N.card := hcolor_deg ⟨j, by omega⟩
        have hsdiff_pos : 0 < (N \ used).card := by
          have h1 : N.card ≤ (N \ used).card + used.card := by
            have h2 := Finset.card_union_le (N \ used) used
            rw [Finset.sdiff_union_self_eq_union] at h2
            exact (Finset.card_le_card Finset.subset_union_left).trans h2
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
        have hzN : z ∈ N := (Finset.mem_sdiff.mp hz).1
        have hz_not : z ∉ used := (Finset.mem_sdiff.mp hz).2
        have hxz : (G (color ⟨j, by omega⟩)).Adj x z := (SimpleGraph.mem_neighborFinset _ _ _).mp hzN
        let y' : Fin (j + 1) → Fin n := fun r => if h : r.1 < j then y ⟨r.1, h⟩ else z
        refine ⟨y', ?_, ?_⟩
        · intro r₁ r₂ heq
          dsimp [y'] at heq
          by_cases h₁ : r₁.1 < j <;> by_cases h₂ : r₂.1 < j
          · rw [dif_pos h₁, dif_pos h₂] at heq
            exact Fin.ext (congrArg (Fin.val : Fin j → ℕ) (hy_inj heq))
          · rw [dif_pos h₁, dif_neg h₂] at heq
            exact False.elim (hz_not (heq ▸ Finset.mem_image_of_mem y (Finset.mem_univ (⟨r₁.1, h₁⟩ : Fin j))))
          · rw [dif_neg h₁, dif_pos h₂] at heq
            exact False.elim (hz_not (heq.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ (⟨r₂.1, h₂⟩ : Fin j))))
          · exact Fin.ext (by omega)
        · intro r
          by_cases hr : r.1 < j
          · simp only [y', dif_pos hr]
            exact hy_adj ⟨r.1, hr⟩
          · simp only [y', dif_neg hr]
            have hreq : (⟨r.1, lt_of_lt_of_le r.2 hj1⟩ : Fin m) = ⟨j, by omega⟩ :=
              Fin.ext (show r.1 = j by have := r.2; omega)
            rw [hreq]
            exact hxz
    obtain ⟨y, hy_inj, hy_adj⟩ := hpick m le_rfl
    let A : Finset (Fin v) := insert c (Finset.univ.image leaf)
    let f : Fin v → Fin n := fun u =>
      if u = c then x
      else if h : ∃ e : Fin m, leaf e = u then y h.choose
      else x
    have hfc : f c = x := by simp [f]
    have hfl : ∀ e : Fin m, f (leaf e) = y e := by
      intro e
      have hex : ∃ e' : Fin m, leaf e' = leaf e := ⟨e, rfl⟩
      simp only [f, hleaf_ne e, ↓reduceIte, dif_pos hex]
      have heq : hex.choose = e := leaf.injective hex.choose_spec
      rw [heq]
    have hfinj : Set.InjOn f (A : Set (Fin v)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ = c ∨ ∃ e₁, leaf e₁ = u₁ := by simpa [A] using hu₁
      have hu₂' : u₂ = c ∨ ∃ e₂, leaf e₂ = u₂ := by simpa [A] using hu₂
      rcases hu₁' with rfl | ⟨e₁, rfl⟩ <;> rcases hu₂' with rfl | ⟨e₂, rfl⟩
      · rfl
      · rw [hfc, hfl] at heq
        exact False.elim ((G (color e₂)).ne_of_adj (hy_adj e₂) heq)
      · rw [hfl, hfc] at heq
        exact False.elim ((G (color e₁)).ne_of_adj (hy_adj e₁) heq.symm)
      · rw [hfl, hfl] at heq
        rw [hy_inj heq]
    obtain ⟨place, hplace⟩ := OMA.R_arxiv_2312_15956_R1.exists_embedding_extending hvn A f hfinj
    have hpc : place c = x := by
      rw [hplace c (Finset.mem_insert_self c _), hfc]
    have hpl : ∀ e : Fin m, place (leaf e) = y e := by
      intro e
      rw [hplace (leaf e) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem leaf (Finset.mem_univ e))),
        hfl e]
    apply hfree
    refine ⟨place, color, fun e => ?_⟩
    rcases hedge e with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [hl, hr, hpc, hpl e]
      exact hy_adj e
    · rw [hl, hr, hpc, hpl e]
      exact (hy_adj e).symm
  have hsum : ∑ i : Fin k, (V i).card ≤ (m - 1) * n := by
    calc ∑ i : Fin k, (V i).card
        = ∑ i : Fin k, ∑ x : Fin n, if x ∈ V i then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = ∑ x : Fin n, ∑ i : Fin k, if x ∈ V i then 1 else 0 := Finset.sum_comm
      _ = ∑ x : Fin n, (Finset.univ.filter (fun i : Fin k => x ∈ V i)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.sum_boole]
      _ ≤ ∑ _x : Fin n, (m - 1) := Finset.sum_le_sum fun x _ => hcol_le x
      _ = (m - 1) * n := by simp [Nat.mul_comm]
  have hex_i : ∃ i₀ : Fin k, (V i₀).card ≤ (m - 1) * n / k := by
    by_contra hall
    simp only [not_exists, not_le] at hall
    have hge : k * ((m - 1) * n / k + 1) ≤ ∑ i : Fin k, (V i).card := by
      calc k * ((m - 1) * n / k + 1)
          = ∑ _i : Fin k, ((m - 1) * n / k + 1) := by simp
        _ ≤ ∑ i : Fin k, (V i).card := Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (hall i)
    have hdivmod : k * ((m - 1) * n / k) + ((m - 1) * n) % k = (m - 1) * n :=
      Nat.div_add_mod ((m - 1) * n) k
    have hmodlt : ((m - 1) * n) % k < k := Nat.mod_lt ((m - 1) * n) (by omega)
    have hmul : k * ((m - 1) * n / k + 1) = k * ((m - 1) * n / k) + k := by ring
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i
  refine ⟨i₀, ?_⟩
  let H : SimpleGraph (Fin n) := G i₀
  let U : Finset (Fin n) := V i₀
  let E₁ : Finset (Sym2 (Fin n)) := H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ U)
  let E₂ : Finset (Sym2 (Fin n)) := H.edgeFinset.filter (fun e => ¬ ∀ u ∈ e, u ∈ U)
  have hsplit : H.edgeFinset.card = E₁.card + E₂.card := by
    have hunion : E₁ ∪ E₂ = H.edgeFinset := by
      ext e
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hE₁ : E₁.card ≤ U.card.choose 2 := card_edges_within_le_choose_two H U
  have hE₂_sub : E₂ ⊆ Uᶜ.biUnion (fun x => (H.neighborFinset x).image (fun y => s(x, y))) := by
    intro e he
    have he' : e ∈ H.edgeFinset ∧ ¬ ∀ u ∈ e, u ∈ U := Finset.mem_filter.mp he
    revert he'
    refine Sym2.ind ?_ e
    intro x y hxy
    have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp hxy.1
    by_cases hxU : x ∈ U
    · have hyNot : y ∉ U := by
        intro hyU
        apply hxy.2
        intro u hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hxU
        · exact hyU
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_compl.mpr hyNot, ?_⟩
      exact Finset.mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm, Sym2.eq_swap⟩
    · refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_compl.mpr hxU, ?_⟩
      exact Finset.mem_image.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  have hE₂ : E₂.card ≤ m * n := by
    calc E₂.card
        ≤ (Uᶜ.biUnion (fun x => (H.neighborFinset x).image (fun y => s(x, y)))).card :=
            Finset.card_le_card hE₂_sub
      _ ≤ ∑ x ∈ Uᶜ, ((H.neighborFinset x).image (fun y => s(x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Uᶜ, (H.neighborFinset x).card :=
            Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ ≤ ∑ _x ∈ Uᶜ, m := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxNot : x ∉ U := Finset.mem_compl.mp hx
            have hlt : ¬ m ≤ H.degree x := by
              intro hdeg
              exact hxNot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdeg⟩)
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            omega
      _ = Uᶜ.card * m := by simp
      _ ≤ n * m := Nat.mul_le_mul_right m (by
            calc Uᶜ.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := by simp)
      _ = m * n := Nat.mul_comm n m
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hsplit]
  have hch : U.card.choose 2 ≤ ((m - 1) * n / k).choose 2 := Nat.choose_le_choose 2 hi₀
  omega

private lemma star_lower_bound {v m k n : ℕ} (left right : Fin m → Fin v)
    (hm : 2 ≤ m) (hmk : m ≤ k)
    (c : Fin v) (leaf : Fin m ↪ Fin v)
    (hedge : ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e)) :
    ((m - 1) * (n / k)).choose 2 ≤
      sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
            ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, d ≤ (G i).edgeSet.ncard} := by
  classical
  set q : ℕ := n / k
  by_cases hq : q = 0
  · rw [hq, Nat.mul_zero]
    exact Nat.zero_le _
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have hk_pos : 0 < k := by omega
  have hkq_le : k * q ≤ n := Nat.mul_div_le n k
  let ψ : Fin k → Fin (m - 1) × Fin q → Fin n := fun i p =>
    ⟨((i.1 + p.1.1) % k) * q + p.2.1, by
      have hmod : (i.1 + p.1.1) % k < k := Nat.mod_lt _ hk_pos
      have h1 : ((i.1 + p.1.1) % k) * q + p.2.1 < (((i.1 + p.1.1) % k) + 1) * q := by
        have hp2 : p.2.1 < q := p.2.2
        have : (((i.1 + p.1.1) % k) + 1) * q = ((i.1 + p.1.1) % k) * q + q := by ring
        omega
      have h2 : (((i.1 + p.1.1) % k) + 1) * q ≤ k * q :=
        Nat.mul_le_mul_right q (by omega)
      omega⟩
  have hψ_inj : ∀ i : Fin k, Function.Injective (ψ i) := by
    intro i p₁ p₂ heq
    have hval : ((i.1 + p₁.1.1) % k) * q + p₁.2.1 = ((i.1 + p₂.1.1) % k) * q + p₂.2.1 :=
      congrArg Fin.val heq
    have hs : p₁.2.1 = p₂.2.1 := by
      have h1 : (((i.1 + p₁.1.1) % k) * q + p₁.2.1) % q = p₁.2.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₁.2.2]
      have h2 : (((i.1 + p₂.1.1) % k) * q + p₂.2.1) % q = p₂.2.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₂.2.2]
      rw [← h1, ← h2, hval]
    have hmod_eq : (i.1 + p₁.1.1) % k = (i.1 + p₂.1.1) % k := by
      have hmul : ((i.1 + p₁.1.1) % k) * q = ((i.1 + p₂.1.1) % k) * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
    have ht : p₁.1.1 = p₂.1.1 := by
      have hcomm : (p₁.1.1 + i.1) % k = (p₂.1.1 + i.1) % k := by
        simpa [Nat.add_comm] using hmod_eq
      exact mod_add_cancel (by omega) (by omega) i.2 hcomm
    exact Prod.ext (Fin.ext ht) (Fin.ext hs)
  let W : Fin k → Finset (Fin n) := fun i => Finset.univ.image (ψ i)
  have hWcard : ∀ i : Fin k, (W i).card = (m - 1) * q := by
    intro i
    rw [Finset.card_image_of_injective _ (hψ_inj i)]
    simp [Fintype.card_prod]
  let G : Fin k → SimpleGraph (Fin n) := fun i => completeOn (W i)
  apply le_csSup (OMA.R_arxiv_2312_15956_R1.bddAbove_rainbow_set hk_pos left right)
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨place, color, hadj⟩
    have hxW : ∀ e : Fin m, place c ∈ W (color e) := by
      intro e
      have hce : place (left e) ≠ place (right e) ∧
          place (left e) ∈ W (color e) ∧ place (right e) ∈ W (color e) := hadj e
      rcases hedge e with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · rw [hl] at hce
        exact hce.2.1
      · rw [hr] at hce
        exact hce.2.2
    have hts : ∀ e : Fin m, ∃ t : Fin (m - 1),
        (place c).1 / q = ((color e).1 + t.1) % k := by
      intro e
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (hxW e)
      refine ⟨p.1, ?_⟩
      have hval : (place c).1 = q * (((color e).1 + p.1.1) % k) + p.2.1 := by
        have h1 : (place c).1 = ((color e).1 + p.1.1) % k * q + p.2.1 :=
          (congrArg Fin.val hp).symm
        rw [h1, Nat.mul_comm]
      rw [hval, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    let tFn : Fin m → Fin (m - 1) := fun e => (hts e).choose
    have htFn : ∀ e : Fin m, (place c).1 / q = ((color e).1 + (tFn e).1) % k :=
      fun e => (hts e).choose_spec
    have hcard_lt : Fintype.card (Fin (m - 1)) < Fintype.card (Fin m) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨e₁, e₂, hne, ht_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt tFn hcard_lt
    have hmod_eq : ((color e₁).1 + (tFn e₁).1) % k = ((color e₂).1 + (tFn e₁).1) % k := by
      rw [← htFn e₁, htFn e₂, ht_eq]
    have hcol_val : (color e₁).1 = (color e₂).1 :=
      mod_add_cancel (color e₁).2 (color e₂).2 (by omega) hmod_eq
    exact hne (color.injective (Fin.ext hcol_val))
  · intro i
    rw [completeOn_edgeSet_ncard (W i), hWcard i]

private lemma solve_star {v m k : ℕ} (left right : Fin m → Fin v)
    (hm : 2 ≤ m) (hmk : m ≤ k)
    (c : Fin v) (leaf : Fin m ↪ Fin v) (hleaf_ne : ∀ e, leaf e ≠ c)
    (hedge : ∀ e, (left e = c ∧ right e = leaf e) ∨ (right e = c ∧ left e = leaf e)) :
    ∃ density : ℝ, IsAlgebraic ℚ density ∧
      Tendsto
        (fun n : ℕ =>
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2)
        atTop (𝓝 density) := by
  have hk_pos : 0 < k := by omega
  let q : ℚ := (((m - 1 : ℕ) : ℚ) / (k : ℚ)) ^ 2
  have hqR : algebraMap ℚ ℝ q = (((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 := by
    simp [q]
  refine ⟨(((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2, ?_, ?_⟩
  · rw [← hqR]
    exact isAlgebraic_algebraMap q
  · have hlo :
        Tendsto (fun n : ℕ => ((((m - 1) * (n / k)).choose 2 : ℕ) : ℝ) / (n.choose 2 : ℝ))
          atTop (𝓝 ((((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2)) :=
      tendsto_choose_two_div (tendsto_mul_natDiv_cast (m - 1) k hk_pos)
    have hhi_main :
        Tendsto (fun n : ℕ => ((((m - 1) * n / k).choose 2 : ℕ) : ℝ) / (n.choose 2 : ℝ))
          atTop (𝓝 ((((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2)) :=
      tendsto_choose_two_div (tendsto_mul_div_cast (m - 1) k hk_pos)
    have hhi_err :
        Tendsto (fun n : ℕ => ((m : ℝ) * (n : ℝ)) / (n.choose 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_linear_div_choose_two (m : ℝ)
    have hhi :
        Tendsto
          (fun n : ℕ =>
            (((((m - 1) * n / k).choose 2 + m * n : ℕ) : ℝ)) / (n.choose 2 : ℝ))
          atTop (𝓝 ((((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2)) := by
      have hadd := hhi_main.add hhi_err
      rw [add_zero] at hadd
      refine hadd.congr fun n => ?_
      rw [Nat.cast_add, Nat.cast_mul, add_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards with n
      have hle :
          ((((m - 1) * (n / k)).choose 2 : ℕ) : ℝ) ≤
            ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
              ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                  ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
              ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) := by
        exact_mod_cast star_lower_bound left right hm hmk c leaf hedge
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop v] with n hn
      have hsup :
          sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} ≤ ((m - 1) * n / k).choose 2 + m * n := by
        apply csSup_le
        · exact ⟨0, OMA.R_arxiv_2312_15956_R1.zero_mem_rainbow_set (by omega) left right⟩
        · rintro d ⟨G, hfree, hle⟩
          obtain ⟨i₀, hi₀⟩ := star_upper_bound left right hm hmk hn c leaf hleaf_ne hedge G hfree
          exact (hle i₀).trans hi₀
      have hsupR :
          ((sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
            ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
                ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
            ∀ i, d ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) ≤
            ((((m - 1) * n / k).choose 2 + m * n : ℕ) : ℝ) := by
        exact_mod_cast hsup
      exact div_le_div_of_nonneg_right hsupR (Nat.cast_nonneg _)

end OMA.Proof_arxiv_2312_15956_R1_H1

theorem OMA.solution : OMA.R_arxiv_2312_15956_R1.H1 := by
  intro v m left right hm hloop k hmk hspec
  rcases hspec with hmatch | ⟨c, leaf, hleaf_ne, hedge⟩
  · exact OMA.Proof_arxiv_2312_15956_R1_H1.solve_matching left right hm hloop hmk hmatch
  · exact OMA.Proof_arxiv_2312_15956_R1_H1.solve_star left right hm hmk c leaf hleaf_ne hedge
