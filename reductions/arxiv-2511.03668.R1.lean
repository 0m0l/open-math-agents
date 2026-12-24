import OMAStatements.S_arxiv_2511_03668

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Borsuk's conjecture on two-distance sets (`arxiv-2511.03668`)

We prove unconditionally for every dimension `d : ℕ`:
1. `d = 0` (vacuous for `2 ≤ X.card`) and `d = 1` (for every finite set `X ⊆ ℝ`
   with `2 ≤ X.card`, by separating the maximum coordinate).
2. Regular-simplex clique bound (`equidistant_card_le`): any finite set of
   mutually equidistant points at distance `D > 0` in `EuclideanSpace ℝ (Fin d)`
   has cardinality at most `d + 1`.
3. Small-set Borsuk theorem (`small_set_borsuk`): any finite set `X` in
   `EuclideanSpace ℝ (Fin d)` with `2 ≤ X.card ≤ d + 3` can be partitioned into
   `d + 1` subsets of strictly smaller diameter.
4. Well-separated two-distance theorem (`well_separated_two_distance`): if all
   distinct pairs in `X` have distance `a` or `b` with `0 < a < b` and
   `2 * a < b`, then the `b`-distance graph is `(d + 1)`-colorable.

For `d + 4 ≤ X.card`, both distances `a` and `b` must occur, so normalizing
`0 < a < b` forces `Metric.diam (X : Set _) = b`, and Borsuk's partition
condition is equivalent to `(d + 1)`-colorability of the `b`-distance graph.
The remaining problem splits into two hypotheses:
- `H1`: Kelly's 1947 theorem — no two-distance set in `ℝ²` has `6` or more
  points (closing `d = 2` together with `small_set_borsuk`).
- `H2`: For `3 ≤ d ≤ 63`, `d + 4 ≤ X.card`, and `0 < a < b ≤ 2 * a`, the
  `b`-distance graph of a two-distance set in `ℝ^d` is `(d + 1)`-colorable.
-/

namespace OMA.R_arxiv_2511_03668_R1

/-! ### Diameter helpers -/

private lemma diam_pos_of_two_le_card {α : Type*} [MetricSpace α]
    {X : Finset α} (hcard : 2 ≤ X.card) :
    0 < Metric.diam (X : Set α) := by
  have h1 : 1 < X.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  exact hpos.trans_le (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)

private lemma diam_lt_of_forall_dist_lt {α : Type*} [PseudoMetricSpace α]
    {X : Finset α} {S : Set α} (hSX : S ⊆ (X : Set α))
    (hpos : 0 < Metric.diam (X : Set α))
    (hlt : ∀ x ∈ S, ∀ y ∈ S, dist x y < Metric.diam (X : Set α)) :
    Metric.diam S < Metric.diam (X : Set α) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Metric.diam_empty]
    exact hpos
  · have hfin : S.Finite := X.finite_toSet.subset hSX
    let T : Finset α := hfin.toFinset
    have hTcoe : (T : Set α) = S := hfin.coe_toFinset
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    let pairs : Finset (α × α) := T ×ˢ T
    have hpne : pairs.Nonempty := hTne.product hTne
    let dists : Finset ℝ := pairs.image (fun p => dist p.1 p.2)
    have hdne : dists.Nonempty := hpne.image _
    let m : ℝ := dists.max' hdne
    have hm_mem : m ∈ dists := Finset.max'_mem dists hdne
    obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hm_mem
    have hp1 : p.1 ∈ S := by
      rw [← hTcoe]
      exact (Finset.mem_product.mp hp).1
    have hp2 : p.2 ∈ S := by
      rw [← hTcoe]
      exact (Finset.mem_product.mp hp).2
    have hm_nonneg : 0 ≤ m := by
      rw [← hpm]
      exact dist_nonneg
    have hm_lt : m < Metric.diam (X : Set α) := by
      rw [← hpm]
      exact hlt p.1 hp1 p.2 hp2
    have hdiam_le : Metric.diam S ≤ m := by
      apply Metric.diam_le_of_forall_dist_le hm_nonneg
      intro x hx y hy
      have hxT : x ∈ T := by rwa [← hTcoe] at hx
      have hyT : y ∈ T := by rwa [← hTcoe] at hy
      have hmem : dist x y ∈ dists :=
        Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxT, hyT⟩, rfl⟩
      exact Finset.le_max' dists (dist x y) hmem
    exact hdiam_le.trans_lt hm_lt

lemma partition_iff_diam_coloring {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hcard : 2 ≤ X.card)
    (f : EuclideanSpace ℝ (Fin d) → Fin (d + 1)) :
    (∀ i, Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∀ x ∈ X, ∀ y ∈ X, dist x y = Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) → f x ≠ f y := by
  constructor
  · intro hpart x hx y hy hdist hfx
    have hlt := hpart (f x)
    have hsub : {z | z ∈ X ∧ f z = f x} ⊆ (X : Set (EuclideanSpace ℝ (Fin d))) := fun _ hz => hz.1
    have hbd : Bornology.IsBounded {z | z ∈ X ∧ f z = f x} :=
      (X.finite_toSet.subset hsub).isBounded
    have hle : dist x y ≤ Metric.diam {z | z ∈ X ∧ f z = f x} :=
      Metric.dist_le_diam_of_mem hbd ⟨hx, rfl⟩ ⟨hy, hfx.symm⟩
    linarith
  · intro hcol i
    apply diam_lt_of_forall_dist_lt (fun _ hz => hz.1) (diam_pos_of_two_le_card hcard)
    intro x hx y hy
    have hle : dist x y ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) :=
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx.1 hy.1
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hcol x hx.1 y hy.1 heq (hx.2.trans hy.2.symm)

private lemma exists_injOn_fin {α : Type*} {d : ℕ} (Y : Finset α) (hY : Y.card ≤ d + 1) :
    ∃ g : α → Fin (d + 1), ∀ x ∈ Y, ∀ y ∈ Y, g x = g y → x = y := by
  classical
  let e : Y ≃ Fin Y.card := Y.equivFin
  refine ⟨fun x => if hx : x ∈ Y then Fin.castLE hY (e ⟨x, hx⟩) else ⟨0, Nat.zero_lt_succ d⟩, ?_⟩
  intro x hx y hy hEq
  simp only [dif_pos hx, dif_pos hy] at hEq
  have hcast : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.castLE_injective hY hEq
  have hsub : (⟨x, hx⟩ : Y) = ⟨y, hy⟩ := e.injective hcast
  exact congrArg Subtype.val hsub

/-! ### Part (a): Dimensions `d = 0` and `d = 1` -/

private lemma dim_zero_vacuous (X : Finset (EuclideanSpace ℝ (Fin 0))) (hcard : 2 ≤ X.card) :
    False := by
  have hle : X.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x _ y _
    ext i
    exact Fin.elim0 i
  omega

private lemma dim_one_borsuk (X : Finset (EuclideanSpace ℝ (Fin 1))) (hcard : 2 ≤ X.card) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → Fin 2, ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := X.exists_max_image (fun x => x 0) hne
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := X.exists_min_image (fun x => x 0) hne
  have hdist_eq : ∀ u v : EuclideanSpace ℝ (Fin 1), dist u v = |u 0 - v 0| := by
    intro u v
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hdiam_ge : xmax 0 - xmin 0 ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hle : dist xmax xmin ≤ Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) :=
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hxmax_mem hxmin_mem
    rw [hdist_eq] at hle
    exact (le_abs_self _).trans hle
  have hpos : 0 < Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) := diam_pos_of_two_le_card hcard
  let f : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun x => if x 0 < xmax 0 then 0 else 1
  refine ⟨f, (partition_iff_diam_coloring hcard f).mpr ?_⟩
  intro x hx y hy hdist hfx
  have hx_le : x 0 ≤ xmax 0 := hxmax x hx
  have hy_le : y 0 ≤ xmax 0 := hxmax y hy
  have hx_ge : xmin 0 ≤ x 0 := hxmin x hx
  have hy_ge : xmin 0 ≤ y 0 := hxmin y hy
  rw [hdist_eq] at hdist
  by_cases hxl : x 0 < xmax 0
  · by_cases hyl : y 0 < xmax 0
    · have habs : |x 0 - y 0| < xmax 0 - xmin 0 := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
    · simp [f, hxl, hyl] at hfx
  · by_cases hyl : y 0 < xmax 0
    · simp [f, hxl, hyl] at hfx
    · have hx_eq : x 0 = xmax 0 := le_antisymm hx_le (not_lt.mp hxl)
      have hy_eq : y 0 = xmax 0 := le_antisymm hy_le (not_lt.mp hyl)
      rw [hx_eq, hy_eq, sub_self, abs_zero] at hdist
      linarith

/-! ### Part (b): Regular-simplex clique bound for every dimension `d` -/

lemma equidistant_card_le {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (D : ℝ) (hD : 0 < D)
    (heq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = D) :
    S.card ≤ d + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · let T : Finset (EuclideanSpace ℝ (Fin d)) := S.erase x₀
    have hcard_eq : T.card + 1 = S.card := Finset.card_erase_add_one hx₀
    let v : T → EuclideanSpace ℝ (Fin d) := fun i => i.1 - x₀
    have hnorm : ∀ i : T, ‖v i‖ = D := by
      intro i
      have hiS : i.1 ∈ S := Finset.mem_of_mem_erase i.2
      have hine : i.1 ≠ x₀ := Finset.ne_of_mem_erase i.2
      change ‖i.1 - x₀‖ = D
      rw [← dist_eq_norm]
      exact heq i.1 hiS x₀ hx₀ hine
    have hinner : ∀ i j : T,
        inner ℝ (v i) (v j) = D ^ 2 / 2 + if i = j then D ^ 2 / 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hnorm i]
        ring
      · rw [if_neg hij]
        have hiS : i.1 ∈ S := Finset.mem_of_mem_erase i.2
        have hjS : j.1 ∈ S := Finset.mem_of_mem_erase j.2
        have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        have hdiff : ‖v i - v j‖ = D := by
          have hsub : v i - v j = i.1 - j.1 := by
            simp [v]
          rw [hsub, ← dist_eq_norm]
          exact heq i.1 hiS j.1 hjS hne
        have hsq : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 - 2 * inner ℝ (v i) (v j) + ‖v j‖ ^ 2 := by
          rw [norm_sub_sq_real]
        rw [hdiff, hnorm i, hnorm j] at hsq
        linarith
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hzero : inner ℝ (∑ i : T, c i • v i) (∑ j : T, c j • v j) = 0 := by
        rw [hc, inner_zero_left]
      have hexpand :
          inner ℝ (∑ i : T, c i • v i) (∑ j : T, c j • v j) =
            (D ^ 2 / 2) * (∑ i : T, c i) ^ 2 + (D ^ 2 / 2) * ∑ i : T, (c i) ^ 2 := by
        calc inner ℝ (∑ i : T, c i • v i) (∑ j : T, c j • v j)
            = ∑ i : T, ∑ j : T, c i * c j * inner ℝ (v i) (v j) := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [inner_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [real_inner_smul_left, real_inner_smul_right]
              ring
          _ = ∑ i : T, ∑ j : T,
                ((D ^ 2 / 2) * (c i * c j) +
                  if i = j then (D ^ 2 / 2) * (c i) ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hinner i j]
              split_ifs with hij
              · subst hij
                ring
              · ring
          _ = (∑ i : T, ∑ j : T, (D ^ 2 / 2) * (c i * c j)) +
                ∑ i : T, ∑ j : T, (if i = j then (D ^ 2 / 2) * (c i) ^ 2 else 0) := by
              simp only [Finset.sum_add_distrib]
          _ = (D ^ 2 / 2) * (∑ i : T, c i) ^ 2 + (D ^ 2 / 2) * ∑ i : T, (c i) ^ 2 := by
              congr 1
              · have hsqsum : (∑ i : T, c i) ^ 2 = ∑ i : T, ∑ j : T, c i * c j := by
                  rw [sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                rw [hsqsum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp
      rw [hexpand] at hzero
      have hD2 : 0 < D ^ 2 / 2 := by positivity
      have hsum_sq_nonneg : 0 ≤ ∑ i : T, (c i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg (c i)
      have hsq_nonneg : 0 ≤ (∑ i : T, c i) ^ 2 := sq_nonneg _
      have hsum_zero : ∑ i : T, (c i) ^ 2 = 0 := by nlinarith
      intro i
      have hci_sq : (c i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum_zero i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hci_sq
    have hle_finrank : Fintype.card T ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      hli.fintype_card_le_finrank
    rw [finrank_euclideanSpace_fin, Fintype.card_coe] at hle_finrank
    omega

/-! ### Part (c): Small-set Borsuk theorem (`2 ≤ X.card ≤ d + 3`) -/

private lemma exists_non_diam_pair {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hD : 0 < D) (hcard : d + 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ dist u v ≠ D := by
  by_contra h
  push Not at h
  have hle : S.card ≤ d + 1 := equidistant_card_le S D hD h
  omega

private lemma small_set_borsuk {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) (h2 : 2 ≤ X.card) (hle : X.card ≤ d + 3) :
    ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1), ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set D : ℝ := Metric.diam (X : Set (EuclideanSpace ℝ (Fin d)))
  have hD : 0 < D := diam_pos_of_two_le_card h2
  suffices hcol : ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
      ∀ x ∈ X, ∀ y ∈ X, dist x y = D → f x ≠ f y by
    obtain ⟨f, hf⟩ := hcol
    exact ⟨f, (partition_iff_diam_coloring h2 f).mpr hf⟩
  by_cases hle1 : X.card ≤ d + 1
  · obtain ⟨g, hg⟩ := exists_injOn_fin (d := d) X hle1
    refine ⟨g, fun x hx y hy hdist hEq => ?_⟩
    have hxy : x = y := hg x hx y hy hEq
    rw [hxy, dist_self] at hdist
    linarith
  · by_cases hcard2 : X.card = d + 2
    · obtain ⟨u, hu, v, hv, huv, hduv⟩ := exists_non_diam_pair hD (by omega : d + 2 ≤ X.card)
      let Y := X.erase v
      have hY : Y.card ≤ d + 1 := by
        have : Y.card = X.card - 1 := Finset.card_erase_of_mem hv
        omega
      have huY : u ∈ Y := Finset.mem_erase.mpr ⟨huv, hu⟩
      obtain ⟨g, hg⟩ := exists_injOn_fin (d := d) Y hY
      let f : EuclideanSpace ℝ (Fin d) → Fin (d + 1) := fun x => if x = v then g u else g x
      refine ⟨f, fun x hx y hy hdist hEq => ?_⟩
      have hxy : x ≠ y := by
        intro h
        rw [h, dist_self] at hdist
        linarith
      by_cases hxv : x = v
      · have hyv : y ≠ v := fun h => hxy (hxv.trans h.symm)
        have hyY : y ∈ Y := Finset.mem_erase.mpr ⟨hyv, hy⟩
        simp only [f, if_pos hxv, if_neg hyv] at hEq
        have huy : u = y := hg u huY y hyY hEq
        rw [hxv, ← huy, dist_comm] at hdist
        exact hduv hdist
      · by_cases hyv : y = v
        · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxv, hx⟩
          simp only [f, if_neg hxv, if_pos hyv] at hEq
          have hxu : x = u := hg x hxY u huY hEq
          rw [hxu, hyv] at hdist
          exact hduv hdist
        · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxv, hx⟩
          have hyY : y ∈ Y := Finset.mem_erase.mpr ⟨hyv, hy⟩
          simp only [f, if_neg hxv, if_neg hyv] at hEq
          exact hxy (hg x hxY y hyY hEq)
    · have hcard3 : X.card = d + 3 := by omega
      by_cases htri : ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X,
          u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ dist u v ≠ D ∧ dist u w ≠ D ∧ dist v w ≠ D
      · obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, hduv, hduw, hdvw⟩ := htri
        let Y := (X.erase v).erase w
        have hw1 : w ∈ X.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hw⟩
        have hY : Y.card ≤ d + 1 := by
          have h1 := Finset.card_erase_of_mem hv
          have h2' : Y.card = (X.erase v).card - 1 := Finset.card_erase_of_mem hw1
          omega
        have huY : u ∈ Y := Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
        obtain ⟨g, hg⟩ := exists_injOn_fin (d := d) Y hY
        let f : EuclideanSpace ℝ (Fin d) → Fin (d + 1) :=
          fun x => if x = v ∨ x = w then g u else g x
        refine ⟨f, fun x hx y hy hdist hEq => ?_⟩
        have hxy : x ≠ y := by
          intro h
          rw [h, dist_self] at hdist
          linarith
        by_cases hxvw : x = v ∨ x = w
        · by_cases hyvw : y = v ∨ y = w
          · rcases hxvw with rfl | rfl <;> rcases hyvw with rfl | rfl
            · exact hxy rfl
            · exact hdvw hdist
            · rw [dist_comm] at hdist
              exact hdvw hdist
            · exact hxy rfl
          · have hyY : y ∈ Y := by
              push Not at hyvw
              exact Finset.mem_erase.mpr ⟨hyvw.2, Finset.mem_erase.mpr ⟨hyvw.1, hy⟩⟩
            simp only [f, if_pos hxvw, if_neg hyvw] at hEq
            have huy : u = y := hg u huY y hyY hEq
            rcases hxvw with rfl | rfl
            · rw [← huy, dist_comm] at hdist
              exact hduv hdist
            · rw [← huy, dist_comm] at hdist
              exact hduw hdist
        · by_cases hyvw : y = v ∨ y = w
          · have hxY : x ∈ Y := by
              push Not at hxvw
              exact Finset.mem_erase.mpr ⟨hxvw.2, Finset.mem_erase.mpr ⟨hxvw.1, hx⟩⟩
            simp only [f, if_neg hxvw, if_pos hyvw] at hEq
            have hxu : x = u := hg x hxY u huY hEq
            rcases hyvw with rfl | rfl
            · rw [hxu] at hdist
              exact hduv hdist
            · rw [hxu] at hdist
              exact hduw hdist
          · have hxY : x ∈ Y := by
              push Not at hxvw
              exact Finset.mem_erase.mpr ⟨hxvw.2, Finset.mem_erase.mpr ⟨hxvw.1, hx⟩⟩
            have hyY : y ∈ Y := by
              push Not at hyvw
              exact Finset.mem_erase.mpr ⟨hyvw.2, Finset.mem_erase.mpr ⟨hyvw.1, hy⟩⟩
            simp only [f, if_neg hxvw, if_neg hyvw] at hEq
            exact hxy (hg x hxY y hyY hEq)
      · by_cases hdisj : ∃ u₁ ∈ X, ∃ v₁ ∈ X, ∃ u₂ ∈ X, ∃ v₂ ∈ X,
            u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₂ ∧
            dist u₁ v₁ ≠ D ∧ dist u₂ v₂ ≠ D
        · obtain ⟨u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂,
            h12, h13, h14, h23, h24, h34, hd1, hd2⟩ := hdisj
          let Y := (X.erase v₁).erase v₂
          have hv₂_mem : v₂ ∈ X.erase v₁ := Finset.mem_erase.mpr ⟨h24.symm, hv₂⟩
          have hY : Y.card ≤ d + 1 := by
            have h1 := Finset.card_erase_of_mem hv₁
            have h2' : Y.card = (X.erase v₁).card - 1 := Finset.card_erase_of_mem hv₂_mem
            omega
          have hu₁Y : u₁ ∈ Y := Finset.mem_erase.mpr ⟨h14, Finset.mem_erase.mpr ⟨h12, hu₁⟩⟩
          have hu₂Y : u₂ ∈ Y := Finset.mem_erase.mpr ⟨h34, Finset.mem_erase.mpr ⟨h23.symm, hu₂⟩⟩
          obtain ⟨g, hg⟩ := exists_injOn_fin (d := d) Y hY
          let f : EuclideanSpace ℝ (Fin d) → Fin (d + 1) :=
            fun x => if x = v₁ then g u₁ else if x = v₂ then g u₂ else g x
          have hrep : ∀ z ∈ X, ∃ r ∈ Y, f z = g r ∧
              (r = z ∨ (z = v₁ ∧ r = u₁) ∨ (z = v₂ ∧ r = u₂)) := by
            intro z hz
            by_cases hz1 : z = v₁
            · exact ⟨u₁, hu₁Y, by simp only [f, if_pos hz1], Or.inr (Or.inl ⟨hz1, rfl⟩)⟩
            · by_cases hz2 : z = v₂
              · exact ⟨u₂, hu₂Y, by simp only [f, if_neg hz1, if_pos hz2], Or.inr (Or.inr ⟨hz2, rfl⟩)⟩
              · have hzY : z ∈ Y := Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩
                exact ⟨z, hzY, by simp only [f, if_neg hz1, if_neg hz2], Or.inl rfl⟩
          refine ⟨f, fun x hx y hy hdist hEq => ?_⟩
          have hxy : x ≠ y := by
            intro h
            rw [h, dist_self] at hdist
            linarith
          obtain ⟨rx, hrxY, hfx, hrx⟩ := hrep x hx
          obtain ⟨ry, hryY, hfy, hry⟩ := hrep y hy
          have hr_eq : rx = ry := hg rx hrxY ry hryY (hfx.symm.trans (hEq.trans hfy))
          subst hr_eq
          rcases hrx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hry with rfl | ⟨rfl, hru⟩ | ⟨rfl, hru⟩
          · exact hxy rfl
          · rw [hru] at hdist
            exact hd1 hdist
          · rw [hru] at hdist
            exact hd2 hdist
          · rw [dist_comm] at hdist
            exact hd1 hdist
          · exact hxy rfl
          · exact h13 hru
          · rw [dist_comm] at hdist
            exact hd2 hdist
          · exact h13 hru.symm
          · exact hxy rfl
        · exfalso
          obtain ⟨u, hu, v, hv, huv, hduv⟩ :=
            exists_non_diam_pair hD (by omega : d + 2 ≤ X.card)
          have hXu_card : d + 2 ≤ (X.erase u).card := by
            have := Finset.card_erase_of_mem hu
            omega
          obtain ⟨a, ha, b, hb, hab, hdab⟩ := exists_non_diam_pair hD hXu_card
          have haX : a ∈ X := Finset.mem_of_mem_erase ha
          have hau : a ≠ u := Finset.ne_of_mem_erase ha
          have hbX : b ∈ X := Finset.mem_of_mem_erase hb
          have hbu : b ≠ u := Finset.ne_of_mem_erase hb
          have hv_mem_ab : a = v ∨ b = v := by
            by_contra hnv
            push Not at hnv
            exact hdisj ⟨u, hu, v, hv, a, haX, b, hbX,
              huv, hau.symm, hbu.symm, hnv.1.symm, hnv.2.symm, hab, hduv, hdab⟩
          have hthird : ∃ c ∈ X, c ≠ u ∧ c ≠ v ∧ dist v c ≠ D := by
            rcases hv_mem_ab with rfl | rfl
            · exact ⟨b, hbX, hbu, hab.symm, hdab⟩
            · exact ⟨a, haX, hau, hab, by rwa [dist_comm]⟩
          obtain ⟨c, hcX, hcu, hcv, hdvc⟩ := hthird
          have hXv_card : d + 2 ≤ (X.erase v).card := by
            have := Finset.card_erase_of_mem hv
            omega
          obtain ⟨p, hp, q, hq, hpq, hdpq⟩ := exists_non_diam_pair hD hXv_card
          have hpX : p ∈ X := Finset.mem_of_mem_erase hp
          have hpv : p ≠ v := Finset.ne_of_mem_erase hp
          have hqX : q ∈ X := Finset.mem_of_mem_erase hq
          have hqv : q ≠ v := Finset.ne_of_mem_erase hq
          have hu_mem_pq : p = u ∨ q = u := by
            by_contra hnu
            push Not at hnu
            exact hdisj ⟨u, hu, v, hv, p, hpX, q, hqX,
              huv, hnu.1.symm, hnu.2.symm, hpv.symm, hqv.symm, hpq, hduv, hdpq⟩
          have hc_mem_pq : p = c ∨ q = c := by
            by_contra hnc
            push Not at hnc
            exact hdisj ⟨v, hv, c, hcX, p, hpX, q, hqX,
              hcv.symm, hpv.symm, hqv.symm, hnc.1.symm, hnc.2.symm, hpq, hdvc, hdpq⟩
          have hduc : dist u c ≠ D := by
            rcases hu_mem_pq with rfl | rfl <;> rcases hc_mem_pq with h1 | h2'
            · exact (hcu h1.symm).elim
            · rwa [← h2']
            · rw [← h1, dist_comm]
              exact hdpq
            · exact (hcu h2'.symm).elim
          exact htri ⟨u, hu, v, hv, c, hcX, huv, hcu.symm, hcv.symm, hduv, hduc, hdvc⟩

/-! ### Part (d): Well-separated two-distance theorem (`2 * a < b`) -/

private lemma well_separated_two_distance {d : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (h2a : 2 * a < b)
    (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
      ∀ x ∈ X, ∀ y ∈ X, dist x y = b → f x ≠ f y := by
  classical
  have htrans : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y ≤ a → dist y z ≤ a → dist x z ≤ a := by
    intro x hx y _ z hz hxy hyz
    have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
    have hlt : dist x z < b := by linarith
    by_cases hxz : x = z
    · rw [hxz, dist_self]
      linarith
    · rcases h2 x hx z hz hxz with hxa | hxb
      · linarith
      · linarith
  let C : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun x => X.filter (fun y => dist x y ≤ a)
  have hC_eq : ∀ x ∈ X, ∀ y ∈ X, C x = C y ↔ dist x y ≤ a := by
    intro x hx y hy
    constructor
    · intro hEq
      have hyC : y ∈ C y := Finset.mem_filter.mpr ⟨hy, by rw [dist_self]; linarith⟩
      rw [← hEq] at hyC
      exact (Finset.mem_filter.mp hyC).2
    · intro hxy
      ext z
      simp only [C, Finset.mem_filter]
      refine and_congr_right fun hz => ⟨fun hxz => ?_, fun hyz => ?_⟩
      · exact htrans y hy x hx z hz (by rwa [dist_comm]) hxz
      · exact htrans x hx y hy z hz hxy hyz
  let clusters : Finset (Finset (EuclideanSpace ℝ (Fin d))) := X.image C
  have hcl_nonempty : ∀ S ∈ clusters, ∃ x ∈ X, C x = S := by
    intro S hS
    exact Finset.mem_image.mp hS
  let rep : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun S => if h : ∃ x ∈ X, C x = S then Classical.choose h else 0
  have hrep_mem : ∀ S ∈ clusters, rep S ∈ X ∧ C (rep S) = S := by
    intro S hS
    have h : ∃ x ∈ X, C x = S := hcl_nonempty S hS
    simp only [rep, dif_pos h]
    exact Classical.choose_spec h
  have hrep_inj : ∀ S₁ ∈ clusters, ∀ S₂ ∈ clusters, rep S₁ = rep S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have h1 := (hrep_mem S₁ hS₁).2
    have h2' := (hrep_mem S₂ hS₂).2
    rw [← h1, ← h2', hEq]
  let R : Finset (EuclideanSpace ℝ (Fin d)) := clusters.image rep
  have hR_card : R.card = clusters.card :=
    Finset.card_image_of_injOn (fun S₁ hS₁ S₂ hS₂ hEq => hrep_inj S₁ hS₁ S₂ hS₂ hEq)
  have hR_equidist : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → dist x y = b := by
    intro x hx y hy hxy
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hy
    have h1 := hrep_mem S₁ hS₁
    have h2' := hrep_mem S₂ hS₂
    have hSne : S₁ ≠ S₂ := fun h => hxy (congrArg rep h)
    have hnotle : ¬ dist (rep S₁) (rep S₂) ≤ a := by
      intro hle
      have hCeq : C (rep S₁) = C (rep S₂) := (hC_eq _ h1.1 _ h2'.1).mpr hle
      exact hSne (h1.2.symm.trans (hCeq.trans h2'.2))
    rcases h2 _ h1.1 _ h2'.1 hxy with hda | hdb
    · exact (hnotle hda.le).elim
    · exact hdb
  have hcl_card : clusters.card ≤ d + 1 := by
    rw [← hR_card]
    exact equidistant_card_le R b (ha.trans hab) hR_equidist
  obtain ⟨g, hg⟩ := exists_injOn_fin (d := d) clusters hcl_card
  refine ⟨fun x => g (C x), fun x hx y hy hdist hEq => ?_⟩
  have hxcl : C x ∈ clusters := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hycl : C y ∈ clusters := Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hCxy : C x = C y := hg (C x) hxcl (C y) hycl hEq
  have hle : dist x y ≤ a := (hC_eq x hx y hy).mp hCxy
  linarith

/-! ### Normalization for `d + 2 ≤ X.card` -/

private lemma normalize_two_distance {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hcard : d + 2 ≤ X.card)
    {a b : ℝ} (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < b' ∧
      Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) = b' ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a' ∨ dist x y = b' := by
  have ha_occurs : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = a := by
    by_contra h
    push Not at h
    have hb_all : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = b := by
      intro x hx y hy hxy
      rcases h2 x hx y hy hxy with hda | hdb
      · exact (h x hx y hy hxy hda).elim
      · exact hdb
    have h2card : 2 ≤ X.card := by omega
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have hb_pos : 0 < b := by
      rw [← hb_all x₀ hx₀ y₀ hy₀ hne]
      exact dist_pos.mpr hne
    have hle := equidistant_card_le X b hb_pos hb_all
    omega
  have hb_occurs : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y = b := by
    by_contra h
    push Not at h
    have ha_all : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a := by
      intro x hx y hy hxy
      rcases h2 x hx y hy hxy with hda | hdb
      · exact hda
      · exact (h x hx y hy hxy hdb).elim
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have ha_pos : 0 < a := by
      rw [← ha_all x₀ hx₀ y₀ hy₀ hne]
      exact dist_pos.mpr hne
    have hle := equidistant_card_le X a ha_pos ha_all
    omega
  obtain ⟨xa, hxa, ya, hya, hnea, hda⟩ := ha_occurs
  obtain ⟨xb, hxb, yb, hyb, hneb, hdb⟩ := hb_occurs
  have ha_pos : 0 < a := by
    rw [← hda]
    exact dist_pos.mpr hnea
  have hb_pos : 0 < b := by
    rw [← hdb]
    exact dist_pos.mpr hneb
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have hle := equidistant_card_le X a ha_pos fun x hx y hy hxy => by
      rcases h2 x hx y hy hxy with h | h <;> exact h
    omega
  have hdiam_eq : ∀ u v : ℝ, 0 < u → u < v →
      (∃ x ∈ X, ∃ y ∈ X, dist x y = v) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = u ∨ dist x y = v) →
      Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) = v := by
    intro u v hu huv ⟨x₀, hx₀, y₀, hy₀, hd0⟩ h2'
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (hu.trans huv).le
      intro x hx y hy
      by_cases hxy : x = y
      · rw [hxy, dist_self]
        exact (hu.trans huv).le
      · rcases h2' x hx y hy hxy with h | h <;> linarith
    · rw [← hd0]
      exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx₀ hy₀
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · exact ⟨a, b, ha_pos, hab, hdiam_eq a b ha_pos hab ⟨xb, hxb, yb, hyb, hdb⟩ h2, h2⟩
  · have h2swap : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = b ∨ dist x y = a :=
      fun x hx y hy hxy => (h2 x hx y hy hxy).symm
    exact ⟨b, a, hb_pos, hba, hdiam_eq b a hb_pos hba ⟨xa, hxa, ya, hya, hda⟩ h2swap, h2swap⟩

/-! ### Reduction hypotheses and main theorem -/

def H1 : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), 6 ≤ X.card →
    ¬ ∃ a b : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 63 →
    ∀ X : Finset (EuclideanSpace ℝ (Fin d)), d + 4 ≤ X.card →
      ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 * a →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
        ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
          ∀ x ∈ X, ∀ y ∈ X, dist x y = b → f x ≠ f y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_03668.main := by
  intro h1 h2 d hd63 X hcard htwo
  by_cases hd0 : d = 0
  · subst hd0
    exact (dim_zero_vacuous X hcard).elim
  · by_cases hd1 : d = 1
    · subst hd1
      exact dim_one_borsuk X hcard
    · by_cases hsmall : X.card ≤ d + 3
      · exact small_set_borsuk X hcard hsmall
      · have hbig : d + 4 ≤ X.card := by omega
        by_cases hd2 : d = 2
        · subst hd2
          exact (h1 X hbig htwo).elim
        · have hd3 : 3 ≤ d := by omega
          obtain ⟨a0, b0, h2raw⟩ := htwo
          obtain ⟨a, b, ha, hab, hdiam, h2norm⟩ :=
            normalize_two_distance (by omega : d + 2 ≤ X.card) h2raw
          suffices hcol : ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
              ∀ x ∈ X, ∀ y ∈ X, dist x y = b → f x ≠ f y by
            obtain ⟨f, hf⟩ := hcol
            refine ⟨f, (partition_iff_diam_coloring hcard f).mpr ?_⟩
            rw [hdiam]
            exact hf
          by_cases hsep : 2 * a < b
          · exact well_separated_two_distance X ha hab hsep h2norm
          · exact h2 d hd3 hd63 X hbig a b ha hab (not_lt.mp hsep) h2norm

end OMA.R_arxiv_2511_03668_R1
