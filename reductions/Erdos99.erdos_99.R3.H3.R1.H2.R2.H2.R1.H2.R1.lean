import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1` of Stressed Quadrangulated Core

Credit: `@Stratkoss`

Unconditionally proves inside this file (zero `sorry`, standard axioms only):

1. **Exact Contact-Breaking Pinned-Rigidity Descent (`exists_pinned_rigid_representative`)**:
   Starting from any triangle-free configuration `A` with `D = diam(A) > 1`, iterating
   `p ↦ p + t * w(p)` along pinned first-order flexes `w` (vanishing on `V_D(A)`, orthogonal to
   every unit edge) that are non-constant on at least one unit edge strictly decreases `|E_1|`
   while preserving cardinality `n`, unit-separation, triangle-freeness, exact diameter `D`,
   the exact diametral vertex set `V_D`, and the count of vertices with near-degree `>= 6`.
   Strong induction on `|E_1|` yields a min-contact representative `A*` whose unit graph admits
   no pinned first-order flex that moves any unit edge.
2. **Zero Floating Unit Components & Pinned-Rigidity Rank-Nullity
   (`non_isolated_reaches_diam`, `comp_unit_edges_ge_four_unpinned`)**:
   In `A*`, every non-isolated connected component `C` of `G_1(A*)` intersects `V_D(A*)`
   (otherwise an infinitesimal rotation breaks all its edges), is 100% infinitesimally
   pinned-rigid (`ker R_pin(C) = {0}`), and satisfies the exact rank-nullity lower bound
   `4 * |C \ V_D(A*)| <= |E_1^{ord}(C)|`.
3. **Exact Farkas Equilibrium Stress & Stressed Component Diameter Bound
   (`farkas_equilibrium_stress`, `stressed_component_diam_ge`)**:
   Any min-contact diameter minimizer `A*` carries an exact static-equilibrium stress
   `(omega, lam)` with Virial identity `sum omega = D^2`. Every connected component `C_omega` of
   the stressed subgraph intersects `V_lam subset V_D(A*)` in at least two vertices separated by
   distance at least `(sqrt(2) - 1) * D`.

Splits `R3.H3.R1.H2.R2.H2.R1.H2` into two hypotheses:
- `H1`: **Planar Triangle-Free Outer-Walk & Short-Arc Turn Theorem**: any connected unit-separated
  triangle-free planar graph `C` with strictly exposed pins `B subset C` satisfying
  `4 * |C \ B| <= |E_1^{ord}(C)|` and `diam(B) >= (sqrt(2) - 1) * D` (`D >= 200`) has
  `|B| >= (sqrt(2) - 1) / 2 * D + 1` (matching our `O(sqrt(n))` upper bound to `Theta(sqrt(n))`)
  and admits three pins `a, b0, c in B` joined by a unit walk of `<= 8` steps in `C` with
  strictly positive exterior turn `<= 14 * pi / (|B| + 8) = O(1/D)`.
- `H2`: **Upgraded Pinned-Rigid Min-Contact Core** equipped with exact pinned rigidity,
  `Theta(sqrt(n))` exposed diametral pins, `4 * |C \ B| <= |E_1^{ord}(C)|`, Farkas stress with
  Virial identity, global second-order `(v, a)`-rigidity, and the `O(1/D)` short-arc exterior
  turn across `<= 8` unit steps.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1

/- ### Part 1: Exact Contact-Breaking Pinned-Rigidity Descent -/

lemma unitReach_symm {C : Finset ℝ²} {p q : ℝ²}
    (h : Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ dist x y = 1) p q) :
    Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ dist x y = 1) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, by rw [dist_comm]; exact hstep.2.2⟩ ih

lemma contact_breaking_step (B : Finset ℝ²) (hD_gt1 : 1 < diam (B : Set ℝ²))
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (w : ℝ² → ℝ²)
    (hpin : ∀ p ∈ B, (∃ q ∈ B, dist p q = diam (B : Set ℝ²)) → w p = 0)
    (horth : ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0)
    (hmov : ∃ p0 ∈ B, ∃ q0 ∈ B, dist p0 q0 = 1 ∧ w p0 ≠ w q0) :
    ∃ B' : Finset ℝ²,
      B'.card = B.card ∧
      (∀ p ∈ B', ∀ q ∈ B', p ≠ q → 1 ≤ dist p q) ∧
      diam (B' : Set ℝ²) = diam (B : Set ℝ²) ∧
      B'.filter (fun p => ∃ q ∈ B', dist p q = diam (B' : Set ℝ²)) =
        B.filter (fun p => ∃ q ∈ B, dist p q = diam (B : Set ℝ²)) ∧
      ((B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)).card <
        ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card ∧
      (¬ ∃ p ∈ B', ∃ q ∈ B', ∃ r ∈ B', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
      (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
        (B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card := by
  classical
  let D : ℝ := diam (B : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let f : ℝ → ℝ² → ℝ² := fun t p => p + t • w p
  have hcont_dist : ∀ p q : ℝ², Continuous (fun t : ℝ => dist (f t p) (f t q)) := by
    intro p q; dsimp only [f]; fun_prop
  have hev_gt1 : ∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    have h1 : 1 < dist (f 0 z.1) (f 0 z.2) := by simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Ioi.mem_nhds h1))
  have hev_ltD : ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    have h1 : dist (f 0 z.1) (f 0 z.2) < D := by simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Iio.mem_nhds h1))
  have hev_near : ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3 := by
    intro z hz
    have h1 : dist (f 0 z.1) (f 0 z.2) < 2 / Real.sqrt 3 := by
      simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Iio.mem_nhds h1))
  have fin_ev : ∀ (S : Finset (ℝ² × ℝ²)) (P : ℝ² × ℝ² → ℝ → Prop),
      (∀ z ∈ S, ∀ᶠ t : ℝ in 𝓝[>] 0, P z t) → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ S, P z t := by
    intro S P h
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ hz => (Finset.notMem_empty _ hz).elim
    | insert a s _ ih =>
      have ha := h a (Finset.mem_insert_self a s)
      have hs := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
      filter_upwards [ha, hs] with t hat hst z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hat
      · exact hst z hzs
  have hall1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2),
      1 < dist (f t z.1) (f t z.2) := fin_ev _ _ hev_gt1
  have hallD : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D),
      dist (f t z.1) (f t z.2) < D := fin_ev _ _ hev_ltD
  have hallN : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
      dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3 := fin_ev _ _ hev_near
  have ht_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  have hcomb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2), 1 < dist (f t z.1) (f t z.2)) ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D), dist (f t z.1) (f t z.2) < D) ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
        dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3) :=
    ht_pos_ev.and (hall1.and (hallD.and hallN))
  obtain ⟨t, ht_pos, hgt1, hltD, hnear⟩ := hcomb.exists
  let B' : Finset ℝ² := B.image (f t)
  have hunit_sq : ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 →
      dist (f t p) (f t q) ^ 2 = 1 + t ^ 2 * ‖w p - w q‖ ^ 2 := by
    intro p hp q hq hpq
    have hdiff : f t p - f t q = (p - q) + t • (w p - w q) := by
      dsimp only [f]; rw [smul_sub]; abel
    have hperp : ⟪p - q, w p - w q⟫_ℝ = 0 := horth p hp q hq hpq
    rw [dist_eq_norm, hdiff, norm_add_sq_real, inner_smul_right, hperp, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow, ← dist_eq_norm, hpq]
    ring
  have hsep_pair : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist (f t p) (f t q) := by
    intro p hp q hq hne
    have hle := hsep p hp q hq hne
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hgt1 (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)).le
    · have hsq := hunit_sq p hp q hq heq.symm
      nlinarith [sq_nonneg (t * ‖w p - w q‖), dist_nonneg (x := f t p) (y := f t q)]
  have hinj : Set.InjOn (f t) (B : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    have h1 := hsep_pair p hp q hq hne
    rw [heq, dist_self] at h1
    linarith
  have hcard : B'.card = B.card := Finset.card_image_of_injOn hinj
  have hsep' : ∀ p ∈ B', ∀ q ∈ B', p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact hsep_pair a ha b hb (fun hab => hne (by rw [hab]))
  have hfix_diam : ∀ p ∈ B, (∃ q ∈ B, dist p q = D) → f t p = p := by
    intro p hp hq
    dsimp only [f]
    rw [hpin p hp hq, smul_zero, add_zero]
  have hpair_diam_iff : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) = D ↔ dist p q = D := by
    intro p hp q hq
    constructor
    · intro heq
      have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
      rcases lt_or_eq_of_le hle with hlt | hEq
      · exfalso
        have := hltD (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)
        linarith
      · exact hEq
    · intro heq
      rw [hfix_diam p hp ⟨q, hq, heq⟩, hfix_diam q hq ⟨p, hp, by rw [dist_comm]; exact heq⟩]
      exact heq
  have hpair_leD : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) ≤ D := by
    intro p hp q hq
    have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact (hltD (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)).le
    · rw [(hpair_diam_iff p hp q hq).mpr hEq]
  have hex_diam : ∃ p ∈ B, ∃ q ∈ B, dist p q = D := by
    have hBne : B.Nonempty := by
      obtain ⟨p0, hp0, _⟩ := hmov; exact ⟨p0, hp0⟩
    have hprod_ne : (B ×ˢ B).Nonempty := hBne.product hBne
    obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ :=
      Finset.exists_max_image (B ×ˢ B) (fun z : ℝ² × ℝ² => dist z.1 z.2) hprod_ne
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq_mem
    have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
    have hge : D ≤ dist p q :=
      Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
        hpq_max (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
    exact ⟨p, hp, q, hq, le_antisymm hle hge⟩
  have hdiam' : diam (B' : Set ℝ²) = D := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le hD_pos.le fun x hx y hy => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact hpair_leD p hp q hq
    · obtain ⟨p, hp, q, hq, hpq⟩ := hex_diam
      calc D = dist (f t p) (f t q) := ((hpair_diam_iff p hp q hq).mpr hpq).symm
        _ ≤ diam (B' : Set ℝ²) := dist_le_diam_of_mem B'.finite_toSet.isBounded
            (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
  have hVD_eq : B'.filter (fun p => ∃ q ∈ B', dist p q = diam (B' : Set ℝ²)) =
      B.filter (fun p => ∃ q ∈ B, dist p q = D) := by
    ext x
    simp only [Finset.mem_filter, hdiam']
    constructor
    · rintro ⟨hx', y, hy', hxy⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy'
      have hpq : dist p q = D := (hpair_diam_iff p hp q hq).mp hxy
      rw [hfix_diam p hp ⟨q, hq, hpq⟩]
      exact ⟨hp, q, hq, hpq⟩
    · rintro ⟨hx, q, hq, hxq⟩
      have hfx : f t x = x := hfix_diam x hx ⟨q, hq, hxq⟩
      have hfq : f t q = q := hfix_diam q hq ⟨x, hx, by rw [dist_comm]; exact hxq⟩
      refine ⟨hfx ▸ Finset.mem_image_of_mem _ hx, q, hfq ▸ Finset.mem_image_of_mem _ hq, hxq⟩
  have hunit_back : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) = 1 → dist p q = 1 ∧ w p = w q := by
    intro p hp q hq h1
    have hne : p ≠ q := by
      intro heq; rw [heq, dist_self] at h1; norm_num at h1
    have hge := hsep p hp q hq hne
    rcases lt_or_eq_of_le hge with hlt | heq
    · exfalso
      have := hgt1 (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)
      linarith
    · refine ⟨heq.symm, ?_⟩
      have hsq := hunit_sq p hp q hq heq.symm
      rw [h1] at hsq
      have hprod0 : t ^ 2 * ‖w p - w q‖ ^ 2 = 0 := by linarith
      have hsq0 : ‖w p - w q‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left (sq_pos_of_pos ht_pos).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hE1_lt : ((B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)).card <
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card := by
    let gmap : ℝ² × ℝ² → ℝ² × ℝ² := fun z => (f t z.1, f t z.2)
    let E1 := (B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)
    let E1' := (B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)
    let S := E1.filter (fun z => w z.1 = w z.2)
    have hE1'_sub : E1' ⊆ S.image gmap := by
      intro z hz
      obtain ⟨hz_prod, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1_mem, hz2_mem⟩ := Finset.mem_product.mp hz_prod
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hz1_mem
      obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hz2_mem
      have hfpq : dist (f t p) (f t q) = 1 := by rw [hp_eq, hq_eq]; exact hz1
      obtain ⟨hpq1, hw_eq⟩ := hunit_back p hp q hq hfpq
      refine Finset.mem_image.mpr ⟨(p, q), ?_, Prod.ext hp_eq hq_eq⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq1⟩, hw_eq⟩
    have hS_ssub : S ⊂ E1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      obtain ⟨p0, hp0, q0, hq0, hpq0, hwne⟩ := hmov
      have hmemE1 : (p0, q0) ∈ E1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hq0⟩, hpq0⟩
      rw [← heq] at hmemE1
      exact hwne (Finset.mem_filter.mp hmemE1).2
    calc E1'.card ≤ (S.image gmap).card := Finset.card_le_card hE1'_sub
      _ ≤ S.card := Finset.card_image_le
      _ < E1.card := Finset.card_lt_card hS_ssub
  have htri' : ¬ ∃ p ∈ B', ∃ q ∈ B', ∃ r ∈ B', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
    rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact htri ⟨p, hp, q, hq, r, hr, (hunit_back p hp q hq hxy).1,
      (hunit_back q hq r hr hyz).1, (hunit_back p hp r hr hxz).1⟩
  have hnear_card : (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
      (B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card := by
    let P := B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
    let P' := B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
    have himg_sub : P.image (f t) ⊆ P' := by
      intro x hx
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpB, hdeg6⟩ := Finset.mem_filter.mp hpP
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpB, ?_⟩
      let N := (B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
      let N' := (B'.erase (f t p)).filter (fun q => dist (f t p) q < 2 / Real.sqrt 3)
      have hN_sub : N.image (f t) ⊆ N' := by
        intro y hy
        obtain ⟨q, hqN, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hq_er, hlt⟩ := Finset.mem_filter.mp hqN
        obtain ⟨hqp_ne, hqB⟩ := Finset.mem_erase.mp hq_er
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun heq => hqp_ne (hinj hqB hpB heq), Finset.mem_image_of_mem _ hqB⟩, ?_⟩
        exact hnear (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpB, hqB⟩, hlt⟩)
      have hinjN : Set.InjOn (f t) (N : Set ℝ²) := hinj.mono (by
        intro q hq; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2)
      calc 6 ≤ N.card := hdeg6
        _ = (N.image (f t)).card := (Finset.card_image_of_injOn hinjN).symm
        _ ≤ N'.card := Finset.card_le_card hN_sub
    have hinjP : Set.InjOn (f t) (P : Set ℝ²) := hinj.mono (by
      intro p hp; exact (Finset.mem_filter.mp hp).1)
    calc P.card = (P.image (f t)).card := (Finset.card_image_of_injOn hinjP).symm
      _ ≤ P'.card := Finset.card_le_card himg_sub
  exact ⟨B', hcard, hsep', hdiam', hVD_eq, hE1_lt, htri', hnear_card⟩

lemma exists_pinned_rigid_representative (A : Finset ℝ²) (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) :
    ∃ A' : Finset ℝ²,
      A'.card = A.card ∧
      (∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q) ∧
      diam (A' : Set ℝ²) = diam (A : Set ℝ²) ∧
      A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) =
        A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) ∧
      (¬ ∃ p ∈ A', ∃ q ∈ A', ∃ r ∈ A', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
      (A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
        (A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ∧
      (∀ w : ℝ² → ℝ²,
        (∀ p ∈ A', (∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) → w p = 0) →
        (∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
        ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q) := by
  classical
  suffices h : ∀ k : ℕ, ∀ B : Finset ℝ²,
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card = k →
      1 < diam (B : Set ℝ²) →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
      (¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
      ∃ A' : Finset ℝ²,
        A'.card = B.card ∧
        (∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q) ∧
        diam (A' : Set ℝ²) = diam (B : Set ℝ²) ∧
        A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) =
          B.filter (fun p => ∃ q ∈ B, dist p q = diam (B : Set ℝ²)) ∧
        (¬ ∃ p ∈ A', ∃ q ∈ A', ∃ r ∈ A', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
        (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
          (A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ∧
        (∀ w : ℝ² → ℝ²,
          (∀ p ∈ A', (∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) → w p = 0) →
          (∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
          ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q) by
    exact h _ A rfl hD_gt1 hsep htri
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hk hBD hBsep hBtri
    by_cases hrigid : ∀ w : ℝ² → ℝ²,
        (∀ p ∈ B, (∃ q ∈ B, dist p q = diam (B : Set ℝ²)) → w p = 0) →
        (∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
        ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → w p = w q
    · exact ⟨B, rfl, hBsep, rfl, rfl, hBtri, le_rfl, hrigid⟩
    · push_neg at hrigid
      obtain ⟨w, hpin, horth, p0, hp0, q0, hq0, hpq0, hwne⟩ := hrigid
      obtain ⟨B', hcard', hsep', hdiam', hVD', hlt', htri', hnear'⟩ :=
        contact_breaking_step B hBD hBsep hBtri w hpin horth ⟨p0, hp0, q0, hq0, hpq0, hwne⟩
      rw [hk] at hlt'
      obtain ⟨A', hcardA, hsepA, hdiamA, hVDA, htriA, hnearA, hrigidA⟩ :=
        ih _ hlt' B' rfl (by rw [hdiam']; exact hBD) hsep' htri'
      exact ⟨A', hcardA.trans hcard', hsepA, hdiamA.trans hdiam', hVDA.trans hVD', htriA,
        le_trans hnear' hnearA, hrigidA⟩

/- ### Part 2: Zero Floating Unit Components & Pinned-Rigidity Rank-Nullity -/

lemma non_isolated_reaches_diam (A : Finset ℝ²)
    (hrigid : ∀ w : ℝ² → ℝ²,
      (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q)
    (p0 : ℝ²) (hp0 : p0 ∈ A) (q0 : ℝ²) (hq0 : q0 ∈ A) (hpq0 : dist p0 q0 = 1) :
    ∃ d ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 d ∧
      ∃ r ∈ A, dist d r = diam (A : Set ℝ²) := by
  classical
  by_contra! hno
  let C : Finset ℝ² := A.filter (fun p =>
    Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 p)
  let perp : ℝ² → ℝ² := fun z => WithLp.toLp 2 ![-z 1, z 0]
  let w : ℝ² → ℝ² := fun x => if x ∈ C then perp (x - p0) else 0
  have hpin : ∀ p ∈ A, (∃ r ∈ A, dist p r = diam (A : Set ℝ²)) → w p = 0 := by
    intro p hp ⟨r, hr, hpr⟩
    have hpC : p ∉ C := fun hmem => hno p hp (Finset.mem_filter.mp hmem).2 r hr hpr
    simp [w, hpC]
  have horth : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0 := by
    intro p hp q hq hpq
    by_cases hpC : p ∈ C
    · have hqC : q ∈ C := Finset.mem_filter.mpr ⟨hq,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hpC).2 ⟨hp, hq, hpq⟩⟩
      have hdiff : w p - w q = perp (p - q) := by
        simp only [w, hpC, hqC, ↓reduceIte]
        ext i; fin_cases i <;> simp [perp] <;> ring
      rw [hdiff, EuclideanSpace.inner_eq_star_dotProduct]
      simp [perp, dotProduct, Fin.sum_univ_two]; ring
    · have hqC : q ∉ C := fun hmem => hpC (Finset.mem_filter.mpr ⟨hp,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hmem).2
          ⟨hq, hp, by rw [dist_comm]; exact hpq⟩⟩)
      simp [w, hpC, hqC]
  have heq := hrigid w hpin horth p0 hp0 q0 hq0 hpq0
  have hp0C : p0 ∈ C := Finset.mem_filter.mpr ⟨hp0, Relation.ReflTransGen.refl⟩
  have hq0C : q0 ∈ C := Finset.mem_filter.mpr ⟨hq0,
    Relation.ReflTransGen.single ⟨hp0, hq0, hpq0⟩⟩
  simp only [w, hp0C, hq0C, ↓reduceIte, sub_self] at heq
  have h0 := congrArg (fun v : ℝ² => v 0) heq
  have h1 := congrArg (fun v : ℝ² => v 1) heq
  simp [perp] at h0 h1
  have hqp : q0 = p0 := by
    ext i; fin_cases i
    · change q0 0 = p0 0; linarith
    · change q0 1 = p0 1; linarith
  rw [hqp, dist_self] at hpq0
  norm_num at hpq0

lemma comp_pinned_flex_eq_zero (A C : Finset ℝ²)
    (hrigid : ∀ w : ℝ² → ℝ²,
      (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q)
    (p0 : ℝ²) (hp0 : p0 ∈ A) (q0 : ℝ²) (hq0 : q0 ∈ A) (hpq0 : dist p0 q0 = 1)
    (hC : ∀ p, p ∈ C ↔ p ∈ A ∧ Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 p) :
    ∀ w : ℝ² → ℝ²,
      (∀ p ∈ C, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ C, ∀ q ∈ C, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ C, w p = 0 := by
  classical
  intro w hpin hedge
  let w' : ℝ² → ℝ² := fun x => if x ∈ C then w x else 0
  have hpin' : ∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w' p = 0 := by
    intro p _ hdiam
    by_cases hpC : p ∈ C
    · simp only [w', hpC, ↓reduceIte]
      exact hpin p hpC hdiam
    · simp [w', hpC]
  have horth' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w' p - w' q⟫_ℝ = 0 := by
    intro p hp q hq hpq
    by_cases hpC : p ∈ C
    · have hqC : q ∈ C := (hC q).mpr ⟨hq,
        Relation.ReflTransGen.tail ((hC p).mp hpC).2 ⟨hp, hq, hpq⟩⟩
      simp only [w', hpC, hqC, ↓reduceIte]
      exact hedge p hpC q hqC hpq
    · have hqC : q ∉ C := fun hmem => hpC ((hC p).mpr ⟨hp,
        Relation.ReflTransGen.tail ((hC q).mp hmem).2
          ⟨hq, hp, by rw [dist_comm]; exact hpq⟩⟩)
      simp [w', hpC, hqC]
  have hconst_reach : ∀ x y,
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b = 1) x y → w' x = w' y := by
    intro x y hreach
    induction hreach with
    | refl => rfl
    | tail _ hstep ih =>
      exact ih.trans (hrigid w' hpin' horth' _ hstep.1 _ hstep.2.1 hstep.2.2)
  obtain ⟨d, hdA, hd_reach, hd_diam⟩ := non_isolated_reaches_diam A hrigid p0 hp0 q0 hq0 hpq0
  have hwd : w' d = 0 := hpin' d hdA hd_diam
  intro p hpC
  have hp_reach := ((hC p).mp hpC).2
  have h3 : w' p = 0 := (hconst_reach p0 p hp_reach).symm.trans ((hconst_reach p0 d hd_reach).trans hwd)
  simpa [w', hpC] using h3

lemma comp_unit_edges_ge_four_unpinned (A C B : Finset ℝ²)
    (hrigid : ∀ w : ℝ² → ℝ²,
      (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q)
    (p0 : ℝ²) (hp0 : p0 ∈ A) (q0 : ℝ²) (hq0 : q0 ∈ A) (hpq0 : dist p0 q0 = 1)
    (hC : ∀ p, p ∈ C ↔ p ∈ A ∧ Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 p)
    (hB : ∀ p, p ∈ B ↔ p ∈ C ∧ ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) :
    4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card := by
  classical
  let I : Finset ℝ² := C \ B
  let EC : Finset (ℝ² × ℝ²) := (C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)
  let lex : ℝ² × ℝ² → Prop := fun z => z.1 0 < z.2 0 ∨ (z.1 0 = z.2 0 ∧ z.1 1 < z.2 1)
  let Epos : Finset (ℝ² × ℝ²) := EC.filter lex
  let Eneg : Finset (ℝ² × ℝ²) := EC.filter (fun z => ¬ lex z)
  have hE_part : EC.card = Epos.card + Eneg.card := by
    have hdisj : Disjoint Epos Eneg := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Epos ∪ Eneg = EC := by
      ext z; simp only [Epos, Eneg, Finset.mem_union, Finset.mem_filter]
      by_cases h : lex z <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hE_symm : Epos.card = Eneg.card := by
    refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzEC, hlex⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_prod, hz1⟩ := Finset.mem_filter.mp hzEC
      obtain ⟨hz1C, hz2C⟩ := Finset.mem_product.mp hz_prod
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz2C, hz1C⟩, by rw [dist_comm]; exact hz1⟩, ?_⟩
      intro hrev
      rcases hlex with h | ⟨heq, h⟩ <;> rcases hrev with h' | ⟨heq', h'⟩ <;> linarith
    · intro z1 _ z2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro z hz
      obtain ⟨hzEC, hnlex⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_prod, hz1⟩ := Finset.mem_filter.mp hzEC
      obtain ⟨hz1C, hz2C⟩ := Finset.mem_product.mp hz_prod
      have hne : z.1 ≠ z.2 := by intro h; rw [h, dist_self] at hz1; norm_num at hz1
      have hlex_rev : lex (z.2, z.1) := by
        dsimp only [lex] at hnlex ⊢
        rcases lt_trichotomy (z.2 0) (z.1 0) with hlt | heq0 | hgt
        · exact Or.inl hlt
        · right
          refine ⟨heq0, ?_⟩
          rcases lt_trichotomy (z.2 1) (z.1 1) with hlt1 | heq1 | hgt1
          · exact hlt1
          · exfalso; apply hne; ext i; fin_cases i
            · exact heq0.symm
            · exact heq1.symm
          · exfalso; exact hnlex (Or.inr ⟨heq0.symm, hgt1⟩)
        · exfalso; exact hnlex (Or.inl hgt)
      refine ⟨(z.2, z.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz2C, hz1C⟩, by rw [dist_comm]; exact hz1⟩, hlex_rev⟩, rfl⟩
  let extW : (I → ℝ²) → (ℝ² → ℝ²) := fun f x => if h : x ∈ I then f ⟨x, h⟩ else 0
  let R : (I → ℝ²) →ₗ[ℝ] (Epos → ℝ) :=
    { toFun := fun f e => ⟪e.1.1 - e.1.2, extW f e.1.1 - extW f e.1.2⟫_ℝ
      map_add' := fun f g => by
        ext e
        have h1 : ∀ x, extW (f + g) x = extW f x + extW g x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.add_apply, h1]
        rw [show extW f e.1.1 + extW g e.1.1 - (extW f e.1.2 + extW g e.1.2) =
          (extW f e.1.1 - extW f e.1.2) + (extW g e.1.1 - extW g e.1.2) by abel, inner_add_right]
      map_smul' := fun c f => by
        ext e
        have h1 : ∀ x, extW (c • f) x = c • extW f x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, h1]
        rw [← smul_sub, inner_smul_right] }
  have hR_inj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hzero := comp_pinned_flex_eq_zero A C hrigid p0 hp0 q0 hq0 hpq0 hC (extW f)
      (by
        intro p hpC hdiam
        have hpB : p ∈ B := (hB p).mpr ⟨hpC, hdiam⟩
        have hpI : p ∉ I := fun h => (Finset.mem_sdiff.mp h).2 hpB
        simp [extW, hpI])
      (by
        intro p hpC q hqC hpq
        have hmemEC : (p, q) ∈ EC :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpC, hqC⟩, hpq⟩
        by_cases hlex : lex (p, q)
        · have he : (p, q) ∈ Epos := Finset.mem_filter.mpr ⟨hmemEC, hlex⟩
          exact congrFun hf ⟨(p, q), he⟩
        · have hne : p ≠ q := by intro h; rw [h, dist_self] at hpq; norm_num at hpq
          have hlex_rev : lex (q, p) := by
            dsimp only [lex] at hlex ⊢
            rcases lt_trichotomy (q 0) (p 0) with hlt | heq0 | hgt
            · exact Or.inl hlt
            · right
              refine ⟨heq0, ?_⟩
              rcases lt_trichotomy (q 1) (p 1) with hlt1 | heq1 | hgt1
              · exact hlt1
              · exfalso; apply hne; ext i; fin_cases i
                · exact heq0.symm
                · exact heq1.symm
              · exfalso; exact hlex (Or.inr ⟨heq0.symm, hgt1⟩)
            · exfalso; exact hlex (Or.inl hgt)
          have he : (q, p) ∈ Epos := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hqC, hpC⟩, by rw [dist_comm]; exact hpq⟩, hlex_rev⟩
          have h0 : ⟪q - p, extW f q - extW f p⟫_ℝ = 0 := congrFun hf ⟨(q, p), he⟩
          rw [show p - q = -(q - p) by abel, show extW f p - extW f q = -(extW f q - extW f p) by abel,
            inner_neg_left, inner_neg_right, neg_neg]
          exact h0)
    ext x
    have hxC : x.1 ∈ C := (Finset.mem_sdiff.mp x.2).1
    have h0 := hzero x.1 hxC
    simp [extW, x.2] at h0
    rw [h0]; rfl
  have hrank : Module.finrank ℝ (I → ℝ²) ≤ Module.finrank ℝ (Epos → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hR_inj
  have hdim_dom : Module.finrank ℝ (I → ℝ²) = 2 * I.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_euclideanSpace_fin]
    ring
  have hdim_cod : Module.finrank ℝ (Epos → ℝ) = Epos.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [hdim_dom, hdim_cod] at hrank
  dsimp only [I, EC] at hrank hE_part
  omega

/- ### Part 3: Exact Farkas Equilibrium Stress & Stressed Component Diameter Bound -/

lemma primal_from_second_order (A : Finset ℝ²) (hD_pos : 0 < diam (A : Set ℝ²))
    (hrigid2 : ∀ v a : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 < ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ)) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧
        (0 < ⟪p - q, v p - v q⟫_ℝ ∨
          (⟪p - q, v p - v q⟫_ℝ = 0 ∧ 0 ≤ ‖v p - v q‖ ^ 2 + ⟪p - q, a p - a q⟫_ℝ))) :
    ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
  classical
  intro v hv
  by_contra! hneg
  let W : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z =>
    dist z.1 z.2 = diam (A : Set ℝ²) ∧ (∃ u ∈ A, dist z.1 u = 1) ∧ (∃ w ∈ A, dist z.2 w = 1))
  have hneg_W : ∀ z ∈ W, ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ < 0 := by
    intro z hz
    obtain ⟨hz_prod, hzD, hzu, hzw⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz_prod
    exact hneg z.1 hz1 z.2 hz2 hzu hzw hzD
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ W, ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ + δ * diam (A : Set ℝ²) ^ 2 < 0 := by
    by_cases hW : W.Nonempty
    · obtain ⟨z0, hz0, hz0_max⟩ :=
        Finset.exists_max_image W (fun z => ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ) hW
      have hm_neg : ⟪z0.1 - z0.2, v z0.1 - v z0.2⟫_ℝ < 0 := hneg_W z0 hz0
      let δ : ℝ := (-⟪z0.1 - z0.2, v z0.1 - v z0.2⟫_ℝ) / (2 * diam (A : Set ℝ²) ^ 2)
      refine ⟨δ, div_pos (by linarith) (by positivity), fun z hz => ?_⟩
      have hle := hz0_max z hz
      have hmul : δ * diam (A : Set ℝ²) ^ 2 = -⟪z0.1 - z0.2, v z0.1 - v z0.2⟫_ℝ / 2 := by
        dsimp only [δ]; field_simp [hD_pos.ne']
      linarith
    · exact ⟨1, zero_lt_one, fun z hz => (hW ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
  let v' : ℝ² → ℝ² := fun p => v p + δ • p
  have hv'_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < ⟪p - q, v' p - v' q⟫_ℝ ∨
      (⟪p - q, v' p - v' q⟫_ℝ = 0 ∧ 0 < ‖v' p - v' q‖ ^ 2 + ⟪p - q, (0 : ℝ²) - 0⟫_ℝ) := by
    intro p hp q hq hpq
    left
    have hdiff : v' p - v' q = (v p - v q) + δ • (p - q) := by
      dsimp only [v']; rw [smul_sub]; abel
    rw [hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq]
    linarith [hv p hp q hq hpq]
  obtain ⟨p, hp, q, hq, hpu, hqw, hpqD, hcond⟩ := hrigid2 v' (fun _ => 0) hv'_unit
  have hmemW : (p, q) ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpqD, hpu, hqw⟩
  have hlt := hδ_lt (p, q) hmemW
  have hdiff : v' p - v' q = (v p - v q) + δ • (p - q) := by
    dsimp only [v']; rw [smul_sub]; abel
  have hval : ⟪p - q, v' p - v' q⟫_ℝ = ⟪p - q, v p - v q⟫_ℝ + δ * diam (A : Set ℝ²) ^ 2 := by
    rw [hdiff, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hpqD]
  rcases hcond with hpos | ⟨hzero, _⟩ <;> linarith

lemma farkas_equilibrium_stress (A : Finset ℝ²) (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hprimal : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) :
    ∃ ω lam : ℝ² → ℝ² → ℝ,
      (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
        dist p q = diam (A : Set ℝ²) ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
      (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
      (∑ p ∈ A, ∑ q ∈ A, ω p q = diam (A : Set ℝ²) ^ 2) ∧
      (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  let U : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)
  let W : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z =>
    dist z.1 z.2 = D ∧ (∃ u ∈ A, dist z.1 u = 1) ∧ (∃ w ∈ A, dist z.2 w = 1))
  have hW_ne : W.Nonempty := by
    obtain ⟨p0, hp0, q0, hq0, hp0u, hq0w, hpq0, _⟩ :=
      hprimal (fun _ => 0) (fun p _ q _ _ => by simp)
    exact ⟨(p0, q0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hq0⟩, hpq0, hp0u, hq0w⟩⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨⟨p0, q0⟩, hmem⟩ := hW_ne
    obtain ⟨hpq_prod, _, ⟨u0, hu0, hpu0⟩, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hp0, _⟩ := Finset.mem_product.mp hpq_prod
    exact ⟨(p0, u0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hu0⟩, hpu0⟩⟩
  let g : ℝ² → ℝ² → ℝ² → ℝ² := fun a b p =>
    (if a = p then a - b else 0) + (if b = p then b - a else 0)
  have hg_inner : ∀ a ∈ A, ∀ b ∈ A, ∀ v : ℝ² → ℝ²,
      ∑ p ∈ A, ⟪g a b p, v p⟫_ℝ = ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb v
    have hsplit : ∀ p ∈ A, ⟪g a b p, v p⟫_ℝ =
        (if a = p then ⟪a - b, v p⟫_ℝ else 0) + (if b = p then ⟪b - a, v p⟫_ℝ else 0) := by
      intro p _; dsimp only [g]; rw [inner_add_left]
      by_cases hap : a = p <;> by_cases hbp : b = p <;> simp [hap, hbp]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq A a,
      Finset.sum_ite_eq A b, if_pos ha, if_pos hb,
      show b - a = -(a - b) by abel, inner_neg_left, inner_sub_right]
    ring
  let F : ((U → ℝ) × (W → ℝ)) → ℝ² → ℝ² := fun x p =>
    (∑ e : U, x.1 e • g e.1.1 e.1.2 p) - (∑ d : W, x.2 d • g d.1.1 d.1.2 p)
  have hF_inner : ∀ (x : (U → ℝ) × (W → ℝ)) (v : ℝ² → ℝ²),
      ∑ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪e.1.1 - e.1.2, v e.1.1 - v e.1.2⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪d.1.1 - d.1.2, v d.1.1 - v d.1.2⟫_ℝ) := by
    intro x v
    have hterm : ∀ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪g e.1.1 e.1.2 p, v p⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪g d.1.1 d.1.2 p, v p⟫_ℝ) := by
      intro p _; dsimp only [F]; rw [inner_sub_left, sum_inner, sum_inner]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_; rw [inner_smul_left]; simp
      · refine Finset.sum_congr rfl fun d _ => ?_; rw [inner_smul_left]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨he1, he2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp e.2).1
      rw [hg_inner e.1.1 he1 e.1.2 he2 v]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp d.2).1
      rw [hg_inner d.1.1 hd1 d.1.2 hd2 v]
  let S : Set ((U → ℝ) × (W → ℝ)) :=
    {x | (∀ e, 0 ≤ x.1 e) ∧ (∑ e : U, x.1 e = D ^ 2) ∧
         (∀ d, 0 ≤ x.2 d) ∧ (∑ d : W, x.2 d = 1)}
  have hS_compact : IsCompact S := by
    let B1 : Set (U → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (D ^ 2))
    let B2 : Set (W → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
    have hB_compact : IsCompact (B1 ×ˢ B2) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hS_sub : S ⊆ B1 ×ˢ B2 := by
      intro x hx
      refine ⟨fun e _ => ⟨hx.1 e, ?_⟩, fun d _ => ⟨hx.2.2.1 d, ?_⟩⟩
      · calc x.1 e ≤ ∑ e' : U, x.1 e' :=
              Finset.single_le_sum (fun e' _ => hx.1 e') (Finset.mem_univ e)
          _ = D ^ 2 := hx.2.1
      · calc x.2 d ≤ ∑ d' : W, x.2 d' :=
              Finset.single_le_sum (fun d' _ => hx.2.2.1 d') (Finset.mem_univ d)
          _ = 1 := hx.2.2.2
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ e, 0 ≤ x.1 e} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun e : U =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop)
      have h2 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ e : U, x.1 e = D ^ 2} :=
        isClosed_eq (continuous_finset_sum _ fun e _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop) continuous_const
      have h3 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ d, 0 ≤ x.2 d} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun d : W =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop)
      have h4 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ d : W, x.2 d = 1} :=
        isClosed_eq (continuous_finset_sum _ fun d _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hB_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨e0, he0⟩ := hU_ne
    obtain ⟨d0, hd0⟩ := hW_ne
    refine ⟨(fun e => if e = ⟨e0, he0⟩ then D ^ 2 else 0,
      fun d => if d = ⟨d0, hd0⟩ then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro e; dsimp only; split_ifs <;> linarith
    · simp
    · intro d; dsimp only; split_ifs <;> norm_num
    · simp
  let Φ : ((U → ℝ) × (W → ℝ)) → ℝ := fun x => ∑ p ∈ A, ‖F x p‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sum _ fun p _ => Continuous.pow (Continuous.norm ?_) 2
    dsimp only [F]
    refine Continuous.sub ?_ ?_
    · exact continuous_finset_sum _ fun e _ =>
        ((continuous_apply e).comp continuous_fst).smul continuous_const
    · exact continuous_finset_sum _ fun d _ =>
        ((continuous_apply d).comp continuous_snd).smul continuous_const
  obtain ⟨x0, hx0S, hx0_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hΦ0_nonneg : 0 ≤ Φ x0 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hΦ0_eq_zero : Φ x0 = 0 := by
    by_contra hne0
    have hΦ0_pos : 0 < Φ x0 := lt_of_le_of_ne hΦ0_nonneg (Ne.symm hne0)
    have hproj : ∀ x ∈ S, Φ x0 ≤ ∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ := by
      intro x hxS
      by_contra! hlt
      let B_val : ℝ := ∑ p ∈ A, ⟪F x0 p, F x p - F x0 p⟫_ℝ
      let A_val : ℝ := ∑ p ∈ A, ‖F x p - F x0 p‖ ^ 2
      have hB_neg : B_val < 0 := by
        have hrew : B_val = (∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ) - Φ x0 := by
          dsimp only [B_val, Φ]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have hA_nonneg : 0 ≤ A_val := Finset.sum_nonneg fun p _ => sq_nonneg _
      let t : ℝ := min 1 ((-B_val) / (A_val + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_frac : t ≤ (-B_val) / (A_val + 1) := min_le_right _ _
      let xt : (U → ℝ) × (W → ℝ) :=
        (fun e => (1 - t) * x0.1 e + t * x.1 e, fun d => (1 - t) * x0.2 d + t * x.2 d)
      have hxt_mem : xt ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e; exact add_nonneg (mul_nonneg (by linarith) (hx0S.1 e)) (mul_nonneg ht_pos.le (hxS.1 e))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.1, hxS.2.1]; ring
        · intro d; exact add_nonneg (mul_nonneg (by linarith) (hx0S.2.2.1 d)) (mul_nonneg ht_pos.le (hxS.2.2.1 d))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.2.2, hxS.2.2.2]; ring
      have hF_lin : ∀ p, F xt p = F x0 p + t • (F x p - F x0 p) := by
        intro p; dsimp only [F, xt]
        have hs1 : ∑ e : U, ((1 - t) * x0.1 e + t * x.1 e) • g e.1.1 e.1.2 p =
            (1 - t) • (∑ e : U, x0.1 e • g e.1.1 e.1.2 p) +
            t • (∑ e : U, x.1 e • g e.1.1 e.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_; rw [add_smul, mul_smul, mul_smul]
        have hs2 : ∑ d : W, ((1 - t) * x0.2 d + t * x.2 d) • g d.1.1 d.1.2 p =
            (1 - t) • (∑ d : W, x0.2 d • g d.1.1 d.1.2 p) +
            t • (∑ d : W, x.2 d • g d.1.1 d.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_; rw [add_smul, mul_smul, mul_smul]
        simp only [hs1, hs2, sub_smul, one_smul, smul_sub]; abel
      have hΦ_exp : Φ xt = Φ x0 + 2 * t * B_val + t ^ 2 * A_val := by
        dsimp only [Φ, B_val, A_val]
        have hterm : ∀ p ∈ A, ‖F xt p‖ ^ 2 =
            ‖F x0 p‖ ^ 2 + 2 * t * ⟪F x0 p, F x p - F x0 p⟫_ℝ + t ^ 2 * ‖F x p - F x0 p‖ ^ 2 := by
          intro p _; rw [hF_lin p, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hmin_le : Φ x0 ≤ Φ xt := hx0_min hxt_mem
      have htA : t * A_val ≤ -B_val := by
        have h1 : t * (A_val + 1) ≤ -B_val := (le_div_iff₀ (by linarith)).mp ht_le_frac
        nlinarith
      nlinarith
    have hpair_bd : ∀ e : U, ∀ d : W,
        Φ x0 ≤ D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ -
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by
      intro e d
      let xed : (U → ℝ) × (W → ℝ) :=
        (fun e' => if e' = e then D ^ 2 else 0, fun d' => if d' = d then 1 else 0)
      have hxed_mem : xed ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e'; dsimp only [xed]; split_ifs <;> linarith
        · dsimp only [xed]; simp
        · intro d'; dsimp only [xed]; split_ifs <;> norm_num
        · dsimp only [xed]; simp
      have hp := hproj xed hxed_mem
      have hcomm : ∑ p ∈ A, ⟪F x0 p, F xed p⟫_ℝ = ∑ p ∈ A, ⟪F xed p, F x0 p⟫_ℝ :=
        Finset.sum_congr rfl fun p _ => real_inner_comm _ _
      rw [hcomm, hF_inner xed (F x0)] at hp
      have hs1 : ∑ e' : U, xed.1 e' * ⟪e'.1.1 - e'.1.2, F x0 e'.1.1 - F x0 e'.1.2⟫_ℝ =
          D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ := by dsimp only [xed]; simp
      have hs2 : ∑ d' : W, xed.2 d' * ⟪d'.1.1 - d'.1.2, F x0 d'.1.1 - F x0 d'.1.2⟫_ℝ =
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by dsimp only [xed]; simp
      rw [hs1, hs2] at hp; exact hp
    let valU : ℝ² × ℝ² → ℝ := fun z => ⟪z.1 - z.2, F x0 z.1 - F x0 z.2⟫_ℝ
    obtain ⟨e_min, he_min, hminU⟩ := Finset.exists_min_image U valU hU_ne
    let m : ℝ := valU e_min
    let v : ℝ² → ℝ² := fun p => F x0 p - m • p
    have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
      intro p hp q hq hpq
      have hle : m ≤ valU (p, q) := hminU (p, q)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
      have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
        dsimp only [v]; rw [smul_sub]; abel
      rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq]
      change m ≤ ⟪p - q, F x0 p - F x0 q⟫_ℝ at hle; nlinarith
    obtain ⟨p, hp, q, hq, hpu, hqw, hpqD, hge⟩ := hprimal v hv_unit
    have hd_mem : (p, q) ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpqD, hpu, hqw⟩
    have hbd := hpair_bd ⟨e_min, he_min⟩ ⟨(p, q), hd_mem⟩
    have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
      dsimp only [v]; rw [smul_sub]; abel
    rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, hpqD] at hge
    change Φ x0 ≤ D ^ 2 * m - ⟪p - q, F x0 p - F x0 q⟫_ℝ at hbd; linarith
  have hF0_zero : ∀ p ∈ A, F x0 p = 0 := by
    intro p hp
    have hsq0 : ‖F x0 p‖ ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun q => ‖F x0 q‖ ^ 2) (fun q _ => sq_nonneg _) hp
      have hge : 0 ≤ ‖F x0 p‖ ^ 2 := sq_nonneg _
      change ∑ q ∈ A, ‖F x0 q‖ ^ 2 = 0 at hΦ0_eq_zero; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let ω : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2
  let lam : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2
  have hω_nonneg_symm : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p := by
    intro p q; refine ⟨?_, by dsimp only [ω]; ring⟩
    dsimp only [ω]
    have h1 : 0 ≤ if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0 := by
      split_ifs with h; exact hx0S.1 ⟨(p, q), h⟩; exact le_rfl
    have h2 : 0 ≤ if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0 := by
      split_ifs with h; exact hx0S.1 ⟨(q, p), h⟩; exact le_rfl
    linarith
  have hlam_nonneg_symm : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p := by
    intro p q; refine ⟨?_, by dsimp only [lam]; ring⟩
    dsimp only [lam]
    have h1 : 0 ≤ if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0 := by
      split_ifs with h; exact hx0S.2.2.1 ⟨(p, q), h⟩; exact le_rfl
    have h2 : 0 ≤ if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0 := by
      split_ifs with h; exact hx0S.2.2.1 ⟨(q, p), h⟩; exact le_rfl
    linarith
  have hω_supp : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1 := by
    intro p _ q _ hne; by_contra hne1
    have hnot1 : (p, q) ∉ U := fun h => hne1 (Finset.mem_filter.mp h).2
    have hnot2 : (q, p) ∉ U := fun h => hne1 (by rw [dist_comm]; exact (Finset.mem_filter.mp h).2)
    apply hne; simp [ω, hnot1, hnot2]
  have hlam_supp : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
      dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) := by
    intro p _ q _ hne
    by_cases h1 : (p, q) ∈ W
    · exact (Finset.mem_filter.mp h1).2
    · by_cases h2 : (q, p) ∈ W
      · obtain ⟨hqpD, hqu, hpw⟩ := (Finset.mem_filter.mp h2).2
        exact ⟨by rw [dist_comm]; exact hqpD, hpw, hqu⟩
      · exfalso; apply hne; simp [lam, h1, h2]
  have hsum_dir : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f; rw [← Finset.sum_product']
    have hsub : ∑ z ∈ A ×ˢ A, (if h : z ∈ T then f ⟨z, h⟩ else 0) =
        ∑ z ∈ T, (if h : z ∈ T then f ⟨z, h⟩ else 0) :=
      (Finset.sum_subset hT (fun z _ hzT => by simp [hzT])).symm
    change (∑ z ∈ A ×ˢ A, if h : z ∈ T then f ⟨z, h⟩ else 0) = ∑ e : T, f e
    rw [hsub, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun e _ => by simp [e.2]
  have hsum_rev : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f; rw [Finset.sum_comm]; exact hsum_dir T hT f
  have hlam_sum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1 := by
    dsimp only [lam]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0))) / 2 :=
      fun p _ => by rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir W (Finset.filter_subset _ _) x0.2,
      hsum_rev W (Finset.filter_subset _ _) x0.2, hx0S.2.2.2]; norm_num
  have hω_sum : ∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2 := by
    dsimp only [ω]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0))) / 2 :=
      fun p _ => by rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir U (Finset.filter_subset _ _) x0.1,
      hsum_rev U (Finset.filter_subset _ _) x0.1, hx0S.2.1]; ring
  have hvec_id : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ) (p : ℝ²), p ∈ A →
      ∑ q ∈ A, (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
        (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
      ((1 : ℝ) / 2) • ∑ e : T, f e • g e.1.1 e.1.2 p := by
    intro T hT f p hp
    have hsplit : ∀ q ∈ A,
        (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
        ((1 : ℝ) / 2) • ((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q)) := by
      intro q _; rw [div_eq_mul_inv, mul_comm, mul_smul, add_smul]; congr 1; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    have h1 : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.1 = p then e.1.1 - e.1.2 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
          ∑ x ∈ A, ∑ q ∈ A,
            if x = p then (if h : (x, q) ∈ T then f ⟨(x, q), h⟩ • (x - q) else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]; split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) =
          ∑ z ∈ T,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) :=
        (Finset.sum_subset hT (fun z _ hzT => by simp [hzT])).symm
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => by by_cases h : e.1.1 = p <;> simp [h, e.2]
    have h2 : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.2 = p then e.1.2 - e.1.1 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
          ∑ q ∈ A, ∑ y ∈ A,
            if y = p then (if h : (q, y) ∈ T then f ⟨(q, y), h⟩ • (y - q) else 0) else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]; split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) =
          ∑ z ∈ T,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) :=
        (Finset.sum_subset hT (fun z _ hzT => by simp [hzT])).symm
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => by by_cases h : e.1.2 = p <;> simp [h, e.2]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by dsimp only [g]; rw [smul_add]
  have hequil : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q) := by
    intro p hp; dsimp only [ω, lam]
    rw [hvec_id U (Finset.filter_subset _ _) x0.1 p hp,
      hvec_id W (Finset.filter_subset _ _) x0.2 p hp]
    have h0 := hF0_zero p hp; dsimp only [F] at h0
    rw [sub_eq_zero.mp h0]
  exact ⟨ω, lam, hω_nonneg_symm, hω_supp, hlam_nonneg_symm, hlam_supp, hlam_sum, hω_sum, hequil⟩

lemma stressed_component_diam_ge (A : Finset ℝ²) (hD_pos : 0 < diam (A : Set ℝ²))
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω_ns : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hω_supp : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hlam_ns : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hlam_supp : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
      dist p q = diam (A : Set ℝ²) ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1))
    (hlam_sum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (hequil : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q)) :
    ∃ p0 ∈ A, ∃ u0 ∈ A, dist p0 u0 = 1 ∧
      (∃ q0 ∈ A, dist p0 q0 = diam (A : Set ℝ²)) ∧
      ∃ p1 ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 p1 ∧
        (∃ q1 ∈ A, dist p1 q1 = diam (A : Set ℝ²)) ∧
        (Real.sqrt 2 - 1) * diam (A : Set ℝ²) ≤ dist p0 p1 := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  have hex_lam : ∃ p0 ∈ A, ∃ q0 ∈ A, 0 < lam p0 q0 := by
    by_contra! hle
    have h0 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 0 :=
      Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq =>
        le_antisymm (hle p hp q hq) (hlam_ns p q).1
    linarith
  obtain ⟨p0, hp0, q0, hq0, hlam0⟩ := hex_lam
  obtain ⟨hpq0D, ⟨u0, hu0, hpu0⟩, _⟩ := hlam_supp p0 hp0 q0 hq0 hlam0.ne'
  let C : Finset ℝ² := A.filter (fun p =>
    Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 p)
  have hp0C : p0 ∈ C := Finset.mem_filter.mpr ⟨hp0, Relation.ReflTransGen.refl⟩
  have hω_closed : ∀ p ∈ C, ∀ q ∈ A, q ∉ C → ω p q = 0 := by
    intro p hpC q hqA hqC
    by_contra hne
    have hpA : p ∈ A := (Finset.mem_filter.mp hpC).1
    have hpq1 : dist p q = 1 := hω_supp p hpA q hqA hne
    apply hqC
    exact Finset.mem_filter.mpr ⟨hqA,
      Relation.ReflTransGen.tail (Finset.mem_filter.mp hpC).2 ⟨hpA, hqA, hpq1⟩⟩
  have hsum_ω_zero : ∑ p ∈ C, ∑ q ∈ A, ω p q • (p - q) = 0 := by
    have hsub : ∀ p ∈ C, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ C, ω p q • (p - q) := by
      intro p hpC
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro q hqA hqC
      rw [hω_closed p hpC q hqA hqC, zero_smul]
    rw [Finset.sum_congr rfl hsub]
    have hskew : ∑ p ∈ C, ∑ q ∈ C, ω p q • (p - q) = -(∑ p ∈ C, ∑ q ∈ C, ω p q • (p - q)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(hω_ns q p).2, show q - p = -(p - q) by abel, smul_neg]
    have h2 : (2 : ℝ) • (∑ p ∈ C, ∑ q ∈ C, ω p q • (p - q)) = 0 := by
      rw [two_smul]; nth_rw 2 [hskew]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsum_lam_zero : ∑ p ∈ C, ∑ q ∈ A, lam p q • (p - q) = 0 := by
    rw [← hsum_ω_zero]
    exact Finset.sum_congr rfl fun p hpC => (hequil p (Finset.mem_filter.mp hpC).1).symm
  have hinner_zero : ∑ p ∈ C, ∑ q ∈ A, lam p q * ⟪p - q, p0 - q0⟫_ℝ = 0 := by
    have h := congrArg (fun z : ℝ² => ⟪z, p0 - q0⟫_ℝ) hsum_lam_zero
    rw [inner_zero_left, sum_inner] at h
    have hterm : ∀ p ∈ C, ⟪∑ q ∈ A, lam p q • (p - q), p0 - q0⟫_ℝ =
        ∑ q ∈ A, lam p q * ⟪p - q, p0 - q0⟫_ℝ := by
      intro p _; rw [sum_inner]
      refine Finset.sum_congr rfl fun q _ => by rw [inner_smul_left]; simp
    rwa [Finset.sum_congr rfl hterm] at h
  have hex_nonpos : ∃ p1 ∈ C, ∃ q1 ∈ A, 0 < lam p1 q1 ∧ ⟪p1 - q1, p0 - q0⟫_ℝ ≤ 0 := by
    by_contra! hall
    have hterm_nn : ∀ p ∈ C, ∀ q ∈ A, 0 ≤ lam p q * ⟪p - q, p0 - q0⟫_ℝ := by
      intro p hpC q hqA
      rcases eq_or_lt_of_le (hlam_ns p q).1 with h0 | hpos
      · rw [← h0, zero_mul]
      · exact mul_nonneg hpos.le (hall p hpC q hqA hpos).le
    have hpos0 : 0 < lam p0 q0 * ⟪p0 - q0, p0 - q0⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq0D]
      exact mul_pos hlam0 (sq_pos_of_pos hD_pos)
    have hsum_pos : 0 < ∑ p ∈ C, ∑ q ∈ A, lam p q * ⟪p - q, p0 - q0⟫_ℝ := by
      have h1 : lam p0 q0 * ⟪p0 - q0, p0 - q0⟫_ℝ ≤ ∑ q ∈ A, lam p0 q * ⟪p0 - q, p0 - q0⟫_ℝ :=
        Finset.single_le_sum (fun q hqA => hterm_nn p0 hp0C q hqA) hq0
      have h2 : ∑ q ∈ A, lam p0 q * ⟪p0 - q, p0 - q0⟫_ℝ ≤
          ∑ p ∈ C, ∑ q ∈ A, lam p q * ⟪p - q, p0 - q0⟫_ℝ :=
        Finset.single_le_sum (fun p hpC => Finset.sum_nonneg fun q hqA => hterm_nn p hpC q hqA) hp0C
      linarith
    linarith
  obtain ⟨p1, hp1C, q1, hq1A, hlam1, hin_le⟩ := hex_nonpos
  obtain ⟨hp1A, hp1_reach⟩ := Finset.mem_filter.mp hp1C
  obtain ⟨hpq1D, _, _⟩ := hlam_supp p1 hp1A q1 hq1A hlam1.ne'
  have hdiff_sq : 2 * D ^ 2 ≤ ‖(p1 - q1) - (p0 - q0)‖ ^ 2 := by
    rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, hpq1D, hpq0D]
    linarith
  have hdiff_ge : Real.sqrt 2 * D ≤ ‖(p1 - q1) - (p0 - q0)‖ := by
    have hsq : (Real.sqrt 2 * D) ^ 2 ≤ ‖(p1 - q1) - (p0 - q0)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hdiff_sq
    nlinarith [Real.sqrt_nonneg 2, norm_nonneg ((p1 - q1) - (p0 - q0))]
  have htri_in : ‖(p1 - q1) - (p0 - q0)‖ ≤ dist p0 p1 + dist q0 q1 := by
    rw [show (p1 - q1) - (p0 - q0) = (p1 - p0) - (q1 - q0) by abel,
      dist_comm p0 p1, dist_comm q0 q1, dist_eq_norm, dist_eq_norm]
    exact norm_sub_le (p1 - p0) (q1 - q0)
  have hq0q1 : dist q0 q1 ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hq0 hq1A
  have hdist_ge : (Real.sqrt 2 - 1) * D ≤ dist p0 p1 := by linarith
  exact ⟨p0, hp0, u0, hu0, hpu0, ⟨q0, hq0, hpq0D⟩, p1, hp1A, hp1_reach, ⟨q1, hq1A, hpq1D⟩, hdist_ge⟩

lemma diam_vertex_strictly_exposed (A : Finset ℝ²) (hD_pos : 0 < diam (A : Set ℝ²))
    (p : ℝ²) (_hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
    ∃ u : ℝ², ‖u‖ = 1 ∧ ∀ x ∈ A, x ≠ p → ⟪x - p, u⟫_ℝ < 0 := by
  let D : ℝ := diam (A : Set ℝ²)
  let u : ℝ² := D⁻¹ • (p - q)
  refine ⟨u, ?_, ?_⟩
  · dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm, hpq,
      inv_mul_cancel₀ hD_pos.ne']
  · intro x hx hne
    have hxq : dist x q ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hx hq
    have hsq : ‖x - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hpq]
      exact sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q)]) hxq
    have hsplit : x - q = (x - p) + (p - q) := by abel
    rw [hsplit, norm_add_sq_real] at hsq
    have hxp_pos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hin_neg : ⟪x - p, p - q⟫_ℝ < 0 := by linarith
    dsimp only [u]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hD_pos) hin_neg

/- ### Part 4: Reduction Hypotheses `H1` and `H2` -/

/-- Planar triangle-free pinned-rigid outer-walk and short-arc convex-turn theorem:
any connected unit-separated triangle-free planar graph `C` with strictly exposed pins `B subset C`
satisfying `4 * |C \ B| <= |E_1^{ord}(C)|` and `diam(B) >= (sqrt(2) - 1) * D` (`D >= 200`) has
`|B| >= (sqrt(2) - 1) / 2 * D + 1` and admits three pins `a, b0, c in B` joined by a unit walk
of at most `8` steps in `C` whose exterior turning angle is strictly positive and `O(1 / |B|)`. -/
def H1 : Prop :=
  ∀ (C B : Finset ℝ²) (D : ℝ), 200 ≤ D →
    (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ dist x y = 1) p q) →
    B ⊆ C →
    (∀ p ∈ B, ∃ u : ℝ², ‖u‖ = 1 ∧ ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0) →
    4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card →
    (∃ p0 ∈ B, ∃ p1 ∈ B, (Real.sqrt 2 - 1) * D ≤ dist p0 p1) →
    ((Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ)) ∧
    ∃ (a b0 c : ℝ²) (m : ℕ) (k : Fin (m + 1)) (w : Fin (m + 1) → ℝ²),
      a ∈ B ∧ b0 ∈ B ∧ c ∈ B ∧ 2 ≤ m ∧ m ≤ 8 ∧ 0 < k.1 ∧ k.1 < m ∧
      (∀ i : Fin (m + 1), w i ∈ C) ∧
      (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w k = b0 ∧ w ⟨m, Nat.lt_succ_self m⟩ = c ∧
      let u := b0 - a; let v := c - b0
      0 < |u 0 * v 1 - u 1 * v 0| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |u 0 * v 1 - u 1 * v 0| ≤ (14 * Real.pi / ((B.card : ℝ) + 8)) * ‖u‖ * ‖v‖

/-- Pinned-rigid min-contact core: inside the `2 / sqrt(3)` Thue diameter window, with
`n - O(sqrt(n))` vertices of near-degree `>= 6`, `|V_D| = Theta(sqrt(n))` (`|E_D^{ord}| <= 2 |V_D|`,
`d_1 <= 3` on `V_D`), exact pinned rigidity (zero floating unit edges), exact Farkas equilibrium
stress with Virial identity, global second-order `(v, a)`-rigidity, and a pinned-rigid component
`C` with `4 * |C \ B| <= |E_1^{ord}(C)|`, `|B| >= (sqrt(2) - 1)/2 * D + 1`, and a short-arc
exterior turn `0 < tau <= 14*pi/(|B| + 8) = O(1/D)` across `<= 8` unit steps. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let s3 := Real.sqrt 3; let D0 := Real.sqrt (2 * s3 / Real.pi * n)
  let K := (Real.pi / s3 * D0 + Real.pi / 3) / (Real.pi / 18 - s3 / 12)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D0 - 2 / s3 ≤ D → D < D0 →
  (n - K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / s3)).card)).card : ℝ)) →
  ((V.card : ℝ) ≤ K) → ((A ×ˢ A).filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * V.card →
  (∀ p ∈ V, (A.filter (fun u => dist p u = 1)).card ≤ 3) →
  (∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧ (∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (∃ C : Finset ℝ², C ⊆ A ∧ let B := C.filter (fun p => p ∈ V)
    4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card ∧
    ((Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ)) ∧
    ∃ (a b0 c : ℝ²) (m : ℕ) (k : Fin (m + 1)) (w : Fin (m + 1) → ℝ²),
      a ∈ B ∧ b0 ∈ B ∧ c ∈ B ∧ 2 ≤ m ∧ m ≤ 8 ∧ 0 < k.1 ∧ k.1 < m ∧
      (∀ i, w i ∈ C) ∧ (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w k = b0 ∧ w ⟨m, Nat.lt_succ_self m⟩ = c ∧
      let u := b0 - a; let v := c - b0
      0 < |u 0 * v 1 - u 1 * v 0| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |u 0 * v 1 - u 1 * v 0| ≤ (14 * Real.pi / (B.card + 8)) * ‖u‖ * ‖v‖) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [(eventually_ge_atTop 40000).and h2] with n ⟨hn40k, hn_h2⟩
  intro _D0 _E _C A hcard _D _V _E1 hsep _hex1 hd_lb hd_ub hhigh_lb hVD_ub _hhp _hstretch _hdiam_deg3
    _hstress _hrigid2 htri _hquad_lo _hquad_hi
  have hD_ge200 : 200 ≤ diam (A : Set ℝ²) := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hpi_lt : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hn_ge : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40k
    have hfrac : (109 : ℝ) / 100 < 2 * Real.sqrt 3 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    have hrad : (202 : ℝ) ^ 2 ≤ 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by nlinarith
    have hD0_ge : (202 : ℝ) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by
      have h := Real.sqrt_le_sqrt hrad
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 202)] at h
    have h2s3_lt : 2 / Real.sqrt 3 < 2 := by
      rw [div_lt_iff₀ hs3_pos]; linarith
    linarith
  have hD_gt1 : 1 < diam (A : Set ℝ²) := by linarith
  have hD_pos : 0 < diam (A : Set ℝ²) := by linarith
  by_cases hbetter : ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)
  · exact hbetter
  · obtain ⟨A', hcard', hsep', hdiam', hVD_eq', htri', hnear', hpin_rigid'⟩ :=
      exists_pinned_rigid_representative A hD_gt1 hsep htri
    have hD'_gt1 : 1 < diam (A' : Set ℝ²) := by rw [hdiam']; exact hD_gt1
    have hD'_pos : 0 < diam (A' : Set ℝ²) := by rw [hdiam']; exact hD_pos
    have hD'_ge200 : 200 ≤ diam (A' : Set ℝ²) := by rw [hdiam']; exact hD_ge200
    have hmin' : ∀ B : Finset ℝ², B.card = A'.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
        diam (A' : Set ℝ²) ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      rw [hdiam'] at hlt
      exact hbetter ⟨B, hBc.trans (hcard'.trans hcard), hBsep, hlt⟩
    have hrigid2' :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
        A' hsep' hD'_pos hmin'
    have hprimal' := primal_from_second_order A' hD'_pos hrigid2'
    have hstress' := farkas_equilibrium_stress A' hD'_gt1 hprimal'
    obtain ⟨ω, lam, hω_ns, hω_supp, hlam_ns, hlam_supp, hlam_sum, hω_sum, hequil⟩ := hstress'
    obtain ⟨p0, hp0, u0, hu0, hpu0, hp0D, p1, hp1, hp1_reach, hp1D, hdist_ge⟩ :=
      stressed_component_diam_ge A' hD'_pos ω lam hω_ns hω_supp hlam_ns hlam_supp hlam_sum hequil
    let V' : Finset ℝ² := A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²))
    let C : Finset ℝ² := A'.filter (fun p =>
      Relation.ReflTransGen (fun x y => x ∈ A' ∧ y ∈ A' ∧ dist x y = 1) p0 p)
    let B : Finset ℝ² := C.filter (fun p => p ∈ V')
    have hB_eq : B = C.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) := by
      ext x; simp only [B, V', Finset.mem_filter]
      exact ⟨fun ⟨hxC, _, h⟩ => ⟨hxC, h⟩, fun ⟨hxC, h⟩ => ⟨hxC, (Finset.mem_filter.mp hxC).1, h⟩⟩
    have hC_sub : C ⊆ A' := Finset.filter_subset _ _
    have hC_reach : ∀ p ∈ C, ∀ q ∈ C,
        Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ dist x y = 1) p q := by
      intro p hpC q hqC
      have hreachA :=
        Relation.ReflTransGen.trans (unitReach_symm (Finset.mem_filter.mp hpC).2)
          (Finset.mem_filter.mp hqC).2
      have hlift : ∀ x y,
          Relation.ReflTransGen (fun a b => a ∈ A' ∧ b ∈ A' ∧ dist a b = 1) x y →
          x ∈ C → Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ dist a b = 1) x y := by
        intro x y hr hxC
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail hxy hstep ih =>
          have hmem_mid : _ ∈ C := Finset.mem_filter.mpr
            ⟨hstep.1, Relation.ReflTransGen.trans (Finset.mem_filter.mp hxC).2 hxy⟩
          have hmem_end : _ ∈ C := Finset.mem_filter.mpr
            ⟨hstep.2.1, Relation.ReflTransGen.tail (Finset.mem_filter.mp hmem_mid).2 hstep⟩
          exact Relation.ReflTransGen.tail ih ⟨hmem_mid, hmem_end, hstep.2.2⟩
      exact hlift p q hreachA hpC
    have hC_exposed : ∀ p ∈ B, ∃ u : ℝ², ‖u‖ = 1 ∧ ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0 := by
      intro p hpB
      have hpV' : p ∈ V' := (Finset.mem_filter.mp hpB).2
      obtain ⟨hpA', q, hqA', hpqD⟩ := Finset.mem_filter.mp hpV'
      obtain ⟨u, hu1, hu_lt⟩ := diam_vertex_strictly_exposed A' hD'_pos p hpA' q hqA' hpqD
      exact ⟨u, hu1, fun x hxC hne => hu_lt x (hC_sub hxC) hne⟩
    have hC_edges : 4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card :=
      comp_unit_edges_ge_four_unpinned A' C B hpin_rigid' p0 hp0 u0 hu0 hpu0
        (fun p => Finset.mem_filter)
        (fun p => by
          rw [hB_eq, Finset.mem_filter])
    have hp0B : p0 ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hp0, Relation.ReflTransGen.refl⟩, Finset.mem_filter.mpr ⟨hp0, hp0D⟩⟩
    have hp1B : p1 ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hp1, hp1_reach⟩, Finset.mem_filter.mpr ⟨hp1, hp1D⟩⟩
    have hH1_res := h1 C B (diam (A' : Set ℝ²)) hD'_ge200
      (fun p hp q hq hne => hsep' p (hC_sub hp) q (hC_sub hq) hne)
      (fun ⟨p, hp, q, hq, r, hr, h12, h23, h13⟩ =>
        htri' ⟨p, hC_sub hp, q, hC_sub hq, r, hC_sub hr, h12, h23, h13⟩)
      hC_reach (Finset.filter_subset _ _) hC_exposed hC_edges
      ⟨p0, hp0B, p1, hp1B, hdist_ge⟩
    have hVD'_ub : (V'.card : ℝ) ≤
        (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3) /
          (Real.pi / 18 - Real.sqrt 3 / 12) := by
      dsimp only [V']; rw [hVD_eq']; exact hVD_ub
    have hhp' := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.diam_pairs_le_two_diam_vertices
      A' hD'_pos
    have hdeg3' : ∀ p ∈ V', (A'.filter (fun u => dist p u = 1)).card ≤ 3 := fun p hp =>
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2.diam_vertex_unit_degree_le_three A' hsep' htri'
        hD'_gt1 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hhigh_lb' : (n : ℝ) -
        (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3) /
          (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        ((A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ) := by
      have hcast : ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ) ≤
          ((A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ) := by
        exact_mod_cast hnear'
      linarith
    have hpin_rigidV' : ∀ w : ℝ² → ℝ², (∀ p ∈ V', w p = 0) →
        (∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
        ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q := fun w hw horth =>
      hpin_rigid' w (fun p hp hdiam => hw p (Finset.mem_filter.mpr ⟨hp, hdiam⟩)) horth
    have hres := hn_h2 A' (hcard'.trans hcard) hsep' (by rw [hdiam']; exact hd_lb)
      (by rw [hdiam']; exact hd_ub) hhigh_lb' hVD'_ub hhp' hdeg3' hpin_rigidV'
      ⟨ω, lam, hω_ns, hω_supp, hlam_ns, hlam_supp, hlam_sum, hω_sum, hequil⟩
      ⟨C, hC_sub, hC_edges, hH1_res.1, hH1_res.2⟩ htri'
    simpa [hdiam'] using hres

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1
