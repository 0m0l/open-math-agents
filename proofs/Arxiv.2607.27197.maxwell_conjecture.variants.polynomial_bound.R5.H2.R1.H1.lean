import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5_H2_R1
import Mathlib

/-! Finite angular cover and a strict distance comparison for one cone. -/

namespace OMA.MaxwellScaleCone

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem exists_cone_centers :
    ∃ (K : ℕ) (c : Fin K → E), 0 < K ∧
      ∀ u : E, ‖u‖ = 1 → ∃ i, dist u (c i) < (1 : ℝ) / 5 := by
  classical
  have hCompact := isCompact_closedBall (0 : E) 1
  obtain ⟨T, _, hf, hcover⟩ := hCompact.finite_cover_balls
    (show 0 < (1 : ℝ) / 5 by norm_num)
  let : Fintype T := hf.fintype
  let e := Fintype.equivFin T
  have hcenter (u : E) (hu : u ∈ Metric.closedBall (0 : E) 1) :
      ∃ t : T, dist u (t : E) < (1 : ℝ) / 5 := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcover hu)
    obtain ⟨htT, hball⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t, htT⟩, hball⟩
  obtain ⟨t₀, _⟩ := hcenter 0 (by simp)
  let : Nonempty T := ⟨t₀⟩
  refine ⟨Fintype.card T, fun i => (e.symm i : E), Fintype.card_pos, ?_⟩
  intro u hu
  obtain ⟨t, ht⟩ := hcenter u (by simp [Metric.mem_closedBall, hu])
  exact ⟨e t, by simpa using ht⟩

noncomputable def unitDirection (p x : E) : E := ‖x - p‖⁻¹ • (x - p)

theorem unitDirection_norm {p x : E} (h : 0 < dist x p) :
    ‖unitDirection p x‖ = 1 := by
  have hn : 0 < ‖x - p‖ := by simpa [dist_eq_norm] using h
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']

theorem dist_lt_of_close_directions {p x y : E}
    (hx : 0 < dist x p) (hy : 0 < dist y p) (hyr : dist y p ≤ dist x p)
    (hhalf : dist x p < 2 * dist y p)
    (hang : dist (unitDirection p x) (unitDirection p y) < (2/5 : ℝ)) :
    dist x y < (7/10 : ℝ) * dist x p := by
  let r := ‖x - p‖
  let s := ‖y - p‖
  let u := unitDirection p x
  let v := unitDirection p y
  have hr : 0 < r := by simpa [r, dist_eq_norm] using hx
  have hs : 0 < s := by simpa [s, dist_eq_norm] using hy
  have hsr : s ≤ r := by simpa [r, s, dist_eq_norm] using hyr
  have hu : ‖u‖ = 1 := unitDirection_norm hx
  have huv : ‖v - u‖ < (2/5 : ℝ) := by simpa [dist_eq_norm, u, v, norm_sub_rev] using hang
  have hhalf' : r < 2*s := by simpa [r,s,dist_eq_norm] using hhalf
  have hxu : r • u = x - p := by
    dsimp [u, r, unitDirection]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hyv : s • v = y - p := by
    dsimp [v, s, unitDirection]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsplit : y - x = (s - r) • u + s • (v - u) := by
    rw [sub_smul, smul_sub, hxu, hyv]
    abel
  rw [dist_comm x y, dist_eq_norm, hsplit]
  change ‖(s - r) • u + s • (v - u)‖ < (7/10 : ℝ) * r
  calc
    _ ≤ ‖(s - r) • u‖ + ‖s • (v - u)‖ := norm_add_le _ _
    _ = (r - s) + s * ‖v - u‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
        abs_of_nonpos (sub_nonpos.mpr hsr), hu, mul_one, neg_sub]
    _ < (7/10 : ℝ) * r := by nlinarith [mul_lt_mul_of_pos_left huv hs]

end OMA.MaxwellScaleCone
namespace OMA.MaxwellScaleNearest
open OMA.MaxwellScaleCone

theorem nearest_labels {K n : ℕ} (hn : 0 < n) (hK : 0 < K)
    (c : Fin K → E) (hc : ∀ u : E, ‖u‖ = 1 → ∃ i, dist u (c i) < (1 : ℝ)/5)
    (a : Fin n → E) (S : Set E) (hS : S ⊆ (Set.range a)ᶜ) :
    ∃ (p : E → Fin n) (l : E → Fin K),
      (∀ x j, dist x (a (p x)) ≤ dist x (a j)) ∧
      (∀ x ∈ S, 0 < dist x (a (p x))) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x = p y → l x = l y →
        dist y (a (p y)) ≤ dist x (a (p x)) → dist x (a (p x)) < 2 * dist y (a (p y)) →
        dist y x < (7/10 : ℝ) * dist x (a (p x)) := by
  classical
  have hN : Finset.univ.Nonempty (α := Fin n) := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hMin (x : E) : ∃ i, ∀ j, dist x (a i) ≤ dist x (a j) := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => dist x (a j)) hN
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose p hp using hMin
  have hpos (x : E) (hx : x ∈ S) : 0 < dist x (a (p x)) := by
    apply dist_pos.mpr
    intro he
    exact hS hx ⟨p x, he.symm⟩
  let l (x : E) : Fin K := if hx : x ∈ S then
    (hc _ (unitDirection_norm (hpos x hx))).choose else ⟨0, hK⟩
  have hcov (x : E) (hx : x ∈ S) : dist (unitDirection (a (p x)) x) (c (l x)) < 1/5 := by
    simpa only [l, dif_pos hx] using (hc _ (unitDirection_norm (hpos x hx))).choose_spec
  refine ⟨p, l, hp, hpos, ?_⟩
  intro x hx y hy hpy hly hrad hhalf
  have h1 := hcov x hx
  have h2 := hcov y hy
  rw [← hpy, ← hly] at h2
  rw [← hpy] at hrad hhalf
  have htriangle := dist_triangle (unitDirection (a (p x)) x) (c (l x))
    (unitDirection (a (p x)) y)
  rw [dist_comm (c (l x))] at htriangle
  have hypos := hpos y hy
  rw [← hpy] at hypos
  rw [dist_comm y x]
  exact dist_lt_of_close_directions (hpos x hx) hypos hrad hhalf (by linarith)

end OMA.MaxwellScaleNearest

open scoped BigOperators

namespace OMA.MaxwellScaleGroups

variable {E : Type*} [PseudoMetricSpace E]

/-- The sites at distance at most `r` from site `i`. -/
noncomputable def sitesThrough {n : ℕ} (a : Fin n → E) (i : Fin n) (r : ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => dist (a j) (a i) ≤ r)

/-- The radial gap label at a site. There are at most `n + 1` labels. -/
noncomputable def gap {n : ℕ} (a : Fin n → E) (i : Fin n) (r : ℝ) : Fin (n + 1) :=
  ⟨(sitesThrough a i r).card, Nat.lt_succ_of_le (by
    classical
    unfold sitesThrough
    simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun j => dist (a j) (a i) ≤ r)))⟩

/-- Equal gap labels leave no site radius in the half-open interval between
two ordered radii. -/
theorem no_site_between_of_gap_eq {n : ℕ} (a : Fin n → E) (i : Fin n)
    {r s : ℝ} (hrs : r ≤ s) (hgap : gap a i r = gap a i s) (j : Fin n) :
    ¬ (r < dist (a j) (a i) ∧ dist (a j) (a i) ≤ s) := by
  classical
  have hsubset : sitesThrough a i r ⊆ sitesThrough a i s := by
    intro k hk
    have hk' : dist (a k) (a i) ≤ r := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.trans hrs⟩
  have hcard : (sitesThrough a i r).card = (sitesThrough a i s).card :=
    congrArg Fin.val hgap
  have hset := Finset.eq_of_subset_of_card_le hsubset hcard.ge
  rintro ⟨hjr, hjs⟩
  have hj : j ∈ sitesThrough a i s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩
  rw [← hset] at hj
  exact (not_le_of_gt hjr) (Finset.mem_filter.mp hj).2

/-- The joint direction, nearest-site, and radial-gap label. -/
noncomputable def key {K n : ℕ} (a : Fin n → E) (p : E → Fin n)
    (label : E → Fin K) (x : E) : Fin K × Fin n × Fin (n + 1) :=
  (label x, p x, gap a (p x) (dist x (a (p x))))

/-- The finite sample count from a uniform bound for each triple-label fiber. -/
theorem card_le_of_fiber_card_le {K n : ℕ} (S : Finset E)
    (a : Fin n → E) (p : E → Fin n) (label : E → Fin K) (B A : ℕ)
    (hfiber : ∀ j : Fin K × Fin n × Fin (n + 1),
      (S.filter (fun x => key a p label x = j)).card ≤ B * A) :
    S.card ≤ K * n * (n + 1) * (B * A) := by
  classical
  calc
    S.card = ∑ j : Fin K × Fin n × Fin (n + 1),
        (S.filter (fun x => key a p label x = j)).card :=
      Finset.card_eq_sum_card_fiberwise (f := key a p label)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _j : Fin K × Fin n × Fin (n + 1), B * A :=
      Finset.sum_le_sum (fun j _ => hfiber j)
    _ = _ := by simp [Nat.mul_assoc]


end OMA.MaxwellScaleGroups

/- A finite packing bound for radii ordered by multiplicative separation. -/

namespace OMA.MaxwellRadiusPacking

theorem card_le_mul_of_radius_packing {E : Type*} [DecidableEq E]
    (r : E → ℝ) (A B : ℕ) (S : Finset E)
    (hpos : ∀ x ∈ S, 0 < r x)
    (hchain : ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      2 * r x ≤ r y ∨ 2 * r y ≤ r x) → C.card ≤ B)
    (hbatch : ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, r x < 2 * r y) → C.card ≤ A) :
    S.card ≤ B * A := by
  induction B generalizing S with
  | zero =>
      by_contra! h
      have hS : S.Nonempty := Finset.card_pos.mp (by simpa using h)
      obtain ⟨x, hx⟩ := hS
      have hC := hchain {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
      simp at hC
  | succ B ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨m, hm, hmax⟩ := S.exists_max_image r hS
        let T := S.filter (fun x => 2 * r x ≤ r m)
        let U := S.filter (fun x => ¬ 2 * r x ≤ r m)
        have hT : T ⊆ S := Finset.filter_subset _ _
        have hU : U ⊆ S := Finset.filter_subset _ _
        have hmT : m ∉ T := by
          intro hmem
          have hle := (Finset.mem_filter.mp hmem).2
          linarith [hpos m hm]
        have hSmall : T.card ≤ B * A := by
          apply ih T (fun x hx => hpos x (hT hx)) _ (fun C hC => hbatch C (hC.trans hT))
          intro C hC hsep
          have hmC : m ∉ C := fun hmem => hmT (hC hmem)
          have hins : insert m C ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hm
            · exact hT (hC hx)
          have hnew : (insert m C).card ≤ B + 1 := by
            apply hchain _ hins
            intro x hx y hy hne
            rcases Finset.mem_insert.mp hx with hxm | hxC
            · subst x
              rcases Finset.mem_insert.mp hy with hym | hyC
              · exact (hne hym.symm).elim
              · exact Or.inr (Finset.mem_filter.mp (hC hyC)).2
            · rcases Finset.mem_insert.mp hy with hym | hyC
              · subst y
                exact Or.inl (Finset.mem_filter.mp (hC hxC)).2
              · exact hsep x hxC y hyC hne
          rw [Finset.card_insert_of_notMem hmC] at hnew
          omega
        have hBig : U.card ≤ A := by
          apply hbatch U hU
          intro x hx y hy
          exact (hmax x (hU hx)).trans_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
        have hsum : T.card + U.card = S.card :=
          Finset.card_filter_add_card_filter_not (s := S) (fun x => 2 * r x ≤ r m)
        rw [← hsum, Nat.succ_mul]
        exact Nat.add_le_add hSmall hBig
      · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end OMA.MaxwellRadiusPacking

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5_H2_R1.H1 := by
  classical
  obtain ⟨K, c, hK, hc⟩ := OMA.MaxwellScaleCone.exists_cone_centers
  refine ⟨2 * K, ?_⟩
  intro n hn a S hS haway A B hball hscale
  obtain ⟨p, label, hnear, hpos, hclose⟩ :=
    OMA.MaxwellScaleNearest.nearest_labels hn hK c hc a S haway
  let sample := hS.toFinset
  let key := OMA.MaxwellScaleGroups.key a p label
  have mem_sample (x : _) : x ∈ sample ↔ x ∈ S := hS.mem_toFinset
  have hfiber (j : Fin K × Fin n × Fin (n + 1)) :
      (sample.filter (fun x => key x = j)).card ≤ B * A := by
    let fiber := sample.filter (fun x => key x = j)
    let r (x : OMA.MaxwellScaleCone.E) := dist x (a (p x))
    have mem_fiber (x : _) : x ∈ fiber ↔ x ∈ S ∧ key x = j := by
      rw [Finset.mem_filter, mem_sample]
    have hsite (x : _) (hx : x ∈ fiber) : p x = j.2.1 :=
      congrArg (fun k => k.2.1) ((mem_fiber x).mp hx).2
    have hlabel (x : _) (hx : x ∈ fiber) : label x = j.1 :=
      congrArg Prod.fst ((mem_fiber x).mp hx).2
    have hgap (x : _) (hx : x ∈ fiber) :
        OMA.MaxwellScaleGroups.gap a j.2.1 (dist x (a j.2.1)) = j.2.2 := by
      have hg := congrArg (fun k => k.2.2) ((mem_fiber x).mp hx).2
      change OMA.MaxwellScaleGroups.gap a (p x) (dist x (a (p x))) = j.2.2 at hg
      simpa only [hsite x hx] using hg
    change fiber.card ≤ B * A
    apply OMA.MaxwellRadiusPacking.card_le_mul_of_radius_packing r A B fiber
    · intro x hx
      exact hpos x ((mem_fiber x).mp hx).1
    · intro T hT hsep
      have hTS : (T : Set _) ⊆ S := fun x hx => ((mem_fiber x).mp (hT hx)).1
      have hcount := hscale j.2.1 (T : Set _) T.finite_toSet hTS
        (fun x hx k => by simpa only [hsite x (hT hx)] using hnear x k) (by
          intro x hx y hy hxy
          simpa only [r, hsite x (hT hx), hsite y (hT hy)] using hsep x hx y hy hxy) (by
          intro x hx y hy k
          rintro ⟨hxk, hky⟩
          have hxy := hxk.le.trans hky.le
          have hlabelEq := (hgap x (hT hx)).trans (hgap y (hT hy)).symm
          exact OMA.MaxwellScaleGroups.no_site_between_of_gap_eq a j.2.1 hxy hlabelEq k
            ⟨by simpa only [dist_comm] using hxk, by simpa only [dist_comm] using hky.le⟩)
      exact_mod_cast hcount
    · intro T hT hcomp
      by_cases hTn : T.Nonempty
      · obtain ⟨x, hx, hmax⟩ := T.exists_max_image r hTn
        have hxS := ((mem_fiber x).mp (hT hx)).1
        have hsub : (T : Set _) ⊆ S ∩ Metric.ball x ((3 / 4 : ℝ) * dist x (a (p x))) := by
          intro y hy
          have hyS := ((mem_fiber y).mp (hT hy)).1
          have hpEq := (hsite x (hT hx)).trans (hsite y (hT hy)).symm
          have hlEq := (hlabel x (hT hx)).trans (hlabel y (hT hy)).symm
          have hdist := hclose x hxS y hyS hpEq hlEq (hmax y hy) (hcomp x hx y hy)
          refine ⟨hyS, Metric.mem_ball.mpr ?_⟩
          linarith [hpos x hxS]
        have hcount := (Set.encard_le_encard hsub).trans
          (hball x hxS (p x) (hnear x))
        exact_mod_cast hcount
      · simp [Finset.not_nonempty_iff_eq_empty.mp hTn]
  have hcount : sample.card ≤ K * n * (n + 1) * (B * A) :=
    OMA.MaxwellScaleGroups.card_le_of_fiber_card_le sample a p label B A hfiber
  have hn' : n + 1 ≤ 2 * n := by omega
  have hbound : K * n * (n + 1) * (B * A) ≤ 2 * K * n^2 * A * (B + 1) := by
    calc
      _ ≤ K * n * (2 * n) * (B * A) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn')
      _ = 2 * K * n^2 * A * B := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  rw [hS.encard_eq_coe_toFinset_card]
  exact_mod_cast hcount.trans hbound
