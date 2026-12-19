import OMAStatements.S_mo_315791

namespace OMA.S_mo_315791

variable {B C : Type*} [MetricSpace B] [MetricSpace C]
  {E : B → Type*} {F : C → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℝ (F p)]

private def radius (a : Σ p, E p) : ℝ := ‖a.2‖

private theorem cost_bdd (G : SasakiData E) (a b : Σ p, E p) :
    BddBelow (Set.range (G.cost a b)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  unfold SasakiData.cost
  positivity

private theorem cost_upper (G : SasakiData E) {a b : Σ p, E p}
    (c : G.Path a.1 b.1) : G.distSq a b ≤ G.cost a b c := by
  apply csInf_le (cost_bdd G a b)
  exact ⟨c, rfl⟩

private theorem cost_lower (G : SasakiData E) {a b : Σ p, E p} {s : ℝ}
    (h : ∀ c, s ≤ G.cost a b c) : s ≤ G.distSq a b := by
  obtain ⟨c⟩ := G.path_nonempty a.1 b.1
  apply le_csInf ⟨G.cost a b c, Set.mem_range_self c⟩
  rintro _ ⟨c', rfl⟩
  exact h c'

private theorem length_lower (G : SasakiData E) {p q : B} (c : G.Path p q) :
    dist p q ≤ G.length c :=
  (G.length_glb p q).1 (Set.mem_range_self c)

private theorem length_sq_inf (G : SasakiData E) {p q : B} {s : ℝ}
    (h : ∀ c : G.Path p q, s ≤ G.length c ^ 2) : s ≤ dist p q ^ 2 := by
  by_contra! hn
  have hs : 0 ≤ s := (sq_nonneg _).trans hn.le
  have hr : Real.sqrt s ≤ dist p q := (G.length_glb p q).2 (by
    rintro _ ⟨c, rfl⟩
    exact le_of_sq_le_sq ((Real.sq_sqrt hs).le.trans (h c))
      (dist_nonneg.trans (length_lower G c)))
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg s) dist_nonneg).2 hr
  rw [Real.sq_sqrt hs] at hsq
  exact hn.not_ge hsq

private theorem dist_const_vertical (G : SasakiData E) (a b : Σ q, E q) (s : ℝ)
    (hc : ∀ c, G.cost a b c = G.length c ^ 2 + s) :
    G.distSq a b = dist a.1 b.1 ^ 2 + s := by
  apply le_antisymm
  · have h := length_sq_inf G (p := a.1) (q := b.1)
        (s := G.distSq a b - s) (by
      intro c
      have hu := cost_upper G (a := a) (b := b) c
      rw [hc] at hu
      linarith)
    linarith
  · apply cost_lower G
    intro c
    rw [hc]
    have h := length_lower G c
    exact add_le_add_left ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans h)).2 h) _

private theorem zero_dist (G : SasakiData E) (p : B) (b : Σ q, E q) :
    G.distSq (zeroSection p) b = dist p b.1 ^ 2 + radius b ^ 2 := by
  apply dist_const_vertical
  intro c
  change G.Path p b.1 at c
  change G.length c ^ 2 + ‖G.transport c (0 : E p) - b.2‖ ^ 2 =
    G.length c ^ 2 + ‖b.2‖ ^ 2
  rw [(G.transport c).map_zero, zero_sub, norm_neg]

private theorem dist_zero (G : SasakiData E) (a : Σ q, E q) (p : B) :
    G.distSq a (zeroSection p) = dist a.1 p ^ 2 + radius a ^ 2 := by
  apply dist_const_vertical
  intro c
  change G.Path a.1 p at c
  change G.length c ^ 2 + ‖G.transport c a.2 - (0 : E p)‖ ^ 2 =
    G.length c ^ 2 + ‖a.2‖ ^ 2
  rw [sub_zero, (G.transport c).norm_map]

private theorem radius_lower (G : SasakiData E) (a b : Σ p, E p) :
    (radius b - radius a) ^ 2 ≤ G.distSq a b := by
  apply cost_lower G
  intro c
  have ht : ‖G.transport c a.2‖ = ‖a.2‖ := (G.transport c).norm_map _
  have h1 := norm_sub_norm_le b.2 (G.transport c a.2)
  have h2 := norm_sub_norm_le (G.transport c a.2) b.2
  rw [ht, norm_sub_rev] at h1
  rw [ht] at h2
  have hab : |radius b - radius a| ≤ ‖G.transport c a.2 - b.2‖ := by
    rw [abs_le]
    exact ⟨by unfold radius; linarith, h1⟩
  have hsq : (radius b - radius a) ^ 2 ≤ ‖G.transport c a.2 - b.2‖ ^ 2 := by
    apply sq_le_sq.2
    simpa only [abs_of_nonneg (norm_nonneg _)] using hab
  unfold SasakiData.cost
  linarith [sq_nonneg (G.length c)]

private theorem dist_same_fiber_upper (G : SasakiData E) (p : B) (u v : E p) :
    G.distSq ⟨p, u⟩ ⟨p, v⟩ ≤ ‖u - v‖ ^ 2 := by
  have h := cost_upper G (a := ⟨p, u⟩) (b := ⟨p, v⟩) (G.constant p)
  simpa [SasakiData.cost, G.length_constant, G.transport_constant] using h

/-- At a point mapped from zero to zero, the isometry maps the entire fibre
into the fibre at its image. Use arbitrarily distant points on the radial
ray through a fixed vector to force its image to have full radial distance. -/
private theorem map_fiber (G : SasakiData E) (H : SasakiData F)
    (D : ℝ) (hD : 0 ≤ D) (hbd : ∀ p q : C, dist p q ≤ D)
    (e : (Σ p, E p) ≃ (Σ q, F q))
    (he : ∀ a b, H.distSq (e a) (e b) = G.distSq a b)
    {p : B} {q : C} (h0 : e (zeroSection p) = zeroSection q) (v : E p) :
    (e ⟨p, v⟩).1 = q := by
  let w := e ⟨p, v⟩
  have hz (t : ℝ) (ht : 0 ≤ t) :
      dist q (e ⟨p, t • v⟩).1 ^ 2 + radius (e ⟨p, t • v⟩) ^ 2 = (t * ‖v‖) ^ 2 := by
    have h := he (zeroSection p) ⟨p, t • v⟩
    rw [h0, zero_dist, zero_dist] at h
    simpa [radius, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using h
  have hw : dist q w.1 ^ 2 + radius w ^ 2 = ‖v‖ ^ 2 := by
    simpa [w] using hz 1 zero_le_one
  by_contra hne
  have hp : 0 < dist q w.1 := dist_pos.mpr (Ne.symm hne)
  have hv : 0 < ‖v‖ - radius w := by
    have hs : radius w ^ 2 < ‖v‖ ^ 2 := by nlinarith
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs)
  let δ := ‖v‖ - radius w
  have hδ : 0 < δ := hv
  have hn : 0 < ‖v‖ := lt_of_le_of_lt (norm_nonneg _) (sub_pos.mp hv)
  let t := 1 + (D ^ 2 + 1) / (δ * ‖v‖)
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity))
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let z := e ⟨p, t • v⟩
  have hzz : dist q z.1 ^ 2 + radius z ^ 2 = (t * ‖v‖) ^ 2 := hz t ht0
  have hstep : H.distSq w z ≤ ((t - 1) * ‖v‖) ^ 2 := by
    change H.distSq (e ⟨p, v⟩) (e ⟨p, t • v⟩) ≤ _
    rw [he]
    have hs := dist_same_fiber_upper G p v (t • v)
    have hd : t • v - v = (t - 1) • v := by rw [sub_smul, one_smul]
    rw [norm_sub_rev, hd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht)] at hs
    exact hs
  have hr : radius z - radius w ≤ (t - 1) * ‖v‖ :=
    le_of_sq_le_sq ((radius_lower H w z).trans hstep)
      (mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg _))
  have hm : δ ≤ t * ‖v‖ - radius z := by dsimp [δ]; linarith
  have hb := (sq_le_sq₀ (dist_nonneg : 0 ≤ dist q z.1) hD).2 (hbd q z.1)
  have hprod : δ * (t * ‖v‖) ≤ dist q z.1 ^ 2 := by
    calc
      δ * (t * ‖v‖) ≤ (t * ‖v‖ - radius z) * (t * ‖v‖ + radius z) :=
        mul_le_mul hm (le_add_of_nonneg_right (norm_nonneg _))
          (mul_nonneg ht0 hn.le) (hδ.le.trans hm)
      _ = dist q z.1 ^ 2 := by nlinarith only [hzz]
  have ht_calc : t * (δ * ‖v‖) = δ * ‖v‖ + (D ^ 2 + 1) := by
    dsimp [t]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (mul_pos hδ hn).ne']
  have hlarge : D ^ 2 < δ * (t * ‖v‖) := by
    rw [show δ * (t * ‖v‖) = t * (δ * ‖v‖) by ring, ht_calc]
    linarith [mul_pos hδ hn]
  exact (hlarge.trans_le (hprod.trans hb)).false

private theorem image_zero (G : SasakiData E) (H : SasakiData F)
    (D : ℝ) (hD : 0 ≤ D) (hbd : ∀ p q : B, dist p q ≤ D)
    (e : (Σ p, E p) ≃ (Σ q, F q))
    (he : ∀ a b, H.distSq (e a) (e b) = G.distSq a b)
    {p : B} {q : C} (h0 : e (zeroSection p) = zeroSection q) (x : B) :
    (e (zeroSection x)).2 = 0 := by
  let w := e (zeroSection x)
  have h_inv : ∀ a b, G.distSq (e.symm a) (e.symm b) = H.distSq a b := by
    intro a b
    simpa using (he (e.symm a) (e.symm b)).symm
  have h0_inv : e.symm (zeroSection q) = zeroSection p := by
    rw [← h0, Equiv.symm_apply_apply]
  have hmin (v : F q) : H.distSq (zeroSection q) w ≤ H.distSq ⟨q, v⟩ w := by
    have hy := map_fiber H G D hD hbd e.symm h_inv h0_inv v
    have hw' : e.symm w = zeroSection x := e.symm_apply_apply _
    rw [← h_inv (zeroSection q) w, ← h_inv ⟨q, v⟩ w, h0_inv, hw', zero_dist, dist_zero, hy]
    have hz : radius (zeroSection x : Σ b, E b) = 0 := norm_zero
    change dist p x ^ 2 + radius (zeroSection x : Σ b, E b) ^ 2 ≤ _
    rw [hz]
    linarith [sq_nonneg (radius (e.symm ⟨q, v⟩))]
  have hle := length_sq_inf H (p := q) (q := w.1)
      (s := H.distSq (zeroSection q) w) (by
    intro c
    let v := (H.transport c).symm w.2
    have h := cost_upper H (a := ⟨q, v⟩) (b := w) c
    have hv : H.transport c v = w.2 := (H.transport c).apply_symm_apply w.2
    have hc : H.cost ⟨q, v⟩ w c = H.length c ^ 2 := by
      simp [SasakiData.cost, hv]
    rw [hc] at h
    exact (hmin v).trans h)
  rw [zero_dist] at hle
  have hsq : radius w ^ 2 ≤ (0 : ℝ) ^ 2 := by linarith
  have hr : radius w = 0 :=
    le_antisymm (le_of_sq_le_sq hsq le_rfl) (norm_nonneg _)
  exact norm_eq_zero.mp hr

end OMA.S_mo_315791

open OMA.S_mo_315791

theorem OMA.solution : type_of% @OMA.S_mo_315791.main := by
  intro I _ M _ _ V _ _ G bounded perm iso hiso X hgraph hIsoZero
  have hall (j : I) (p : M j) (hp : X j p = 0) : ∀ q, X j q = 0 := by
    obtain ⟨i, rfl⟩ := perm.surjective j
    have hz : zeroSection p ∈ Set.range (fun b => (⟨b, X (perm i) b⟩ :
        Σ q, V (perm i) q)) := ⟨p, by simp [zeroSection, hp]⟩
    rw [← hgraph] at hz
    obtain ⟨a, ha⟩ := hz
    intro q
    have hw : (⟨q, X (perm i) q⟩ : Σ b, V (perm i) b) ∈
        Set.range (fun p => iso i (zeroSection p)) := by
      rw [hgraph]
      exact Set.mem_range_self q
    obtain ⟨b, hb⟩ := hw
    obtain ⟨D, hD, hbd⟩ := bounded i
    have hh := image_zero (G i) (G (perm i)) D hD hbd (iso i) (hiso i) ha b
    change iso i (zeroSection b) = ⟨q, X (perm i) q⟩ at hb
    rw [hb] at hh
    exact hh
  have hone (i : I) (p : M i) (hp : X i p = 0) : ∀ q : M i, q = p := by
    obtain ⟨r, hr, h⟩ := hIsoZero i p hp
    have hball : Metric.ball p r = {p} := by
      ext q
      constructor
      · intro hq
        exact Set.mem_singleton_iff.mpr (h q hq (hall i p hp q))
      · intro hq
        rw [Set.mem_singleton_iff.mp hq]
        exact Metric.mem_ball_self hr
    have hc : IsClopen ({p} : Set (M i)) := ⟨isClosed_singleton, by
      rw [← hball]
      exact Metric.isOpen_ball⟩
    intro q
    have hu := hc.eq_univ ⟨p, rfl⟩
    have hq : q ∈ ({p} : Set (M i)) := by rw [hu]; trivial
    exact Set.mem_singleton_iff.mp hq
  let f : {p : (Σ i, M i) // X p.1 p.2 = 0} → I := fun p => p.val.1
  have hf : Function.Injective f := by
    rintro ⟨⟨i, p⟩, hp⟩ ⟨⟨j, q⟩, hq⟩ hij
    change i = j at hij
    subst j
    have heq := hone i p hp q
    subst q
    rfl
  refine ⟨?_, Finite.of_injective f hf, ?_⟩
  · intro i hi p hp
    obtain ⟨a, b, hab⟩ := hi
    exact hab ((hone i p hp a).trans (hone i p hp b).symm)
  · let _ := Fintype.ofInjective f hf
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf
