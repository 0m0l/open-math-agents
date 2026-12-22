import OMAReductions.R_oeis_a387045_R1

/-!
Proves the lattice disk perturbation lemma for A387045.
Credit: @nixhound for the parent reduction and @max-otc for the statement.

A nearby center with irrational second coordinate and first coordinate outside
a countable exceptional set has distinct squared distances to all lattice sites.
Finite bounded lattice sets and continuity preserve the low interior count.
Ordering a finite set of squared distances then realizes the required count.
The infinitude conjecture and the other reduction hypotheses remain open.
-/

open Set Filter
open scoped Topology

private def ds (a b : ℝ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) - a)^2 + ((p.2 : ℝ) - b)^2

private lemma ds_nonneg (a b : ℝ) (p : ℤ × ℤ) : 0 ≤ ds a b p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma finite_disk (a b B : ℝ) : {p : ℤ × ℤ | ds a b p ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b| + |B| + 2)
  refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  intro p hp
  change ((p.1 : ℝ)-a)^2 + ((p.2 : ℝ)-b)^2 ≤ B at hp
  have ha := le_abs_self a
  have hna := neg_le_abs a
  have hb := le_abs_self b
  have hnb := neg_le_abs b
  have hB := le_abs_self B
  have hab := abs_nonneg a
  have hbb := abs_nonneg b
  have hBB := abs_nonneg B
  have h1 : -(N : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ)-a-1),
      sq_nonneg ((p.1 : ℝ)-a+1), sq_nonneg ((p.2 : ℝ)-b)]
  have h2 : -(N : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.2 : ℝ)-b-1),
      sq_nonneg ((p.2 : ℝ)-b+1), sq_nonneg ((p.1 : ℝ)-a)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma generic_center (x y ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, |a-x| < ε ∧ |b-y| < ε ∧ Function.Injective (ds a b) := by
  obtain ⟨b, hb, hby1, hby2⟩ := exists_irrational_btwn (show y-ε < y+ε by linarith)
  let bad : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun pq =>
    ((pq.1.1 : ℝ)^2 + (pq.1.2 : ℝ)^2 - (pq.2.1 : ℝ)^2 - (pq.2.2 : ℝ)^2
      - 2*b*((pq.1.2 : ℝ)-pq.2.2)) / (2*((pq.1.1 : ℝ)-pq.2.1))
  obtain ⟨a, ha, hax1, hax2⟩ := ((Set.countable_range bad).dense_compl ℝ).exists_between
    (show x-ε < x+ε by linarith)
  refine ⟨a, b, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro p q hpq
  dsimp only [ds] at hpq
  by_cases hfst : p.1 = q.1
  · have hsnd : p.2 = q.2 := by
      by_contra hn
      have hn' : (p.2 : ℝ) ≠ q.2 := by exact_mod_cast hn
      have he : b = ((p.2+q.2 : ℤ) : ℝ) / 2 := by
        push_cast
        apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
        have hf : (p.1 : ℝ) = q.1 := by exact_mod_cast hfst
        rw [hf] at hpq
        have hh : ((p.2 : ℝ)-q.2) * (2*b-((p.2 : ℝ)+q.2)) = 0 := by
          nlinarith [hpq]
        have hh' := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn')
        linarith
      exact hb.ne_rational (p.2+q.2) 2 he
    exact Prod.ext hfst hsnd
  · exfalso
    apply ha
    refine ⟨(p,q), ?_⟩
    dsimp only [bad]
    have hn : (p.1 : ℝ) ≠ q.1 := by exact_mod_cast hfst
    apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))).2
    nlinarith [hpq]

private lemma stable_inner (x y r u : ℝ) (hu : 0 ≤ u) (hur : u < r) :
    ∃ ε > 0, ∀ a b : ℝ, |a-x| < ε → |b-y| < ε →
      {p : ℤ × ℤ | ds a b p ≤ u^2} ⊆ {p | ds x y p < r^2} := by
  let S := {p : ℤ × ℤ | ds x y p ≤ 2*u^2+4}
  have hS : S.Finite := finite_disk x y _
  have he : ∀ᶠ c : ℝ × ℝ in 𝓝 (x,y),
      ∀ p ∈ S, r^2 ≤ ds x y p → u^2 < ds c.1 c.2 p := by
    apply hS.eventually_all.mpr
    intro p hp
    by_cases h : r^2 ≤ ds x y p
    · have hcont : Continuous (fun c : ℝ × ℝ => ds c.1 c.2 p) := by
        unfold ds
        fun_prop
      have hlt : u^2 < ds x y p := lt_of_lt_of_le (by nlinarith) h
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hlt)] with c hc
      exact fun _ => hc
    · exact Filter.Eventually.of_forall (fun _ hh => (h hh).elim)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro a b ha hb p hp
  have hax : |a-x| < 1 := lt_of_lt_of_le ha (min_le_right _ _)
  have hby : |b-y| < 1 := lt_of_lt_of_le hb (min_le_right _ _)
  have hdist : dist (a,b) (x,y) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨lt_of_lt_of_le ha (min_le_left _ _), lt_of_lt_of_le hb (min_le_left _ _)⟩
  have hax2 : (a-x)^2 < 1 := by nlinarith [(abs_lt.mp hax).1, (abs_lt.mp hax).2]
  have hby2 : (b-y)^2 < 1 := by nlinarith [(abs_lt.mp hby).1, (abs_lt.mp hby).2]
  have hpS : p ∈ S := by
    change ds x y p ≤ 2*u^2+4
    change ds a b p ≤ u^2 at hp
    dsimp only [ds] at hp ⊢
    nlinarith [sq_nonneg ((p.1 : ℝ)-a-(a-x)), sq_nonneg ((p.2 : ℝ)-b-(b-y))]
  change ds x y p < r^2
  by_contra hn
  exact (not_lt_of_ge hp) (hd hdist p hpS (le_of_not_gt hn))

private lemma select_level (a b B : ℝ) (k : ℕ) (hinj : Function.Injective (ds a b))
    (hk : k < Set.ncard {p : ℤ × ℤ | ds a b p ≤ B}) :
    ∃ v : ℝ, v ≤ B ∧ Set.ncard {p : ℤ × ℤ | ds a b p < v} = k := by
  classical
  let S := (finite_disk a b B).toFinset
  let V := S.image (ds a b)
  have hcard : V.card = Set.ncard {p : ℤ × ℤ | ds a b p ≤ B} := by
    dsimp only [V]
    rw [Finset.card_image_of_injective _ hinj]
    exact (Set.ncard_eq_toFinset_card _ (finite_disk a b B)).symm
  have hkV : k < V.card := by omega
  let e := V.orderEmbOfFin rfl
  let i : Fin V.card := ⟨k,hkV⟩
  let v := e i
  have hvV : v ∈ V := V.orderEmbOfFin_mem rfl i
  obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp hvV
  have hvB : v ≤ B := by
    have hpB : ds a b p ≤ B := (finite_disk a b B).mem_toFinset.mp hp
    simpa only [hpv] using hpB
  refine ⟨v,hvB,?_⟩
  have he_image : (V.filter (· < v)) = (Finset.Iio i).image e := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hz,hzv⟩
      have hzrange : z ∈ Set.range e := by
        rw [show Set.range e = (V : Set ℝ) from V.range_orderEmbOfFin rfl]
        exact hz
      obtain ⟨j,rfl⟩ := hzrange
      exact ⟨j, e.lt_iff_lt.mp hzv, rfl⟩
    · rintro ⟨j,hji,rfl⟩
      exact ⟨V.orderEmbOfFin_mem rfl j, e.strictMono hji⟩
  have he_count : (V.filter (· < v)).card = k := by
    rw [he_image, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]
  have hset : ds a b '' {p | ds a b p < v} = (V.filter (· < v) : Set ℝ) := by
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr (hp.le.trans hvB), rfl⟩,hp⟩
    · rintro ⟨hz,hzv⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p,hzv,rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset]
  exact he_count

private lemma disk_intermediate (k : ℕ) (x y r : ℝ) (hr : 0 < r)
    (hlo : Set.ncard {p : ℤ × ℤ | ds x y p < r^2} < k)
    (hhi : k < Set.ncard {p : ℤ × ℤ | ds x y p ≤ r^2})
    (t : ℝ) (ht : t < r) :
    ∃ s : ℝ, 0 < s ∧ t < s ∧ ∃ a b : ℝ,
      Set.ncard {p : ℤ × ℤ | ds a b p < s^2} = k := by
  classical
  let u := (max t 0 + r)/2
  have hmax : max t 0 < r := max_lt ht hr
  have hut : t < u := by dsimp [u]; have := le_max_left t 0; linarith
  have hu : 0 < u := by dsimp [u]; have := le_max_right t 0; linarith
  have hur : u < r := by dsimp [u]; linarith
  obtain ⟨ε,hε,hstable⟩ := stable_inner x y r u hu.le hur
  obtain ⟨a,b,ha,hb,hinj⟩ := generic_center x y ε hε
  have hlow : Set.ncard {p : ℤ × ℤ | ds a b p ≤ u^2} < k := by
    refine lt_of_le_of_lt (Set.ncard_le_ncard (hstable a b ha hb) ?_) hlo
    exact (finite_disk x y (r^2)).subset (fun p (hp : ds x y p < r^2) => hp.le)
  let C := (finite_disk x y (r^2)).toFinset
  have hc : k < C.card := by
    rwa [Set.ncard_eq_toFinset_card _ (finite_disk x y (r^2))] at hhi
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  let B := C.sup' hne (ds a b)
  have hsub : (C : Set (ℤ × ℤ)) ⊆ {p | ds a b p ≤ B} := by
    intro p hp
    exact Finset.le_sup' (ds a b) hp
  have hhigh : k < Set.ncard {p : ℤ × ℤ | ds a b p ≤ B} := by
    have hh := Set.ncard_le_ncard hsub (finite_disk a b B)
    rw [Set.ncard_coe_finset] at hh
    omega
  obtain ⟨v,hvB,hv⟩ := select_level a b B k hinj hhigh
  have huv : u^2 < v := by
    by_contra hn
    have hs : {p : ℤ × ℤ | ds a b p < v} ⊆ {p | ds a b p ≤ u^2} :=
      fun _ hp => hp.le.trans (le_of_not_gt hn)
    have hh := Set.ncard_le_ncard hs (finite_disk a b (u^2))
    rw [hv] at hh
    omega
  have hv0 : 0 < v := lt_of_le_of_lt (sq_nonneg u) huv
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hus : u < Real.sqrt v := by
    nlinarith [Real.sq_sqrt hv0.le]
  refine ⟨Real.sqrt v, hs, hut.trans hus, a, b, ?_⟩
  rwa [Real.sq_sqrt hv0.le]

theorem OMA.solution : OMA.R_oeis_a387045_R1.H2 := by
  intro k x y r hr hlo hhi t ht
  obtain ⟨s, hs, hts, a, b, hcnt⟩ := disk_intermediate k x y r hr hlo hhi t ht
  exact ⟨s, ⟨hs, a, b, hcnt⟩, hts⟩
