import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1

-- Credit: @longvvy

/-! Find three parallel cuts traversed by many four-point lines. -/

open EuclideanGeometry Finset
open scoped Classical

private lemma projection (V : Finset ℝ²) :
    ∃ u : ℝ² →ₗ[ℝ] ℝ, Set.InjOn u V := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((V ×ˢ V).image fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  let u : ℝ² →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 + t * p 1
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  refine ⟨u, ?_⟩
  intro p hp q hq h
  change p 0 + t * p 1 = q 0 + t * q 1 at h
  by_cases e : p 1 = q 1
  · rw [e] at h
    ext i
    fin_cases i
    · exact add_right_cancel h
    · exact e
  · apply False.elim ∘ ht
    refine mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr e)).2
    linarith

/-- Split the projected order into at most k consecutive intervals.
The remainder of the rank recovers a point within its interval. -/
private lemma partitionOrder (V : Finset ℝ²) (k : ℕ) (hk : 0 < k) :
    ∃ (u : ℝ² →ₗ[ℝ] ℝ) (b : ℝ² → ℕ),
      (∀ p ∈ V, b p < k) ∧ (∀ p q, b p < b q → u p < u q) ∧
      ∀ i, (V.filter (fun p => b p = i)).card ≤ V.card / k + 1 := by
  obtain ⟨u, hu⟩ := projection V
  let r (p : ℝ²) := (V.filter (fun x => u x < u p)).card
  have mono (p q : ℝ²) (h : u p ≤ u q) :
      V.filter (fun x => u x < u p) ⊆ V.filter (fun x => u x < u q) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_le h⟩
  have strict (p q : ℝ²) (hp : p ∈ V) (h : u p < u q) : r p < r q :=
    card_lt_card ((ssubset_iff_of_subset (mono p q h.le)).mpr
      ⟨p, mem_filter.mpr ⟨hp,h⟩, fun he => (lt_irrefl _) (mem_filter.mp he).2⟩)
  have inj : Set.InjOn r V := by
    intro p hp q hq he
    apply hu hp hq
    exact le_antisymm (le_of_not_gt fun h => (strict q p hq h).ne he.symm)
      (le_of_not_gt fun h => (strict p q hp h).ne he)
  let m := V.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨u, fun p => r p / m, ?_, ?_, ?_⟩
  · intro p hp
    have hr : r p < V.card := card_lt_card (filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩)
    apply (Nat.div_lt_iff_lt_mul hm).2
    apply hr.trans
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_self _)
  · intro p q h
    exact lt_of_not_ge fun e => h.not_ge (Nat.div_le_div_right (card_le_card (mono q p e)))
  · intro i
    refine (card_le_card_of_injOn (t := range m) (fun p => r p % m) ?_ ?_).trans (card_range m).le
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
    · intro p hp q hq he
      obtain ⟨hpV, ep⟩ := mem_filter.mp hp
      obtain ⟨hqV, eq⟩ := mem_filter.mp hq
      change r p / m = i at ep
      change r q / m = i at eq
      change r p % m = r q % m at he
      apply inj hpV hqV
      exact (Nat.div_add_mod (r p) m).symm.trans (by rw [ep, he, ← eq, Nat.div_add_mod])

private abbrev PlaneLine := AffineSubspace ℝ ℝ²

private noncomputable def hits (V : Finset ℝ²) (L : PlaneLine) :=
  V.filter fun p => p ∈ L

private lemma four {V : Finset ℝ²} {L : PlaneLine}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) : (hits V L).card = 4 := by
  have e : (hits V L : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext p
    simp [hits, and_comm]
  rw [← Set.ncard_coe_finset, e]
  exact hL.2

private lemma determined {V : Finset ℝ²} {L : PlaneLine} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨x, _, y, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply ((T.finite_toSet.prod T.finite_toSet).image
    (fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2])).subset
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨(p,q), ⟨hp,hq⟩, rfl⟩

private noncomputable def family (T : Finset ℝ²) := (lines_finite T).toFinset

private lemma mem_family {T : Finset ℝ²} {L : PlaneLine} :
    L ∈ family T ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
  Set.Finite.mem_toFinset _

/-- Sum the degree assumption over points, counting every line four times. -/
private lemma line_count (T : Finset ℝ²) (δ : ℝ)
    (hdeg : ∀ p ∈ T, δ * T.card ≤
      (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ)) :
    δ * (T.card : ℝ)^2 ≤ 4 * ((family T).card : ℝ) := by
  calc
    _ = ∑ _p ∈ T, δ * (T.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ T, (((family T).filter fun L => p ∈ L).card : ℝ) := by
      refine sum_le_sum fun p hp => (hdeg p hp).trans ?_
      have e : (↑((family T).filter fun L => p ∈ L) : Set PlaneLine) =
          {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L} := by
        ext L
        simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_family]
      rw [← e, Set.ncard_coe_finset]
    _ = ∑ L ∈ family T, ((hits T L).card : ℝ) := by
      simp only [hits, natCast_card_filter]
      rw [sum_comm]
    _ = ∑ _L ∈ family T, (4 : ℝ) := by
      refine sum_congr rfl fun L hL => ?_
      rw [four (mem_family.mp hL)]
      norm_num
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Cover discarded lines by joining each point to points in its own block. -/
private lemma collision_bound {V : Finset ℝ²} {F : Finset PlaneLine}
    (hf : F ⊆ family V) (b : ℝ² → ℕ) (m : ℕ)
    (hm : ∀ i, (V.filter (fun p => b p = i)).card ≤ m)
    (bad : ∀ L ∈ F, ((hits V L).image b).card ≠ 4) :
    F.card ≤ V.card * m := by
  let P (x : ℝ²) := (V.filter fun y => b y = b x).image fun y => line[ℝ, x, y]
  have sub : F ⊆ V.biUnion P := by
    intro L hL
    have h := mem_family.mp (hf hL)
    have lt : ((hits V L).image b).card < (hits V L).card :=
      lt_of_le_of_ne card_image_le (by rw [four h]; exact bad L hL)
    obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_image_lt lt
    obtain ⟨hxV,hxL⟩ := mem_filter.mp hx
    obtain ⟨hyV,hyL⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨x,hxV,mem_image.mpr
      ⟨y,mem_filter.mpr ⟨hyV,e.symm⟩,determined h hxL hyL ne⟩⟩
  calc
    _ ≤ (V.biUnion P).card := card_le_card sub
    _ ≤ ∑ x ∈ V, (P x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ V, m := sum_le_sum fun x _ => card_image_le.trans (hm (b x))
    _ = _ := by simp

private lemma largest_fiber {α β : Type} (G : Finset α) (K : Finset β) (f : α → β)
    (hg : G.Nonempty) (hf : ∀ z ∈ G, f z ∈ K) :
    ∃ D ⊆ G, D.Nonempty ∧ G.card ≤ K.card * D.card ∧
      ∀ x ∈ D, ∀ y ∈ D, f x = f y := by
  obtain ⟨z,hzG,hz⟩ := exists_max_image G (fun z => (G.filter fun w => f w = f z).card) hg
  let D := G.filter fun w => f w = f z
  have h : G.card ≤ D.card * (G.image f).card := by
    apply card_le_mul_card_image
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact hz w hw
  have sub : G.image f ⊆ K := image_subset_iff.mpr hf
  refine ⟨D, filter_subset .., ?_, ?_, fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  · exact ⟨z, mem_filter.mpr ⟨hzG,rfl⟩⟩
  · rw [mul_comm]
    exact h.trans (Nat.mul_le_mul_left _ (card_le_card sub))

private lemma loss_estimate {δ : ℝ} {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hδ : 16 ≤ δ * k) :
    (n : ℝ) * ((n / k : ℕ) + (1 : ℝ)) ≤ δ / 8 * (n : ℝ)^2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : ((n / k : ℕ) + (1 : ℝ)) * k ≤ 2 * n := by
    rw [add_mul, one_mul]
    have h : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
    have h' : (k : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_right _ hk'
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hδ (sq_nonneg (n : ℝ))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1.H1 := by
  intro δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (max 4 (16 / δ))
  have hk4 : 4 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le : (4 : ℝ) ≤ k)
  have hk0 : 0 < k := by omega
  have hkδ : 16 ≤ δ * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hk)).le
  let K := powersetCard 4 (range k)
  have hK : 0 < (K.card : ℝ) := by
    unfold K
    rw [card_powersetCard, card_range]
    exact_mod_cast Nat.choose_pos hk4
  let η := δ / (8 * K.card)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, k, ?_⟩
  intro T hn _ hdeg
  have hn' : 0 < (T.card : ℝ) := by exact_mod_cast hk0.trans_le hn
  obtain ⟨u,b,hb,order,block⟩ := partitionOrder T k hk0
  let labels (L : PlaneLine) := (hits T L).image b
  let good (L : PlaneLine) := (labels L).card = 4
  let G := (family T).filter good
  let F := (family T).filter fun L => ¬ good L
  have loss : (F.card : ℝ) ≤ δ / 8 * (T.card : ℝ)^2 := by
    have bound := collision_bound (show F ⊆ family T from filter_subset ..)
      b _ block (fun L hL => (mem_filter.mp hL).2)
    exact le_trans (by exact_mod_cast bound) (loss_estimate hk0 hn hkδ)
  have retained : δ / 8 * (T.card : ℝ)^2 ≤ G.card := by
    have split : (G.card : ℝ) + F.card = (family T).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := family T) good
    linarith only [split, loss, line_count T δ hdeg]
  have hg : G.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) retained))
  have maps : ∀ L ∈ G, labels L ∈ K := by
    intro L hL
    refine mem_powersetCard.mpr ⟨?_, (mem_filter.mp hL).2⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (hb x (mem_filter.mp hx).1)
  obtain ⟨D,sub,ne,large,same⟩ := largest_fiber G K labels hg maps
  have dense : η * (T.card : ℝ)^2 ≤ D.card := by
    have big : (G.card : ℝ) ≤ K.card * (D.card : ℝ) := by exact_mod_cast large
    apply le_of_mul_le_mul_left _ hK
    calc
      _ = δ / 8 * (T.card : ℝ)^2 := by unfold η; field_simp
      _ ≤ _ := retained.trans big
  -- Enumerate the four shared blocks and minimize the projection on each.
  obtain ⟨M,hM⟩ := ne
  let J := labels M
  have hj : J.card = 4 := (mem_filter.mp (sub hM)).2
  let e := J.orderEmbOfFin hj
  let B (i : Fin 4) := T.filter fun x => b x = e i
  have visit (L : PlaneLine) (hL : L ∈ D) (i : Fin 4) : ∃ x ∈ B i, x ∈ L := by
    have hi : e i ∈ labels L := by
      rw [same L hL M hM]
      exact J.orderEmbOfFin_mem hj i
    obtain ⟨x,hx,ex⟩ := mem_image.mp hi
    obtain ⟨hxT,hxL⟩ := mem_filter.mp hx
    exact ⟨x,mem_filter.mpr ⟨hxT,ex⟩,hxL⟩
  have nonempty (i : Fin 4) : (B i).Nonempty := by
    obtain ⟨x,hx,_⟩ := visit M hM i
    exact ⟨x,hx⟩
  choose y hy hmin using fun i => exists_min_image (B i) u (nonempty i)
  have before {i j : Fin 4} (hij : i < j) {x : ℝ²} (hx : x ∈ B i) : u x < u (y j) := by
    apply order
    exact lt_of_eq_of_lt (mem_filter.mp hx).2
      ((e.strictMono hij).trans_eq (mem_filter.mp (hy j)).2.symm)
  refine ⟨u, u (y 1), u (y 2), u (y 3), before (by decide) (hy 1),
    before (by decide) (hy 2), dense.trans (Nat.cast_le.mpr ?_)⟩
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((lines_finite T).subset (Set.sep_subset _ _))
  intro L hL
  obtain ⟨p,hp,ep⟩ := visit L hL 0
  obtain ⟨q,hq,eq⟩ := visit L hL 1
  obtain ⟨r,hr,er⟩ := visit L hL 2
  obtain ⟨s,hs,es⟩ := visit L hL 3
  exact ⟨mem_family.mp (mem_filter.mp (sub hL)).1,
    ⟨p,(mem_filter.mp hp).1,ep,before (by decide) hp⟩,
    ⟨q,(mem_filter.mp hq).1,eq,hmin 1 q hq,before (by decide) hq⟩,
    ⟨r,(mem_filter.mp hr).1,er,hmin 2 r hr,before (by decide) hr⟩,
    ⟨s,(mem_filter.mp hs).1,es,hmin 3 s hs⟩⟩
