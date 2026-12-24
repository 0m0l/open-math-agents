import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1

-- Credit: @longvvy

/-! Find three parallel cuts traversed by many four-point lines. -/

open Finset OMA.R_Erdos101_erdos_101_R10
open scoped Classical

private abbrev Pt := Fin 2 → ℝ
private abbrev PlaneLine := Fin 3 → ℝ

private noncomputable def proj (t : ℝ) (p : Pt) := p 0 + t * p 1

private lemma projection (V : Finset Pt) :
    ∃ t : ℝ, Set.InjOn (proj t) V := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((V ×ˢ V).image fun z : Pt × Pt => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  refine ⟨t, ?_⟩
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
private lemma partitionOrder (V : Finset Pt) (k : ℕ) (hk : 0 < k) :
    ∃ (t : ℝ) (b : Pt → ℕ),
      (∀ p ∈ V, b p < k) ∧ (∀ p q, b p < b q → proj t p < proj t q) ∧
      ∀ i, (V.filter (fun p => b p = i)).card ≤ V.card / k + 1 := by
  obtain ⟨t, hu⟩ := projection V
  let u := proj t
  let r (p : Pt) := (V.filter (fun x => u x < u p)).card
  have mono (p q : Pt) (h : u p ≤ u q) :
      V.filter (fun x => u x < u p) ⊆ V.filter (fun x => u x < u q) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_le h⟩
  have strict (p q : Pt) (hp : p ∈ V) (h : u p < u q) : r p < r q :=
    card_lt_card ((ssubset_iff_of_subset (mono p q h.le)).mpr
      ⟨p, mem_filter.mpr ⟨hp,h⟩, fun he => (lt_irrefl _) (mem_filter.mp he).2⟩)
  have inj : Set.InjOn r V := by
    intro p hp q hq he
    apply hu hp hq
    exact le_antisymm (le_of_not_gt fun h => (strict q p hq h).ne he.symm)
      (le_of_not_gt fun h => (strict p q hp h).ne he)
  let m := V.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨t, fun p => r p / m, ?_, ?_, ?_⟩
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

private def canonical (n : PlaneLine) : Prop :=
  n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))

private def incident (n : PlaneLine) (p : Pt) : Prop :=
  n 0 * p 0 + n 1 * p 1 + n 2 = 0

private noncomputable def hits (V : Finset Pt) (n : PlaneLine) :=
  V.filter fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0

/-- The ancestor's stereographic correspondence gives uniqueness through a pair. -/
private lemma determined {p q : Pt} (hne : p ≠ q) {n m : PlaneLine}
    (hn : canonical n) (hm : canonical m)
    (hp : incident n p) (hq : incident n q) (hp' : incident m p) (hq' : incident m q) :
    n = m := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 p
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 q
  have hxy : x ≠ y := fun h => hne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp) h)
  exact north_plane_unique_of_two_sphere_pts (stereo_on_sphere x) (stereo_on_sphere y)
    (stereo_injective.ne hxy) hn hm
    ((stereo_line_iff_plane n x).mpr hp) ((stereo_line_iff_plane n y).mpr hq)
    ((stereo_line_iff_plane m x).mpr hp') ((stereo_line_iff_plane m y).mpr hq')

/-- Cover discarded lines by joining each point to points in its own block. -/
private lemma collision_bound {V : Finset Pt} {F : Finset PlaneLine}
    (hf : ∀ L ∈ F, canonical L ∧ (hits V L).card = 4) (b : Pt → ℕ) (m : ℕ)
    (hm : ∀ i, (V.filter (fun p => b p = i)).card ≤ m)
    (bad : ∀ L ∈ F, ((hits V L).image b).card ≠ 4) :
    F.card ≤ V.card * m := by
  let join (x y : Pt) := Classical.epsilon fun L => canonical L ∧ incident L x ∧ incident L y
  let P (x : Pt) := (V.filter fun y => b y = b x).image (join x)
  have sub : F ⊆ V.biUnion P := by
    intro L hL
    obtain ⟨hc, four⟩ := hf L hL
    have lt : ((hits V L).image b).card < (hits V L).card :=
      lt_of_le_of_ne card_image_le (by rw [four]; exact bad L hL)
    obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_image_lt lt
    obtain ⟨hxV,hxL⟩ := mem_filter.mp hx
    obtain ⟨hyV,hyL⟩ := mem_filter.mp hy
    have hj : canonical (join x y) ∧ incident (join x y) x ∧ incident (join x y) y :=
      Classical.epsilon_spec (show ∃ n, canonical n ∧ incident n x ∧ incident n y from
        ⟨L,hc,hxL,hyL⟩)
    exact mem_biUnion.mpr ⟨x,hxV,mem_image.mpr
      ⟨y,mem_filter.mpr ⟨hyV,e.symm⟩,determined ne hj.1 hc hj.2.1 hj.2.2 hxL hyL⟩⟩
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
    (hδ : 4 ≤ δ * k) :
    (n : ℝ) * ((n / k : ℕ) + (1 : ℝ)) ≤ δ / 2 * (n : ℝ)^2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : ((n / k : ℕ) + (1 : ℝ)) * k ≤ 2 * n := by
    rw [add_mul, one_mul]
    have h : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
    have h' : (k : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_right _ hk'
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hδ (sq_nonneg (n : ℝ))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1.H1 := by
  intro δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (max 4 (4 / δ))
  have hk4 : 4 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le : (4 : ℝ) ≤ k)
  have hk0 : 0 < k := by omega
  have hkδ : 4 ≤ δ * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hk)).le
  let K := powersetCard 4 (range k)
  have hK : 0 < (K.card : ℝ) := by
    unfold K
    rw [card_powersetCard, card_range]
    exact_mod_cast Nat.choose_pos hk4
  let η := δ / (2 * K.card)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, k, ?_⟩
  intro T C hn hC hdeg
  have hn' : 0 < (T.card : ℝ) := by exact_mod_cast hk0.trans_le hn
  obtain ⟨t,b,hb,order,block⟩ := partitionOrder T k hk0
  let u := proj t
  let labels (L : PlaneLine) := (hits T L).image b
  let good (L : PlaneLine) := (labels L).card = 4
  let G := C.filter good
  let F := C.filter fun L => ¬ good L
  have loss : (F.card : ℝ) ≤ δ / 2 * (T.card : ℝ)^2 := by
    have bound := collision_bound (V := T) (F := F) (fun L hL => hC L (mem_filter.mp hL).1)
      b _ block (fun L hL => (mem_filter.mp hL).2)
    exact le_trans (by exact_mod_cast bound) (loss_estimate hk0 hn hkδ)
  have retained : δ / 2 * (T.card : ℝ)^2 ≤ G.card := by
    have split : (G.card : ℝ) + F.card = C.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := C) good
    linarith only [split, loss, hdeg]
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
      _ = δ / 2 * (T.card : ℝ)^2 := by unfold η; field_simp
      _ ≤ _ := retained.trans big
  -- Enumerate the four shared blocks and separate consecutive intervals.
  obtain ⟨M,hM⟩ := ne
  let J := labels M
  have hj : J.card = 4 := (mem_filter.mp (sub hM)).2
  let e := J.orderEmbOfFin hj
  let B (i : Fin 4) := T.filter fun x => b x = e i
  have visit (L : PlaneLine) (hL : L ∈ D) (i : Fin 4) : ∃ x ∈ B i, incident L x := by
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
  choose z hz hmax using fun i => exists_max_image (B i) u (nonempty i)
  have gap (i j : Fin 4) (hij : i < j) :
      ∃ a : ℝ, (∀ x ∈ B i, u x < a) ∧ (∀ x ∈ B j, a < u x) := by
    have h : u (z i) < u (y j) := by
      apply order
      exact lt_of_eq_of_lt (mem_filter.mp (hz i)).2
        ((e.strictMono hij).trans_eq (mem_filter.mp (hy j)).2.symm)
    obtain ⟨a,ha,ha'⟩ := exists_between h
    exact ⟨a, fun x hx => (hmax i x hx).trans_lt ha, fun x hx => ha'.trans_le (hmin j x hx)⟩
  obtain ⟨a,ha,ha'⟩ := gap 0 1 (by decide)
  obtain ⟨c,hc,hc'⟩ := gap 1 2 (by decide)
  obtain ⟨d,hd,hd'⟩ := gap 2 3 (by decide)
  refine ⟨D,t,a,c,d,sub.trans (filter_subset ..),dense,?_⟩
  intro L hL
  obtain ⟨p,hp,ep⟩ := visit L hL 0
  obtain ⟨q,hq,eq⟩ := visit L hL 1
  obtain ⟨r,hr,er⟩ := visit L hL 2
  obtain ⟨s,hs,es⟩ := visit L hL 3
  refine ⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,
    r,(mem_filter.mp hr).1,s,(mem_filter.mp hs).1,?_,
    ha p hp,ha' q hq,hc q hq,hc' r hr,hd r hr,hd' s hs⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ep
  · exact eq
  · exact er
  · exact es
