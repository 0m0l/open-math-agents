import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R2_H1_R1

-- Credit: @longvvy

/-! Extract ordered blocks by counting incidences of marked points with four-point lines. -/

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

private abbrev FlagSet := Finset (ℝ² × PlaneLine)

private def ValidFlags (V S : Finset ℝ²) (I : FlagSet) : Prop :=
  ∀ z ∈ I, z.1 ∈ S ∧ z.1 ∈ z.2 ∧ z.2 ∈ linesWithPointsFor 4 (V : Set ℝ²)

/-- Every discarded line occurs in the union of the pencils obtained by
joining each vertex to the other vertices in its own block. -/
private lemma collision_bound {V S : Finset ℝ²} {I : FlagSet} (hv : ValidFlags V S I)
    (hs : S ⊆ V) (b : ℝ² → ℕ) (m : ℕ)
    (hm : ∀ i, (V.filter (fun p => b p = i)).card ≤ m)
    (bad : ∀ z ∈ I, ((hits V z.2).image b).card ≠ 4) :
    I.card ≤ 4 * (V.card * m) := by
  let P (x : ℝ²) := (V.filter fun y => b y = b x).image fun y => line[ℝ, x, y]
  have sub : I.image Prod.snd ⊆ V.biUnion P := by
    intro L hL
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
    have h := (hv z hz).2.2
    have lt : ((hits V z.2).image b).card < (hits V z.2).card :=
      lt_of_le_of_ne card_image_le (by rw [four h]; exact bad z hz)
    obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_image_lt lt
    obtain ⟨hxV,hxL⟩ := mem_filter.mp hx
    obtain ⟨hyV,hyL⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨x,hxV,mem_image.mpr
      ⟨y,mem_filter.mpr ⟨hyV,e.symm⟩,determined h hxL hyL ne⟩⟩
  have bound : (V.biUnion P).card ≤ V.card * m := calc
    _ ≤ ∑ x ∈ V, (P x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ V, m := sum_le_sum fun x _ => card_image_le.trans (hm (b x))
    _ = _ := by simp
  refine (card_le_mul_card_image (f := Prod.snd) I 4 ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card sub).trans bound))
  intro L hL
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  rw [← four (hv z hz).2.2]
  apply card_le_card_of_injOn Prod.fst
  · intro w hw
    obtain ⟨hi,he⟩ := mem_filter.mp hw
    obtain ⟨hp,hl,_⟩ := hv w hi
    exact mem_filter.mpr ⟨hs hp, he ▸ hl⟩
  · intro w hw v hv' e
    exact Prod.ext e ((mem_filter.mp hw).2.trans (mem_filter.mp hv').2.symm)

private noncomputable def pencil (I : FlagSet) (p : ℝ²) :=
  (I.filter fun z => z.1 = p).image Prod.snd

private lemma pencil_card (I : FlagSet) (p : ℝ²) :
    (pencil I p).card = (I.filter fun z => z.1 = p).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

private lemma pencil_mem {I : FlagSet} {p : ℝ²} {L : PlaneLine}
    (h : L ∈ pencil I p) : (p,L) ∈ I := by
  obtain ⟨⟨x,M⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hi,he⟩ := mem_filter.mp hx
  change x = p at he
  subst x
  exact hi

private lemma degree_bound {V S : Finset ℝ²} {I : FlagSet} (hv : ValidFlags V S I)
    (p : ℝ²) : (pencil I p).card ≤ V.card := by
  apply card_le_card_of_forall_subsingleton (fun L q => line[ℝ, p, q] = L)
  · intro L hL
    obtain ⟨_,hp,h⟩ := hv (p,L) (pencil_mem hL)
    obtain ⟨q,hq,ne⟩ := exists_mem_ne (show 1 < (hits V L).card by rw [four h]; decide) p
    obtain ⟨hqV,hqL⟩ := mem_filter.mp hq
    exact ⟨q,hqV,determined h hp hqL ne.symm⟩
  · intro q _ L hL M hM
    exact hL.2.symm.trans hM.2

private lemma count_flags {V S : Finset ℝ²} {I : FlagSet} (hv : ValidFlags V S I) :
    (I.card : ℝ) = ∑ p ∈ S, ((pencil I p).card : ℝ) := by
  have h : Set.MapsTo Prod.fst (I : Set (ℝ² × PlaneLine)) S := fun z hz => (hv z hz).1
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  simp only [pencil_card]

/-- A dense family of incidences has many points of large degree. -/
private lemma prune {V S : Finset ℝ²} {I : FlagSet} (hv : ValidFlags V S I)
    (hs : S ⊆ V) (hn : 0 < (V.card : ℝ)) {a : ℝ} (ha : 0 < a)
    (hd : 2 * a * (V.card : ℝ)^2 ≤ I.card) :
    ∃ T ⊆ S, a * (V.card : ℝ) ≤ T.card ∧
      ∀ p ∈ T, a * (V.card : ℝ) ≤ (pencil I p).card := by
  let high (p : ℝ²) := a * (V.card : ℝ) ≤ (pencil I p).card
  let T := S.filter high
  refine ⟨T, filter_subset .., ?_, fun _ hp => (mem_filter.mp hp).2⟩
  have upper : (I.card : ℝ) ≤ S.card * (a * (V.card : ℝ)) + T.card * V.card := calc
    _ = _ := count_flags hv
    _ ≤ ∑ p ∈ S, (a * (V.card : ℝ) + if high p then (V.card : ℝ) else 0) := by
      apply sum_le_sum
      intro p _
      by_cases h : high p
      · rw [if_pos h]
        exact (Nat.cast_le.mpr (degree_bound hv p)).trans
          (le_add_of_nonneg_left (mul_pos ha hn).le)
      · rw [if_neg h, add_zero]
        exact le_of_not_ge h
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [T]
  have hs' : (S.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hs
  apply le_of_mul_le_mul_right _ hn
  linarith only [hd, upper, mul_le_mul_of_nonneg_right hs' (mul_pos ha hn).le]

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

private lemma loss_estimate {ρ : ℝ} {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hρ : 16 ≤ ρ^2 * k) :
    (4 : ℝ) * (n * ((n / k : ℕ) + (1 : ℝ))) ≤ ρ^2 / 2 * (n : ℝ)^2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : ((n / k : ℕ) + (1 : ℝ)) * k ≤ 2 * n := by
    rw [add_mul, one_mul]
    have h : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
    have h' : (k : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_right _ hk'
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hρ (sq_nonneg (n : ℝ))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2_H1_R1.H1 := by
  intro ρ hρ
  obtain ⟨k,hk⟩ := exists_nat_gt (16 / ρ^2)
  have hk0 : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : 0 < (k : ℝ))
  have hkρ : 16 ≤ ρ^2 * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hk).le
  let K := (range k).powerset ×ˢ range k
  have hK : 0 < (K.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show K.Nonempty from
      ⟨(∅,0), mem_product.mpr ⟨mem_powerset.mpr (empty_subset _), mem_range.mpr hk0⟩⟩)
  let a := ρ^2 / (4 * K.card)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, k, ?_⟩
  intro V S hn hs hmass hdeg
  have hn' : 0 < (V.card : ℝ) := by exact_mod_cast hk0.trans_le hn
  obtain ⟨u,b,hb,order,block⟩ := partitionOrder V k hk0
  -- Keep the mark as part of the incidence throughout the count.
  choose! A hsize hline using hdeg
  let I : FlagSet := S.biUnion fun p => (A p).image fun L => (p,L)
  have valid : ValidFlags V S I := by
    intro z hz
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hz
    obtain ⟨L,hL,rfl⟩ := mem_image.mp h
    exact ⟨hp,hline p hp L hL⟩
  have total : ρ^2 * (V.card : ℝ)^2 ≤ I.card := calc
    _ = (ρ * V.card) * (ρ * V.card) := by ring
    _ ≤ S.card * (ρ * V.card) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = ∑ _p ∈ S, ρ * (V.card : ℝ) := by simp
    _ ≤ ∑ p ∈ S, ((pencil I p).card : ℝ) := by
      apply sum_le_sum
      intro p hp
      refine (hsize p hp).trans (Nat.cast_le.mpr (card_le_card ?_))
      intro L hL
      exact mem_image.mpr ⟨(p,L), mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨L,hL,rfl⟩⟩,rfl⟩,rfl⟩
    _ = _ := (count_flags valid).symm
  let labels (L : PlaneLine) := (hits V L).image b
  let good (z : ℝ² × PlaneLine) := (labels z.2).card = 4
  let G := I.filter good
  let F := I.filter fun z => ¬ good z
  have loss : (F.card : ℝ) ≤ ρ^2 / 2 * (V.card : ℝ)^2 := by
    have hf : ValidFlags V S F := fun z hz => valid z (mem_filter.mp hz).1
    have bound := collision_bound hf hs b _ block (fun z hz => (mem_filter.mp hz).2)
    exact le_trans (by exact_mod_cast bound) (loss_estimate hk0 hn hkρ)
  have retained : ρ^2 / 2 * (V.card : ℝ)^2 ≤ G.card := by
    have split : (G.card : ℝ) + F.card = I.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := I) good
    linarith only [split, loss, total]
  have hg : G.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) retained))
  let key := fun z : ℝ² × PlaneLine => (labels z.2, b z.1)
  have maps : ∀ z ∈ G, key z ∈ K := by
    intro z hz
    have hp := (valid z (mem_filter.mp hz).1).1
    refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_range.mpr (hb _ (hs hp))⟩
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (hb x (mem_filter.mp hx).1)
  obtain ⟨D,sub,ne,large,same⟩ := largest_fiber G K key hg maps
  have vd : ValidFlags V S D := fun z hz => valid z (mem_filter.mp (sub hz)).1
  have dense : 2 * a * (V.card : ℝ)^2 ≤ D.card := by
    have big : (G.card : ℝ) ≤ K.card * (D.card : ℝ) := by exact_mod_cast large
    apply le_of_mul_le_mul_left _ hK
    calc
      _ = ρ^2 / 2 * (V.card : ℝ)^2 := by unfold a; field_simp; ring
      _ ≤ _ := retained.trans big
  obtain ⟨T,hTS,hT,ht⟩ := prune vd hs hn' ha dense
  -- Enumerate the common four labels in increasing order.
  obtain ⟨w,hw⟩ := ne
  let J := labels w.2
  have hj : J.card = 4 := (mem_filter.mp (sub hw)).2
  have mark : b w.1 ∈ J := mem_image.mpr
    ⟨w.1,mem_filter.mpr ⟨hs (vd w hw).1,(vd w hw).2.1⟩,rfl⟩
  obtain ⟨j,ej⟩ := Set.mem_range.mp
    (show b w.1 ∈ Set.range (J.orderEmbOfFin hj) by rw [range_orderEmbOfFin]; exact mark)
  let B := fun i : Fin 4 => V.filter fun x => b x = J.orderEmbOfFin hj i
  refine ⟨B,u,j,T,fun _ => filter_subset ..,?_,hTS,?_,hT,?_⟩
  · intro i l hil x hx y hy
    apply order
    exact lt_of_eq_of_lt (mem_filter.mp hx).2
      (((J.orderEmbOfFin hj).strictMono hil).trans_eq (mem_filter.mp hy).2.symm)
  · intro p hp
    have pos : 0 < ((pencil D p).card : ℝ) := (mul_pos ha hn').trans_le (ht p hp)
    obtain ⟨L,hL⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    have e : b p = b w.1 := congrArg Prod.snd (same (p,L) (pencil_mem hL) w hw)
    exact mem_filter.mpr ⟨hs (hTS hp),e.trans ej.symm⟩
  · intro p hp
    refine ⟨pencil D p,ht p hp,?_⟩
    intro L hL
    have hi := pencil_mem hL
    obtain ⟨_,hl,h4⟩ := vd (p,L) hi
    refine ⟨hl,h4,?_⟩
    intro i
    have e : labels L = J := congrArg Prod.fst (same (p,L) hi w hw)
    have hi' : J.orderEmbOfFin hj i ∈ labels L := by rw [e]; exact J.orderEmbOfFin_mem hj i
    obtain ⟨x,hx,ex⟩ := mem_image.mp hi'
    obtain ⟨hxV,hxL⟩ := mem_filter.mp hx
    exact ⟨x,mem_filter.mpr ⟨hxV,ex⟩,hxL⟩
