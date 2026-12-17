import OMAReductions.R_mo_380680_R1

-- Step mo-380680.R1.H2: hypothesis H2 of reduction mo-380680.R1
-- Credit: @sonyafarmer54-art
-- H2 := ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], Folner G → Folner (G ⧸ N)

/-- Size of the fibre of `F` over `q`. -/
def OMA.mo380680_f {α β : Type} [DecidableEq β] (π : α → β) (F : Finset α) (q : β) : ℕ :=
  (F.filter (fun x => π x = q)).card

/-- Level set: the points whose fibre has at least `t` elements. -/
def OMA.mo380680_E {α β : Type} [DecidableEq β] (π : α → β) (F : Finset α) (t : ℕ) : Finset β :=
  (F.image π).filter (fun q => t ≤ OMA.mo380680_f π F q)

/-- Layer cake: the level sets add up to `F`. -/
theorem OMA.mo380680_L1 {α β : Type} [DecidableEq β] (π : α → β) (F : Finset α) (M : ℕ)
    (hM : F.card ≤ M) :
    ∑ t ∈ Finset.Icc 1 M, (OMA.mo380680_E π F t).card = F.card := by
  unfold OMA.mo380680_E
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_card_image π F]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.card_filter]
  have hle : OMA.mo380680_f π F q ≤ M := (Finset.card_filter_le _ _).trans hM
  have hEq : (Finset.Icc 1 M).filter (fun t => t ≤ OMA.mo380680_f π F q) =
      Finset.Icc 1 (OMA.mo380680_f π F q) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hEq, Nat.card_Icc, Nat.add_sub_cancel]
  rfl

/-- Layer cake for a translation: if `φ` is injective and lies over `ψ`, the boundaries of the
level sets under `ψ` add up to at most the boundary of `F` under `φ`. -/
theorem OMA.mo380680_L2 {α β : Type} [DecidableEq α] [DecidableEq β] (π : α → β) (F : Finset α)
    (φ : α → α) (ψ : β → β) (hφ : Function.Injective φ) (hπ : ∀ x, π (φ x) = ψ (π x)) (M : ℕ) :
    ∑ t ∈ Finset.Icc 1 M,
        ((OMA.mo380680_E π F t).image ψ \ OMA.mo380680_E π F t).card ≤
      (F.image φ \ F).card := by
  have key : ∀ q' : β, OMA.mo380680_f π F q' ≤
      OMA.mo380680_f π F (ψ q') + OMA.mo380680_f π (F.image φ \ F) (ψ q') := by
    intro q'
    unfold OMA.mo380680_f
    have h1 : (F.filter (fun x => π x = q')).card =
        ((F.filter (fun x => π x = q')).image φ).card :=
      (Finset.card_image_of_injective _ hφ).symm
    rw [h1]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hxF, hxq⟩ := Finset.mem_filter.1 hx
    have hπy : π (φ x) = ψ q' := by rw [hπ, hxq]
    by_cases hyF : φ x ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyF, hπy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem φ hxF, hyF⟩, hπy⟩)
  have hterm : ∀ t ∈ Finset.Icc 1 M,
      ((OMA.mo380680_E π F t).image ψ \ OMA.mo380680_E π F t).card ≤
      (((F.image φ \ F).image π).filter (fun q => OMA.mo380680_f π F q < t ∧
        t ≤ OMA.mo380680_f π F q + OMA.mo380680_f π (F.image φ \ F) q)).card := by
    intro t ht
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq1
    have ht' : t ≤ OMA.mo380680_f π F q' := (Finset.mem_filter.1 hq').2
    have h1 := (Finset.mem_Icc.1 ht).1
    have hlt : OMA.mo380680_f π F (ψ q') < t := by
      by_contra hge'
      have hge : t ≤ OMA.mo380680_f π F (ψ q') := not_lt.1 hge'
      apply hq2
      refine Finset.mem_filter.2 ⟨?_, hge⟩
      have hpos : 0 < OMA.mo380680_f π F (ψ q') := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      obtain ⟨hxF, hxq⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_image.2 ⟨x, hxF, hxq⟩
    have hk := key q'
    refine Finset.mem_filter.2 ⟨?_, hlt, by omega⟩
    have hpos : 0 < OMA.mo380680_f π (F.image φ \ F) (ψ q') := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
    obtain ⟨hyD, hyq⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_image.2 ⟨y, hyD, hyq⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_card_image π (F.image φ \ F)]
  apply Finset.sum_le_sum
  intro q _
  rw [← Finset.card_filter]
  refine (Finset.card_le_card (t := Finset.Ioc (OMA.mo380680_f π F q)
    (OMA.mo380680_f π F q + OMA.mo380680_f π (F.image φ \ F) q)) ?_).trans ?_
  · intro t ht
    obtain ⟨_, ht1, ht2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_Ioc.2 ⟨ht1, ht2⟩
  · rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    exact le_of_eq rfl

/-- Følner's condition passes to quotients: push a Følner set forward along the quotient map and
pick a good level set of the fibre-counting function (Namioka's layer-cake argument). -/
theorem OMA.solution : OMA.R_mo_380680_R1.H2 := by
  classical
  intro G _ N _ hG S ε hε
  have hsurj : Function.Surjective (QuotientGroup.mk (s := N)) := QuotientGroup.mk_surjective
  have hσ : ∀ q : G ⧸ N, QuotientGroup.mk (s := N) (Function.surjInv hsurj q) = q :=
    fun q => Function.surjInv_eq hsurj q
  have hδ : 0 < ε / ((S.card : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨F, hFne, hF⟩ := hG (S.image (Function.surjInv hsurj)) (ε / ((S.card : ℝ) + 1)) hδ
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  have hs : ∀ s ∈ S, ((F.image (fun x => Function.surjInv hsurj s * x) \ F).card : ℝ) ≤
      ε / ((S.card : ℝ) + 1) * F.card := by
    intro s hsS
    have h := hF (Function.surjInv hsurj s) (Finset.mem_image_of_mem _ hsS)
    have hset : ((fun x => Function.surjInv hsurj s * x) '' (F : Set G)) \ (F : Set G) =
        ((F.image (fun x => Function.surjInv hsurj s * x) \ F : Finset G) : Set G) := by
      rw [Finset.coe_sdiff, Finset.coe_image]
    rw [hset, Set.ncard_coe_finset] at h
    exact h.le
  have hL1 := OMA.mo380680_L1 (QuotientGroup.mk (s := N)) F F.card le_rfl
  have hL2 : ∀ s ∈ S, ∑ t ∈ Finset.Icc 1 F.card,
      ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
        OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card ≤
      (F.image (fun x => Function.surjInv hsurj s * x) \ F).card := by
    intro s _
    refine OMA.mo380680_L2 (QuotientGroup.mk (s := N)) F
      (fun x => Function.surjInv hsurj s * x) (fun q => s * q) (mul_right_injective _) ?_ F.card
    intro x
    change QuotientGroup.mk (s := N) (Function.surjInv hsurj s) * QuotientGroup.mk (s := N) x = _
    rw [hσ]
  have hsum : ∑ t ∈ Finset.Icc 1 F.card, ∑ s ∈ S,
      (((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
        OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ) <
      ∑ t ∈ Finset.Icc 1 F.card,
        ε * ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ) := by
    have h1 : (∑ t ∈ Finset.Icc 1 F.card,
        ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ)) = F.card := by
      exact_mod_cast hL1
    rw [Finset.sum_comm, ← Finset.mul_sum, h1]
    have h2 : ∑ s ∈ S, ∑ t ∈ Finset.Icc 1 F.card,
        (((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
          OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ) ≤
        ∑ _s ∈ S, ε / ((S.card : ℝ) + 1) * F.card := by
      apply Finset.sum_le_sum
      intro s hsS
      refine le_trans ?_ (hs s hsS)
      exact_mod_cast hL2 s hsS
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hpos : 0 < ε / ((S.card : ℝ) + 1) * F.card := mul_pos hδ hFpos
    have h3 : ε * F.card = ((S.card : ℝ) + 1) * (ε / ((S.card : ℝ) + 1) * F.card) := by
      field_simp
    rw [h3]
    linarith
  obtain ⟨t, _, hlt⟩ := Finset.exists_lt_of_sum_lt hsum
  have hnn : (0 : ℝ) ≤ ∑ s ∈ S,
      (((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
        OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨OMA.mo380680_E (QuotientGroup.mk (s := N)) F t, ?_, ?_⟩
  · rw [← Finset.card_pos]
    by_contra h0
    have h0' : ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ) = 0 := by
      have : (OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card = 0 := by omega
      exact_mod_cast this
    rw [h0', mul_zero] at hlt
    linarith
  · intro s hsS
    have hset : ((fun x => s * x) ''
        ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t : Finset (G ⧸ N)) : Set (G ⧸ N))) \
        ((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t : Finset (G ⧸ N)) : Set (G ⧸ N)) =
        (((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
          OMA.mo380680_E (QuotientGroup.mk (s := N)) F t : Finset (G ⧸ N)) : Set (G ⧸ N)) := by
      rw [Finset.coe_sdiff, Finset.coe_image]
    rw [hset, Set.ncard_coe_finset]
    refine lt_of_le_of_lt ?_ hlt
    exact Finset.single_le_sum (f := fun s : G ⧸ N =>
      (((OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).image (fun q => s * q) \
        OMA.mo380680_E (QuotientGroup.mk (s := N)) F t).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hsS
