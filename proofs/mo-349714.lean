import OMAStatements.S_mo_349714

namespace OMA.S_mo_349714.Proof

universe u

private def nilpRes (H : Type u) [Group H] : Subgroup H :=
  ⨅ (K : Subgroup H) (hK : K.Normal)
    (_ : @Group.IsNilpotent (H ⧸ K) (@QuotientGroup.Quotient.group H _ K hK)), K

private lemma nilpRes_le {H : Type u} [Group H] (K : Subgroup H) [hK : K.Normal]
    [hN : Group.IsNilpotent (H ⧸ K)] : nilpRes H ≤ K :=
  iInf₂_le_of_le K hK (iInf_le (fun _ => K) hN)

private lemma nilpRes_map_le {H₁ H₂ : Type u} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (nilpRes H₁).map e.toMonoidHom ≤ nilpRes H₂ := by
  simp only [nilpRes, le_iInf_iff]
  intro K hK hN
  have : K.Normal := hK
  have : Group.IsNilpotent (H₂ ⧸ K) := hN
  let K₁ : Subgroup H₁ := K.comap e.toMonoidHom
  have : K₁.Normal := inferInstance
  have hker : K₁ = ((QuotientGroup.mk' K).comp e.toMonoidHom).ker := by
    ext x
    change e x ∈ K ↔ (QuotientGroup.mk' K) (e x) = 1
    exact (QuotientGroup.eq_one_iff (e x)).symm
  let e_bar : H₁ ⧸ K₁ ≃* H₂ ⧸ K :=
    QuotientGroup.quotientMulEquivOfEq hker |>.trans
      (QuotientGroup.quotientKerEquivOfSurjective
        ((QuotientGroup.mk' K).comp e.toMonoidHom)
        (fun y => by
          obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
          exact ⟨e.symm z, by simp⟩))
  have : Group.IsNilpotent (H₁ ⧸ K₁) := (Group.isNilpotent_congr e_bar).mpr hN
  have hle : nilpRes H₁ ≤ K₁ := nilpRes_le K₁
  rw [Subgroup.map_le_iff_le_comap]
  exact hle

private lemma nilpRes_map {H₁ H₂ : Type u} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (nilpRes H₁).map e.toMonoidHom = nilpRes H₂ := by
  apply le_antisymm (nilpRes_map_le e)
  have h := nilpRes_map_le e.symm
  rw [Subgroup.map_le_iff_le_comap] at h
  intro y hy
  refine ⟨e.symm y, h hy, e.apply_symm_apply y⟩

private def lowerNilpSeries (Q : Type u) [Group Q] : ℕ → Subgroup Q
  | 0 => ⊤
  | n + 1 => (nilpRes (lowerNilpSeries Q n)).map (lowerNilpSeries Q n).subtype

private lemma lowerNilpSeries_succ_le (Q : Type u) [Group Q] (n : ℕ) :
    lowerNilpSeries Q (n + 1) ≤ lowerNilpSeries Q n := by
  intro x hx
  rcases hx with ⟨y, _, rfl⟩
  exact y.2

private lemma lowerNilpSeries_map {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂]
    (e : Q₁ ≃* Q₂) (n : ℕ) :
    (lowerNilpSeries Q₁ n).map e.toMonoidHom = lowerNilpSeries Q₂ n := by
  induction n with
  | zero =>
    ext y
    simp only [lowerNilpSeries, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  | succ n ih =>
    let e_n : lowerNilpSeries Q₁ n ≃* lowerNilpSeries Q₂ n :=
      MulEquiv.subgroupMap e (lowerNilpSeries Q₁ n) |>.trans (MulEquiv.subgroupCongr ih)
    have h1 : (nilpRes (lowerNilpSeries Q₁ n)).map e_n.toMonoidHom =
        nilpRes (lowerNilpSeries Q₂ n) := nilpRes_map e_n
    ext y
    simp only [lowerNilpSeries, Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨e_n a, ?_, rfl⟩
      rw [← h1]
      exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [← h1] at hb
      rcases hb with ⟨a, ha, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩

private lemma lowerNilpSeries_le_of_fitting {Q : Type u} [Group Q] {h : ℕ}
    {D : ℕ → Subgroup Q} (h0 : D 0 = ⊤)
    (hfac : ∀ i < h, FiniteNilpotentFactor (D i) (D (i + 1))) :
    ∀ i ≤ h, lowerNilpSeries Q i ≤ D i := by
  intro i hi
  induction i with
  | zero =>
    rw [lowerNilpSeries, h0]
  | succ i ih =>
    have hi' : i < h := Nat.lt_of_succ_le hi
    have hle : lowerNilpSeries Q i ≤ D i := ih (Nat.le_of_lt hi')
    rcases hfac i hi' with ⟨_, hnorm, _, hnilp⟩
    have : ((D (i + 1)).subgroupOf (D i)).Normal := hnorm
    have : Group.IsNilpotent (D i ⧸ (D (i + 1)).subgroupOf (D i)) := hnilp
    let ψ : lowerNilpSeries Q i →* (D i ⧸ (D (i + 1)).subgroupOf (D i)) :=
      (QuotientGroup.mk' ((D (i + 1)).subgroupOf (D i))).comp (Subgroup.inclusion hle)
    have hinj : Function.Injective (QuotientGroup.kerLift ψ) :=
      QuotientGroup.kerLift_injective ψ
    have : Group.IsNilpotent (lowerNilpSeries Q i ⧸ ψ.ker) :=
      (Group.isNilpotent_congr
        (MulEquiv.ofBijective (QuotientGroup.kerLift ψ).rangeRestrict
          ⟨fun a b hab => hinj (congrArg Subtype.val hab),
            (QuotientGroup.kerLift ψ).rangeRestrict_surjective⟩)).mpr inferInstance
    have hres : nilpRes (lowerNilpSeries Q i) ≤ ψ.ker := nilpRes_le ψ.ker
    intro x hx
    rcases hx with ⟨a, ha, rfl⟩
    have haker : a ∈ ψ.ker := hres ha
    rw [MonoidHom.mem_ker] at haker
    have haker' : ((Subgroup.inclusion hle a : D i) :
        D i ⧸ (D (i + 1)).subgroupOf (D i)) = 1 := haker
    rw [QuotientGroup.eq_one_iff] at haker'
    exact haker'

private lemma lowerNilpSeries_eq_bot_of_hasFittingSeries {Q : Type u} [Group Q] {h : ℕ}
    (hF : HasFittingSeries Q h) : lowerNilpSeries Q h = ⊥ := by
  rcases hF with ⟨D, h0, hh, _, hfac⟩
  rw [eq_bot_iff, ← hh]
  exact lowerNilpSeries_le_of_fitting h0 hfac h (le_refl h)

private def charSeries (G : Type u) [Group G] (i : ℕ) : Subgroup G :=
  ⨅ (N : Subgroup G) (hN : N.Normal)
    (_ : @Finite (G ⧸ N)),
    (@lowerNilpSeries (G ⧸ N) (@QuotientGroup.Quotient.group G _ N hN) i).comap
      (@QuotientGroup.mk' G _ N hN)

private lemma mem_charSeries {G : Type u} [Group G] {i : ℕ} {x : G} :
    x ∈ charSeries G i ↔
      ∀ (N : Subgroup G) (hN : N.Normal),
        letI := hN
        Finite (G ⧸ N) → QuotientGroup.mk' N x ∈ lowerNilpSeries (G ⧸ N) i := by
  simp only [charSeries, Subgroup.mem_iInf, Subgroup.mem_comap]

private lemma charSeries_zero (G : Type u) [Group G] : charSeries G 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_charSeries]
  intro N hN _
  have := hN
  trivial

private lemma charSeries_succ_le (G : Type u) [Group G] (i : ℕ) :
    charSeries G (i + 1) ≤ charSeries G i := by
  intro x hx
  rw [mem_charSeries] at hx ⊢
  intro N hN hfin
  have := hN
  exact lowerNilpSeries_succ_le (G ⧸ N) i (hx N hN hfin)

private lemma charSeries_characteristic (G : Type u) [Group G] (i : ℕ) :
    (charSeries G i).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_eq]
  intro e
  ext x
  rw [Subgroup.mem_comap, mem_charSeries, mem_charSeries]
  constructor
  · intro hx N hN hfin
    have := hN
    let N' : Subgroup G := N.comap e.symm.toMonoidHom
    have hN' : N'.Normal := inferInstance
    have hker : N' = ((QuotientGroup.mk' N).comp e.symm.toMonoidHom).ker := by
      ext y
      change e.symm y ∈ N ↔ (QuotientGroup.mk' N) (e.symm y) = 1
      exact (QuotientGroup.eq_one_iff (e.symm y)).symm
    let e_bar : G ⧸ N' ≃* G ⧸ N :=
      QuotientGroup.quotientMulEquivOfEq hker |>.trans
        (QuotientGroup.quotientKerEquivOfSurjective
          ((QuotientGroup.mk' N).comp e.symm.toMonoidHom)
          (fun y => by
            obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N y
            exact ⟨e z, by simp⟩))
    have hfin' : Finite (G ⧸ N') := Finite.of_equiv (G ⧸ N) e_bar.symm.toEquiv
    have hmem' : QuotientGroup.mk' N' (e x) ∈ lowerNilpSeries (G ⧸ N') i := hx N' hN' hfin'
    have heq : e_bar (QuotientGroup.mk' N' (e x)) = QuotientGroup.mk' N x := by
      change QuotientGroup.mk' N (e.symm (e x)) = QuotientGroup.mk' N x
      simp
    rw [← heq, ← lowerNilpSeries_map e_bar i]
    exact ⟨QuotientGroup.mk' N' (e x), hmem', rfl⟩
  · intro hx N hN hfin
    have := hN
    let N' : Subgroup G := N.comap e.toMonoidHom
    have hN' : N'.Normal := inferInstance
    have hker : N' = ((QuotientGroup.mk' N).comp e.toMonoidHom).ker := by
      ext y
      change e y ∈ N ↔ (QuotientGroup.mk' N) (e y) = 1
      exact (QuotientGroup.eq_one_iff (e y)).symm
    let e_bar : G ⧸ N' ≃* G ⧸ N :=
      QuotientGroup.quotientMulEquivOfEq hker |>.trans
        (QuotientGroup.quotientKerEquivOfSurjective
          ((QuotientGroup.mk' N).comp e.toMonoidHom)
          (fun y => by
            obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N y
            exact ⟨e.symm z, by simp⟩))
    have hfin' : Finite (G ⧸ N') := Finite.of_equiv (G ⧸ N) e_bar.symm.toEquiv
    have hmem' : QuotientGroup.mk' N' x ∈ lowerNilpSeries (G ⧸ N') i := hx N' hN' hfin'
    have heq : e_bar (QuotientGroup.mk' N' x) = QuotientGroup.mk' N (e.toMonoidHom x) := rfl
    rw [← heq, ← lowerNilpSeries_map e_bar i]
    exact ⟨QuotientGroup.mk' N' x, hmem', rfl⟩

private lemma charSeries_eq_bot (G : Type u) [Group G] (h : ℕ)
    (hRFS : ResiduallyFiniteSolvable G)
    (hFit : ∀ (N : Subgroup G) (normal : N.Normal),
      letI := normal
      Finite (G ⧸ N) → Group.IsSolvable (G ⧸ N) ∧ HasFittingSeries (G ⧸ N) h) :
    charSeries G h = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  by_contra hx1
  obtain ⟨N, hN, hfin, _, hxN⟩ := hRFS x hx1
  have := hN
  have hmem : QuotientGroup.mk' N x ∈ lowerNilpSeries (G ⧸ N) h :=
    (mem_charSeries.mp hx) N hN hfin
  rw [lowerNilpSeries_eq_bot_of_hasFittingSeries (hFit N hN hfin).2, Subgroup.mem_bot] at hmem
  have hmem' : (x : G ⧸ N) = 1 := hmem
  rw [QuotientGroup.eq_one_iff] at hmem'
  exact hxN hmem'

private lemma charSeries_factor (G : Type u) [Group G] (i : ℕ) :
    ResiduallyFiniteNilpotentFactor (charSeries G i) (charSeries G (i + 1)) := by
  refine ⟨charSeries_succ_le G i, ?_, ?_⟩
  · have : (charSeries G (i + 1)).Characteristic := charSeries_characteristic G (i + 1)
    exact Subgroup.normal_subgroupOf
  · intro a ha
    rw [mem_charSeries] at ha
    push Not at ha
    obtain ⟨N, hN, hfin, hnotmem⟩ := ha
    have := hN
    have := hfin
    have ha_i : QuotientGroup.mk' N (a : G) ∈ lowerNilpSeries (G ⧸ N) i :=
      (mem_charSeries.mp a.2) N hN hfin
    let a_q : lowerNilpSeries (G ⧸ N) i := ⟨QuotientGroup.mk' N (a : G), ha_i⟩
    have ha_not_res : a_q ∉ nilpRes (lowerNilpSeries (G ⧸ N) i) := by
      intro hmem
      exact hnotmem ⟨a_q, hmem, rfl⟩
    simp only [nilpRes, Subgroup.mem_iInf] at ha_not_res
    push Not at ha_not_res
    obtain ⟨K, hK, hnilp, ha_not_K⟩ := ha_not_res
    have : K.Normal := hK
    have : Group.IsNilpotent (lowerNilpSeries (G ⧸ N) i ⧸ K) := hnilp
    have hfin_q : Finite (lowerNilpSeries (G ⧸ N) i ⧸ K) := inferInstance
    let q_i : charSeries G i →* lowerNilpSeries (G ⧸ N) i :=
      MonoidHom.codRestrict ((QuotientGroup.mk' N).comp (charSeries G i).subtype)
        (lowerNilpSeries (G ⧸ N) i)
        (fun x => (mem_charSeries.mp x.2) N hN hfin)
    let f : charSeries G i →* (lowerNilpSeries (G ⧸ N) i ⧸ K) :=
      (QuotientGroup.mk' K).comp q_i
    refine ⟨lowerNilpSeries (G ⧸ N) i ⧸ K, inferInstance, hfin_q, hnilp, f, ?_, ?_⟩
    · intro x hx
      rw [MonoidHom.mem_ker]
      change ((q_i x : lowerNilpSeries (G ⧸ N) i) :
        lowerNilpSeries (G ⧸ N) i ⧸ K) = 1
      rw [QuotientGroup.eq_one_iff]
      have hx' : QuotientGroup.mk' N (x : G) ∈ lowerNilpSeries (G ⧸ N) (i + 1) :=
        (mem_charSeries.mp hx) N hN hfin
      rcases hx' with ⟨y, hy, hy_eq⟩
      have hyeq : y = q_i x := Subtype.ext hy_eq
      rw [← hyeq]
      exact nilpRes_le K hy
    · intro hfa
      have hfa' : (a_q : lowerNilpSeries (G ⧸ N) i ⧸ K) = 1 := hfa
      rw [QuotientGroup.eq_one_iff] at hfa'
      exact ha_not_K hfa'

end OMA.S_mo_349714.Proof

theorem OMA.solution : type_of% @OMA.S_mo_349714.main := by
  intro G _ h _ hRFS hFit
  exact ⟨OMA.S_mo_349714.Proof.charSeries G,
    OMA.S_mo_349714.Proof.charSeries_zero G,
    OMA.S_mo_349714.Proof.charSeries_eq_bot G h hRFS hFit,
    fun i _ => OMA.S_mo_349714.Proof.charSeries_characteristic G i,
    fun i _ => OMA.S_mo_349714.Proof.charSeries_factor G i⟩
