import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2_H2_R3

-- Credit: @GusEllerm

open Subgroup
open scoped commutatorElement

namespace GrowthNilpotentBound

private def lcs (P : Type) [Group P] : ℕ → Subgroup P
  | 0 => ⊤
  | k + 1 => ⁅lcs P k, (⊤ : Subgroup P)⁆

private instance lcs_normal (P : Type) [Group P] : ∀ k : ℕ, (lcs P k).Normal
  | 0 => by
    change (⊤ : Subgroup P).Normal
    infer_instance
  | k + 1 => by
    have : (lcs P k).Normal := lcs_normal P k
    change ⁅lcs P k, (⊤ : Subgroup P)⁆.Normal
    infer_instance

private lemma lcs_succ_le (P : Type) [Group P] (k : ℕ) : lcs P (k + 1) ≤ lcs P k := by
  change ⁅lcs P k, (⊤ : Subgroup P)⁆ ≤ lcs P k
  rw [Subgroup.commutator_le]
  intro a ha b _
  have hba : b * a⁻¹ * b⁻¹ ∈ lcs P k := (lcs_normal P k).conj_mem _ (inv_mem ha) b
  have heq : ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹) := by group
  rw [heq]
  exact mul_mem ha hba

private lemma lcs_le_upperCentralSeries (P : Type) [Group P] {c : ℕ}
    (hc : Subgroup.upperCentralSeries P c = ⊤) :
    ∀ k ≤ c, lcs P k ≤ Subgroup.upperCentralSeries P (c - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [lcs, hc]
  | succ k ih =>
    intro hkc
    have hprev : lcs P k ≤ Subgroup.upperCentralSeries P ((c - (k + 1)) + 1) := by
      have heq : (c - (k + 1)) + 1 = c - k := by omega
      rw [heq]
      exact ih (by omega)
    change ⁅lcs P k, (⊤ : Subgroup P)⁆ ≤ Subgroup.upperCentralSeries P (c - (k + 1))
    rw [Subgroup.commutator_le]
    intro a ha b _
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp (hprev ha) b

private lemma lcs_eq_bot (P : Type) [Group P] {c : ℕ}
    (hc : Subgroup.upperCentralSeries P c = ⊤) : lcs P c = ⊥ := by
  have h := lcs_le_upperCentralSeries P hc c le_rfl
  simp only [Nat.sub_self, Subgroup.upperCentralSeries_zero] at h
  exact le_bot_iff.mp h

private abbrev Q (P : Type) [Group P] (k : ℕ) := P ⧸ lcs P (k + 1)

private abbrev Z (P : Type) [Group P] (k : ℕ) : Subgroup (Q P k) :=
  (lcs P k).map (QuotientGroup.mk' (lcs P (k + 1)))

private lemma mk_comm_of_mem_lcs {P : Type} [Group P] {k : ℕ} {a : P} (ha : a ∈ lcs P k) (b : P) :
    QuotientGroup.mk' (lcs P (k + 1)) a * QuotientGroup.mk' (lcs P (k + 1)) b =
      QuotientGroup.mk' (lcs P (k + 1)) b * QuotientGroup.mk' (lcs P (k + 1)) a := by
  have hcomm : ⁅a, b⁆ ∈ lcs P (k + 1) :=
    Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
  have h1 : QuotientGroup.mk' (lcs P (k + 1)) ⁅a, b⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm
  have h2 : QuotientGroup.mk' (lcs P (k + 1)) a * QuotientGroup.mk' (lcs P (k + 1)) b *
      (QuotientGroup.mk' (lcs P (k + 1)) a)⁻¹ * (QuotientGroup.mk' (lcs P (k + 1)) b)⁻¹ = 1 := by
    simpa [commutatorElement_def, map_mul, map_inv] using h1
  calc QuotientGroup.mk' (lcs P (k + 1)) a * QuotientGroup.mk' (lcs P (k + 1)) b
      = (QuotientGroup.mk' (lcs P (k + 1)) a * QuotientGroup.mk' (lcs P (k + 1)) b *
          (QuotientGroup.mk' (lcs P (k + 1)) a)⁻¹ * (QuotientGroup.mk' (lcs P (k + 1)) b)⁻¹) *
        (QuotientGroup.mk' (lcs P (k + 1)) b * QuotientGroup.mk' (lcs P (k + 1)) a) := by group
    _ = QuotientGroup.mk' (lcs P (k + 1)) b * QuotientGroup.mk' (lcs P (k + 1)) a := by
        rw [h2, one_mul]

private lemma mk_conj_of_mem_lcs {P : Type} [Group P] {k : ℕ} {a : P} (ha : a ∈ lcs P k) (b : P) :
    QuotientGroup.mk' (lcs P (k + 1)) (b * a * b⁻¹) = QuotientGroup.mk' (lcs P (k + 1)) a := by
  simp only [map_mul, map_inv]
  rw [← mk_comm_of_mem_lcs ha b]
  group

private def ZAb (P : Type) [Group P] (k : ℕ) : Type := Z P k

private instance zAbCommGroup (P : Type) [Group P] (k : ℕ) : CommGroup (ZAb P k) :=
  { (inferInstance : Group (Z P k)) with
    mul_comm := fun x y => by
      apply Subtype.ext
      rcases x.2 with ⟨a, ha, hax⟩
      rcases y.2 with ⟨b, hb, hby⟩
      change x.1 * y.1 = y.1 * x.1
      rw [← hax, ← hby]
      exact mk_comm_of_mem_lcs ha b }

private def toZAb {P : Type} [Group P] {k : ℕ} : Z P k ≃* ZAb P k where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def commRightHom {P : Type} [Group P] {k : ℕ} (g : P) (hg : g ∈ lcs P k) :
    P →* Z P (k + 1) where
  toFun x := ⟨QuotientGroup.mk' (lcs P (k + 2)) ⁅g, x⁆,
    ⟨⁅g, x⁆, Subgroup.commutator_mem_commutator hg (Subgroup.mem_top x), rfl⟩⟩
  map_one' := by
    ext
    change QuotientGroup.mk' (lcs P (k + 2)) ⁅g, (1 : P)⁆ = 1
    simp [commutatorElement_def]
  map_mul' x y := by
    ext
    change QuotientGroup.mk' (lcs P (k + 2)) ⁅g, x * y⁆ =
      QuotientGroup.mk' (lcs P (k + 2)) ⁅g, x⁆ * QuotientGroup.mk' (lcs P (k + 2)) ⁅g, y⁆
    have hid : ⁅g, x * y⁆ = ⁅g, x⁆ * (x * ⁅g, y⁆ * x⁻¹) := by
      simp only [commutatorElement_def]; group
    have hgy : ⁅g, y⁆ ∈ lcs P (k + 1) :=
      Subgroup.commutator_mem_commutator hg (Subgroup.mem_top y)
    rw [hid, map_mul, mk_conj_of_mem_lcs hgy x]

private def commLeftHom {P : Type} [Group P] {k : ℕ} (x : P) :
    lcs P k →* Z P (k + 1) where
  toFun g := ⟨QuotientGroup.mk' (lcs P (k + 2)) ⁅g.1, x⁆,
    ⟨⁅g.1, x⁆, Subgroup.commutator_mem_commutator g.2 (Subgroup.mem_top x), rfl⟩⟩
  map_one' := by
    ext
    change QuotientGroup.mk' (lcs P (k + 2)) ⁅(1 : P), x⁆ = 1
    simp [commutatorElement_def]
  map_mul' g₁ g₂ := by
    ext
    change QuotientGroup.mk' (lcs P (k + 2)) ⁅g₁.1 * g₂.1, x⁆ =
      QuotientGroup.mk' (lcs P (k + 2)) ⁅g₁.1, x⁆ * QuotientGroup.mk' (lcs P (k + 2)) ⁅g₂.1, x⁆
    have hid : ⁅g₁.1 * g₂.1, x⁆ = (g₁.1 * ⁅g₂.1, x⁆ * g₁.1⁻¹) * ⁅g₁.1, x⁆ := by
      simp only [commutatorElement_def]; group
    have hg1 : ⁅g₁.1, x⁆ ∈ lcs P (k + 1) :=
      Subgroup.commutator_mem_commutator g₁.2 (Subgroup.mem_top x)
    have hg2 : ⁅g₂.1, x⁆ ∈ lcs P (k + 1) :=
      Subgroup.commutator_mem_commutator g₂.2 (Subgroup.mem_top x)
    rw [hid, map_mul, mk_conj_of_mem_lcs hg2 g₁.1, mk_comm_of_mem_lcs hg2 ⁅g₁.1, x⁆]

private lemma card_lcs_step (P : Type) [Group P] [Finite P] (k : ℕ) :
    Nat.card (lcs P k) = Nat.card (lcs P (k + 1)) * Nat.card (Z P k) := by
  let f : lcs P k →* Q P k := (QuotientGroup.mk' (lcs P (k + 1))).comp (lcs P k).subtype
  have hrange : f.range = Z P k := by
    ext y
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_map, Subtype.exists, f, Z]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e⟩, fun ⟨a, h, e⟩ => ⟨a, h, e⟩⟩
  have hker_card : Nat.card f.ker = Nat.card (lcs P (k + 1)) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun x => ⟨x.1.1, by
          have hx := x.2
          simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, f] at hx
          exact hx⟩
        invFun := fun y => ⟨⟨y.1, lcs_succ_le P k y.2⟩, by
          simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, f]
          exact y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hquot : Nat.card (lcs P k ⧸ f.ker) = Nat.card (Z P k) := by
    rw [← hrange]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hlag := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_eq_card, hker_card, hquot] at hlag
  exact hlag.symm

private lemma card_Z_zero (P : Type) [Group P] [Finite P] :
    Nat.card (Z P 0) = Nat.card (Abelianization P) := by
  have h1 : lcs P 1 = commutator P := rfl
  have htop : Z P 0 = ⊤ := by
    ext y
    simp only [Subgroup.mem_top, iff_true, Z, lcs]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (lcs P 1) y
    exact ⟨x, trivial, rfl⟩
  have hZ : Nat.card (Z P 0) = Nat.card (Q P 0) := by
    rw [htop]
    exact Nat.card_congr (Equiv.Set.univ (Q P 0))
  rw [hZ]
  change Nat.card (P ⧸ lcs P 1) = Nat.card (P ⧸ commutator P)
  rw [h1]

private lemma exists_gen_and_card_bound {P : Type} [Group P] [Finite P] {d : ℕ}
    (S : Finset P) (hScard : S.card ≤ d) (hSgen : closure (S : Set P) = ⊤) :
    ∀ k : ℕ,
      (∃ T : Finset P, T.card ≤ d ^ (k + 1) ∧ (∀ t ∈ T, t ∈ lcs P k) ∧
        Z P k ≤ closure ((QuotientGroup.mk' (lcs P (k + 1))) '' (T : Set P))) ∧
      Nat.card (Z P k) ≤ Nat.card (Abelianization P) ^ (d ^ k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · refine ⟨S, by simpa using hScard, fun _ _ => trivial, ?_⟩
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (lcs P 1) y
      have hx : x ∈ closure (S : Set P) := by rw [hSgen]; trivial
      rw [← MonoidHom.map_closure]
      exact ⟨x, hx, rfl⟩
    · rw [pow_zero, pow_one, card_Z_zero]
  | succ k ih =>
    rcases ih with ⟨⟨T, hTcard, hTlcs, hTgen⟩, _⟩
    classical
    let T' : Finset P := (T ×ˢ S).image fun p => ⁅p.1, p.2⁆
    have hT'card : T'.card ≤ d ^ (k + 2) := by
      calc T'.card ≤ (T ×ˢ S).card := Finset.card_image_le
        _ = T.card * S.card := Finset.card_product T S
        _ ≤ d ^ (k + 1) * d := Nat.mul_le_mul hTcard hScard
        _ = d ^ (k + 2) := by ring
    have hT'lcs : ∀ t' ∈ T', t' ∈ lcs P (k + 1) := by
      intro t' ht'
      rcases Finset.mem_image.mp ht' with ⟨⟨t, s⟩, hts, rfl⟩
      rcases Finset.mem_product.mp hts with ⟨ht, _⟩
      exact Subgroup.commutator_mem_commutator (hTlcs t ht) (Subgroup.mem_top s)
    let H : Subgroup (Q P (k + 1)) :=
      closure ((QuotientGroup.mk' (lcs P (k + 2))) '' (T' : Set P))
    have hphi_mem : ∀ (t : P) (ht : t ∈ T) (x : P), (commRightHom t (hTlcs t ht) x).1 ∈ H := by
      intro t ht x
      let K : Subgroup P := H.comap ((Z P (k + 1)).subtype.comp (commRightHom t (hTlcs t ht)))
      have hSK : (S : Set P) ⊆ K := by
        intro s hs
        change QuotientGroup.mk' (lcs P (k + 2)) ⁅t, s⁆ ∈ H
        apply Subgroup.subset_closure
        refine ⟨⁅t, s⁆, ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs⟩, rfl⟩)
      have hKtop : K = ⊤ := top_unique (hSgen ▸ (Subgroup.closure_le K).mpr hSK)
      have hxK : x ∈ K := by rw [hKtop]; trivial
      exact hxK
    have hcomm_mem : ∀ g ∈ lcs P k, ∀ x : P,
        QuotientGroup.mk' (lcs P (k + 2)) ⁅g, x⁆ ∈ H := by
      intro g hg x
      have hmg : QuotientGroup.mk' (lcs P (k + 1)) g ∈
          closure ((QuotientGroup.mk' (lcs P (k + 1))) '' (T : Set P)) :=
        hTgen ⟨g, hg, rfl⟩
      rw [← MonoidHom.map_closure] at hmg
      rcases hmg with ⟨h, hh, hmh⟩
      have hhlcs : h ∈ lcs P k :=
        (Subgroup.closure_le (lcs P k)).mpr (fun t ht => hTlcs t ht) hh
      have hdiff : h⁻¹ * g ∈ lcs P (k + 1) := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hmh,
          inv_mul_cancel]
      have hvan : commLeftHom x ⟨h⁻¹ * g, lcs_succ_le P k hdiff⟩ = 1 := by
        ext
        change QuotientGroup.mk' (lcs P (k + 2)) ⁅h⁻¹ * g, x⁆ = 1
        exact (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.commutator_mem_commutator hdiff (Subgroup.mem_top x))
      have hsplit : (⟨g, hg⟩ : lcs P k) =
          ⟨h, hhlcs⟩ * ⟨h⁻¹ * g, lcs_succ_le P k hdiff⟩ := by
        ext
        change g = h * (h⁻¹ * g)
        group
      have hval : (commLeftHom x ⟨g, hg⟩).1 = (commLeftHom x ⟨h, hhlcs⟩).1 := by
        rw [hsplit, map_mul, hvan, mul_one]
      rw [show QuotientGroup.mk' (lcs P (k + 2)) ⁅g, x⁆ = (commLeftHom x ⟨g, hg⟩).1 from rfl, hval]
      refine Subgroup.closure_induction (k := (T : Set P))
        (p := fun u hu => (commLeftHom x ⟨u, (Subgroup.closure_le (lcs P k)).mpr
          (fun t ht => hTlcs t ht) hu⟩).1 ∈ H)
        (fun t ht => hphi_mem t ht x)
        (by
          change (commLeftHom x 1).1 ∈ H
          rw [map_one]
          exact H.one_mem)
        (fun u v hu hv ihu ihv => by
          have heq : (⟨u * v, (Subgroup.closure_le (lcs P k)).mpr
              (fun t ht => hTlcs t ht) (mul_mem hu hv)⟩ : lcs P k) =
            ⟨u, (Subgroup.closure_le (lcs P k)).mpr (fun t ht => hTlcs t ht) hu⟩ *
            ⟨v, (Subgroup.closure_le (lcs P k)).mpr (fun t ht => hTlcs t ht) hv⟩ := rfl
          rw [heq, map_mul]
          exact H.mul_mem ihu ihv)
        (fun u hu ihu => by
          have heq : (⟨u⁻¹, (Subgroup.closure_le (lcs P k)).mpr
              (fun t ht => hTlcs t ht) (inv_mem hu)⟩ : lcs P k) =
            (⟨u, (Subgroup.closure_le (lcs P k)).mpr (fun t ht => hTlcs t ht) hu⟩ : lcs P k)⁻¹ := rfl
          rw [heq, map_inv]
          exact H.inv_mem ihu)
        hh
    have hZgen : Z P (k + 1) ≤ H := by
      rintro y ⟨w, hw, rfl⟩
      have hle : lcs P (k + 1) ≤ H.comap (QuotientGroup.mk' (lcs P (k + 2))) := by
        change ⁅lcs P k, (⊤ : Subgroup P)⁆ ≤ _
        rw [Subgroup.commutator_le]
        intro g hg x _
        exact hcomm_mem g hg x
      exact hle hw
    refine ⟨⟨T', hT'card, hT'lcs, hZgen⟩, ?_⟩
    let f : ∀ t : T, Abelianization P →* ZAb P (k + 1) :=
      fun t => Abelianization.lift (toZAb.toMonoidHom.comp (commRightHom t.1 (hTlcs t.1 t.2)))
    let Φ : (T → Abelianization P) →* ZAb P (k + 1) :=
      { toFun := fun u => ∏ t : T, f t (u t)
        map_one' := by simp
        map_mul' := fun u v => by
          simp only [Pi.mul_apply, map_mul]
          exact Finset.prod_mul_distrib }
    have hΦ_surj : Function.Surjective Φ := by
      intro z
      let z0 : Z P (k + 1) := toZAb.symm z
      have hR : H ≤ (Φ.range.map toZAb.symm.toMonoidHom).map (Z P (k + 1)).subtype := by
        rw [Subgroup.closure_le]
        rintro _ ⟨t', ht', rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ht') with ⟨⟨t, s⟩, hts, rfl⟩
        rcases Finset.mem_product.mp hts with ⟨ht, _⟩
        refine ⟨commRightHom t (hTlcs t ht) s, ?_, rfl⟩
        refine ⟨toZAb (commRightHom t (hTlcs t ht) s), ?_, rfl⟩
        refine ⟨fun t₀ : T => if t₀ = ⟨t, ht⟩ then Abelianization.of s else 1, ?_⟩
        change ∏ t₀ : T, f t₀ (if t₀ = ⟨t, ht⟩ then Abelianization.of s else 1) = _
        rw [Finset.prod_eq_single ⟨t, ht⟩]
        · simp [f]
        · intro t₀ _ hne
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      have hzH : z0.1 ∈ (Φ.range.map toZAb.symm.toMonoidHom).map (Z P (k + 1)).subtype :=
        hR (hZgen z0.2)
      rcases hzH with ⟨w, ⟨z', hz', hwz'⟩, hweq⟩
      have hzw : w = z0 := Subtype.ext hweq
      have hz'eq : z' = z := by
        apply toZAb.symm.injective
        exact hwz'.trans hzw
      rwa [← hz'eq]
    have hcard_le : Nat.card (Z P (k + 1)) ≤ Nat.card (T → Abelianization P) := by
      have h1 : Nat.card (Z P (k + 1)) = Nat.card (ZAb P (k + 1)) :=
        Nat.card_congr toZAb.toEquiv
      rw [h1]
      exact Nat.card_le_card_of_surjective Φ hΦ_surj
    have hpi : Nat.card (T → Abelianization P) = Nat.card (Abelianization P) ^ T.card := by
      rw [Nat.card_fun]
      congr 1
      exact (Nat.card_eq_fintype_card (α := T)).trans (Fintype.card_coe T)
    have hab_pos : 1 ≤ Nat.card (Abelianization P) := Nat.card_pos
    calc Nat.card (Z P (k + 1))
        ≤ Nat.card (Abelianization P) ^ T.card := hpi ▸ hcard_le
      _ ≤ Nat.card (Abelianization P) ^ (d ^ (k + 1)) := Nat.pow_le_pow_right hab_pos hTcard

end GrowthNilpotentBound

theorem OMA.solution : OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R3.H2 := by
  intro d c
  refine ⟨∑ k ∈ Finset.range c, d ^ k, ?_⟩
  intro P _ _ hc ⟨S, hSfin, hScard, hSgen⟩
  let Sfin : Finset P := hSfin.toFinset
  have hSfin_coe : (Sfin : Set P) = S := Set.Finite.coe_toFinset hSfin
  have hSfin_card : Sfin.card ≤ d := by
    have : Sfin.card = S.ncard := by
      rw [← hSfin_coe, Set.ncard_coe_finset]
    omega
  have hSfin_gen : closure (Sfin : Set P) = ⊤ := by rwa [hSfin_coe]
  have hZbound : ∀ k : ℕ, Nat.card (GrowthNilpotentBound.Z P k) ≤
      Nat.card (Abelianization P) ^ (d ^ k) :=
    fun k => (GrowthNilpotentBound.exists_gen_and_card_bound Sfin hSfin_card hSfin_gen k).2
  have htele : ∀ n : ℕ, Nat.card (GrowthNilpotentBound.lcs P 0) ≤
      Nat.card (GrowthNilpotentBound.lcs P n) *
        Nat.card (Abelianization P) ^ (∑ k ∈ Finset.range n, d ^ k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_add, ← mul_assoc]
      calc Nat.card (GrowthNilpotentBound.lcs P 0)
          ≤ Nat.card (GrowthNilpotentBound.lcs P n) *
              Nat.card (Abelianization P) ^ (∑ k ∈ Finset.range n, d ^ k) := ih
        _ = (Nat.card (GrowthNilpotentBound.lcs P (n + 1)) *
              Nat.card (GrowthNilpotentBound.Z P n)) *
              Nat.card (Abelianization P) ^ (∑ k ∈ Finset.range n, d ^ k) := by
            rw [GrowthNilpotentBound.card_lcs_step]
        _ = Nat.card (GrowthNilpotentBound.lcs P (n + 1)) *
              Nat.card (Abelianization P) ^ (∑ k ∈ Finset.range n, d ^ k) *
              Nat.card (GrowthNilpotentBound.Z P n) := by ring
        _ ≤ Nat.card (GrowthNilpotentBound.lcs P (n + 1)) *
              Nat.card (Abelianization P) ^ (∑ k ∈ Finset.range n, d ^ k) *
              Nat.card (Abelianization P) ^ (d ^ n) :=
            Nat.mul_le_mul_left _ (hZbound n)
  have h0 : Nat.card (GrowthNilpotentBound.lcs P 0) = Nat.card P := by
    change Nat.card (⊤ : Subgroup P) = Nat.card P
    exact Nat.card_congr (Equiv.Set.univ P)
  have hcbot : Nat.card (GrowthNilpotentBound.lcs P c) = 1 := by
    rw [GrowthNilpotentBound.lcs_eq_bot P hc]
    exact Nat.card_unique
  have hfinal := htele c
  rw [h0, hcbot, one_mul] at hfinal
  exact hfinal
