import OMAStatements.S_arxiv_2201_06132
import Mathlib

open OMA.S_arxiv_2201_06132

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06132.main := by
  intro V _ tord ordF γ hnn hself heq hsymm hultra hmono hivt hsplit hclL hclR
  have hgen_eq : ∀ {a b lam : V}, IsGenericIn tord a b lam →
      tord lam a = tord a b ∧ tord lam b = tord a b := by
    intro a b lam ⟨_, hal, hlb, hlam⟩
    have hm := hmono a lam b hal hlb
    rw [hsymm a lam, hlam, min_self] at hm
    exact ⟨hlam.trans hm.symm, hm.symm⟩
  have hleft_mono : ∀ {a b : V}, a ≤ b → b ≤ γ →
      tord a γ ≤ tord a b ∧ tord a γ ≤ tord b γ := by
    intro a b hab hb
    have hm := hmono a b γ hab hb
    exact ⟨hm ▸ min_le_left _ _, hm ▸ min_le_right _ _⟩
  have hright_mono : ∀ {a b : V}, γ ≤ a → a ≤ b →
      tord γ b ≤ tord γ a ∧ tord γ b ≤ tord a b := by
    intro a b ha hab
    have hm := hmono γ a b ha hab
    exact ⟨hm ▸ min_le_left _ _, hm ▸ min_le_right _ _⟩
  set WL : Set V := widthZone ordF {x | x ≤ γ} γ
  set WR : Set V := widthZone ordF {x | γ ≤ x} γ
  set WT : Set V := widthZone ordF Set.univ γ
  set DT : Set V := depthZone tord ordF γ
  set muL : EReal := zoneOrder tord WL
  set muR : EReal := zoneOrder tord WR
  set muT : EReal := zoneOrder tord WT
  set nuT : EReal := zoneOrder tord DT
  have hγ_WL : γ ∈ WL := ⟨le_rfl, fun x hx => by
    have hx' : x = γ := le_antisymm (by simpa using hx.2) (by simpa using hx.1)
    rw [hx']⟩
  have hγ_WR : γ ∈ WR := ⟨le_rfl, fun x hx => by
    have hx' : x = γ := le_antisymm (by simpa using hx.2) (by simpa using hx.1)
    rw [hx']⟩
  have hWL_sub : WL ⊆ WT := fun x ⟨_, hx⟩ => ⟨trivial, hx⟩
  have hWR_sub : WR ⊆ WT := fun x ⟨_, hx⟩ => ⟨trivial, hx⟩
  have hmuT_le_L : muT ≤ muL := le_sInf <| by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sInf_le ⟨a, hWL_sub ha, b, hWL_sub hb, rfl⟩
  have hmuT_le_R : muT ≤ muR := le_sInf <| by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sInf_le ⟨a, hWR_sub ha, b, hWR_sub hb, rfl⟩
  have hmuL_le_pair : ∀ a ∈ WL, ∀ b ∈ WL, muL ≤ tord a b :=
    fun a ha b hb => sInf_le ⟨a, ha, b, hb, rfl⟩
  have hmuR_le_pair : ∀ a ∈ WR, ∀ b ∈ WR, muR ≤ tord a b :=
    fun a ha b hb => sInf_le ⟨a, ha, b, hb, rfl⟩
  have hmuT_eq : muT = min muL muR := by
    apply le_antisymm (le_min hmuT_le_L hmuT_le_R)
    refine le_sInf ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases le_or_gt a γ with hag | hga <;> rcases le_or_gt b γ with hbg | hgb
    · exact (min_le_left _ _).trans (hmuL_le_pair a ⟨hag, ha.2⟩ b ⟨hbg, hb.2⟩)
    · rw [hmono a γ b hag hgb.le]
      exact min_le_min
        (hmuL_le_pair a ⟨hag, ha.2⟩ γ hγ_WL)
        (hmuR_le_pair γ hγ_WR b ⟨hgb.le, hb.2⟩)
    · rw [hsymm a b, hmono b γ a hbg hga.le]
      exact min_le_min
        (hmuL_le_pair b ⟨hbg, hb.2⟩ γ hγ_WL)
        (hmuR_le_pair γ hγ_WR a ⟨hga.le, ha.2⟩)
    · exact (min_le_right _ _).trans (hmuR_le_pair a ⟨hga.le, ha.2⟩ b ⟨hgb.le, hb.2⟩)
  have hgen_ge_max : ∀ {a b lam : V},
      (∀ x ∈ Set.Icc a b, ordF x = ordF γ) →
      IsGenericIn tord a b γ → IsGenericIn tord a b lam →
      max muL muR ≤ tord lam γ := by
    intro a b lam hconst hγg hlamg
    obtain ⟨hγa, hγb⟩ := hgen_eq hγg
    have ha_WL : a ∈ WL := ⟨hγg.2.1, fun x hx =>
      hconst x ⟨by simpa [min_eq_right hγg.2.1] using hx.1,
        le_trans (by simpa [max_eq_left hγg.2.1] using hx.2) hγg.2.2.1⟩⟩
    have hb_WR : b ∈ WR := ⟨hγg.2.2.1, fun x hx =>
      hconst x ⟨hγg.2.1.trans (by simpa [min_eq_left hγg.2.2.1] using hx.1),
        by simpa [max_eq_right hγg.2.2.1] using hx.2⟩⟩
    have hL : muL ≤ tord a b := by
      have := hmuL_le_pair a ha_WL γ hγ_WL
      rwa [hsymm a γ, hγa] at this
    have hR : muR ≤ tord a b := by
      have := hmuR_le_pair γ hγ_WR b hb_WR
      rwa [hγb] at this
    have h1 : tord a b ≤ tord lam a := (hgen_eq hlamg).1.ge
    have h2 : tord a b ≤ tord a γ := by rw [hsymm a γ, hγa]
    exact (max_le hL hR).trans ((le_min h1 h2).trans (hultra lam a γ))
  have hmax_le_nuT : max muL muR ≤ nuT := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx_ge : max muL muR ≤ tord x γ := by
      rcases hx with hxγ | ⟨a, b, hc, hγg, hxg⟩
      · rw [hxγ, hself]; exact le_top
      · exact hgen_ge_max hc hγg hxg
    have hy_ge : max muL muR ≤ tord γ y := by
      rcases hy with hyγ | ⟨a, b, hc, hγg, hyg⟩
      · rw [hyγ, hself]; exact le_top
      · rw [hsymm γ y]; exact hgen_ge_max hc hγg hyg
    exact (le_min hx_ge hy_ge).trans (hultra x γ y)
  have hhull : ∀ {a₁ b₁ lam₁ a₂ b₂ lam₂ : V},
      (∀ x ∈ Set.Icc a₁ b₁, ordF x = ordF γ) →
      IsGenericIn tord a₁ b₁ γ → IsGenericIn tord a₁ b₁ lam₁ →
      (∀ x ∈ Set.Icc a₂ b₂, ordF x = ordF γ) →
      IsGenericIn tord a₂ b₂ γ → IsGenericIn tord a₂ b₂ lam₂ →
      let A := min a₁ a₂
      let B := max b₁ b₂
      (∀ x ∈ Set.Icc A B, ordF x = ordF γ) ∧
      IsGenericIn tord A B γ ∧
      IsGenericIn tord A B lam₁ ∧
      IsGenericIn tord A B lam₂ := by
    intro a₁ b₁ lam₁ a₂ b₂ lam₂ hc₁ hγ₁ hl₁ hc₂ hγ₂ hl₂
    set A := min a₁ a₂
    set B := max b₁ b₂
    have hconst : ∀ x ∈ Set.Icc A B, ordF x = ordF γ := by
      intro x hx
      rcases le_or_gt x γ with hxg | hgx
      · rcases le_total a₁ a₂ with h12 | h21
        · exact hc₁ x ⟨(min_eq_left h12) ▸ hx.1, hxg.trans hγ₁.2.2.1⟩
        · exact hc₂ x ⟨(min_eq_right h21) ▸ hx.1, hxg.trans hγ₂.2.2.1⟩
      · rcases le_total b₁ b₂ with h12 | h21
        · exact hc₂ x ⟨hγ₂.2.1.trans hgx.le, (max_eq_right h12) ▸ hx.2⟩
        · exact hc₁ x ⟨hγ₁.2.1.trans hgx.le, (max_eq_left h21) ▸ hx.2⟩
    obtain ⟨hγ₁a, hγ₁b⟩ := hgen_eq hγ₁
    obtain ⟨hγ₂a, hγ₂b⟩ := hgen_eq hγ₂
    set q₁ := tord a₁ b₁
    set q₂ := tord a₂ b₂
    set q := min q₁ q₂
    have hγA : tord γ A = q := by
      rcases le_total a₁ a₂ with h12 | h21
      · have hle : q₁ ≤ q₂ := by
          have := (hleft_mono h12 hγ₂.2.1).2
          rwa [hsymm a₁ γ, hγ₁a, hsymm a₂ γ, hγ₂a] at this
        have hAeq : A = a₁ := min_eq_left h12
        rw [hAeq, hγ₁a]; exact (min_eq_left hle).symm
      · have hle : q₂ ≤ q₁ := by
          have := (hleft_mono h21 hγ₁.2.1).2
          rwa [hsymm a₂ γ, hγ₂a, hsymm a₁ γ, hγ₁a] at this
        have hAeq : A = a₂ := min_eq_right h21
        rw [hAeq, hγ₂a]; exact (min_eq_right hle).symm
    have hγB : tord γ B = q := by
      rcases le_total b₁ b₂ with h12 | h21
      · have hle : q₂ ≤ q₁ := by
          have := (hright_mono hγ₁.2.2.1 h12).1
          rwa [hγ₁b, hγ₂b] at this
        have hBeq : B = b₂ := max_eq_right h12
        rw [hBeq, hγ₂b]; exact (min_eq_right hle).symm
      · have hle : q₁ ≤ q₂ := by
          have := (hright_mono hγ₂.2.2.1 h21).1
          rwa [hγ₁b, hγ₂b] at this
        have hBeq : B = b₁ := max_eq_left h21
        rw [hBeq, hγ₁b]; exact (min_eq_left hle).symm
    have hAB_lt : A < B :=
      lt_of_le_of_lt (min_le_left a₁ a₂) (lt_of_lt_of_le hγ₁.1 (le_max_left b₁ b₂))
    have hγAB : IsGenericIn tord A B γ :=
      ⟨hAB_lt, (min_le_left _ _).trans hγ₁.2.1, hγ₁.2.2.1.trans (le_max_left _ _),
        by rw [hγA, hγB]⟩
    have hl_in : ∀ {a b lam : V}, A ≤ a → b ≤ B →
        IsGenericIn tord a b γ → IsGenericIn tord a b lam →
        (tord a b = q₁ ∨ tord a b = q₂) →
        IsGenericIn tord A B lam := by
      intro a b lam hAa hbB hγg hlg hqeq
      obtain ⟨hla, hlb⟩ := hgen_eq hlg
      obtain ⟨hga, hgb⟩ := hgen_eq hγg
      have hq_le : q ≤ tord a b := by
        rcases hqeq with h1 | h2
        · rw [h1]; exact min_le_left _ _
        · rw [h2]; exact min_le_right _ _
      have hA_le_q : tord A a = q ∨ tord a b = q := by
        by_cases heq_q : tord a b = q
        · exact Or.inr heq_q
        · left
          have hlt_q : q < tord a b := lt_of_le_of_ne hq_le (Ne.symm heq_q)
          have hm := hmono A a γ hAa hγg.2.1
          rw [hsymm A γ, hγA, hsymm a γ, hga] at hm
          rcases le_total (tord A a) (tord a b) with h | h
          · rw [min_eq_left h] at hm; exact hm.symm
          · rw [min_eq_right h] at hm; exact absurd hm.symm hlt_q.ne'
      have hB_le_q : tord b B = q ∨ tord a b = q := by
        by_cases heq_q : tord a b = q
        · exact Or.inr heq_q
        · left
          have hlt_q : q < tord a b := lt_of_le_of_ne hq_le (Ne.symm heq_q)
          have hm := hmono γ b B hγg.2.2.1 hbB
          rw [hγB, hgb] at hm
          rcases le_total (tord a b) (tord b B) with h | h
          · rw [min_eq_left h] at hm; exact absurd hm.symm hlt_q.ne'
          · rw [min_eq_right h] at hm; exact hm.symm
      have hAl : tord lam A = q := by
        have hle1 : tord lam A ≤ q := by
          rw [hsymm lam A, hmono A a lam hAa hlg.2.1, hsymm a lam, hla]
          rcases hA_le_q with hAa_eq | hq_eq
          · rw [hAa_eq]; exact min_le_left _ _
          · rw [hq_eq]; exact min_le_right _ _
        have hge1 : q ≤ tord lam A := by
          have hlg_ge : q ≤ tord lam γ :=
            hq_le.trans ((le_min hla.ge (hsymm γ a ▸ hga.ge)).trans (hultra lam a γ))
          exact (le_min hlg_ge hγA.ge).trans (hultra lam γ A)
        exact le_antisymm hle1 hge1
      have hlB : tord lam B = q := by
        have hle1 : tord lam B ≤ q := by
          rw [hmono lam b B hlg.2.2.1 hbB, hlb]
          rcases hB_le_q with hbB_eq | hq_eq
          · rw [hbB_eq]; exact min_le_right _ _
          · rw [hq_eq]; exact min_le_left _ _
        have hge1 : q ≤ tord lam B := by
          have hlg_ge : q ≤ tord lam γ :=
            hq_le.trans ((le_min hla.ge (hsymm γ a ▸ hga.ge)).trans (hultra lam a γ))
          exact (le_min hlg_ge hγB.ge).trans (hultra lam γ B)
        exact le_antisymm hle1 hge1
      exact ⟨hAB_lt, hAa.trans hlg.2.1, hlg.2.2.1.trans hbB, by rw [hAl, hlB]⟩
    exact ⟨hconst, hγAB,
      hl_in (min_le_left _ _) (le_max_left _ _) hγ₁ hl₁ (Or.inl rfl),
      hl_in (min_le_right _ _) (le_max_right _ _) hγ₂ hl₂ (Or.inr rfl)⟩
  have hG_sub_DT : ∀ {A B : V},
      (∀ x ∈ Set.Icc A B, ordF x = ordF γ) →
      IsGenericIn tord A B γ →
      ∀ lam : V, IsGenericIn tord A B lam → lam ∈ DT :=
    fun hc hγg _ hlg => Or.inr ⟨_, _, hc, hγg, hlg⟩
  -- Helper: any point z between two generic arcs u ≤ z ≤ v of T(A, B) is generic in T(A, B).
  have hgen_between : ∀ {A B u v z : V},
      IsGenericIn tord A B u → IsGenericIn tord A B v → u ≤ z → z ≤ v →
      IsGenericIn tord A B z := by
    intro A B u v z hu hv huz hzv
    obtain ⟨hua, hub⟩ := hgen_eq hu
    obtain ⟨hva, hvb⟩ := hgen_eq hv
    have hza : tord z A = tord A B := by
      have h1 : tord A z ≤ tord A u := (hmono A u z hu.2.1 huz) ▸ min_le_left _ _
      have h2 : tord A v ≤ tord A z := (hmono A z v (hu.2.1.trans huz) hzv) ▸ min_le_left _ _
      rw [hsymm A u, hua] at h1
      rw [hsymm A v, hva] at h2
      rw [hsymm z A]
      exact le_antisymm h1 h2
    have hzb : tord z B = tord A B := by
      have h1 : tord z B ≤ tord v B := (hmono z v B hzv hv.2.2.1) ▸ min_le_right _ _
      have h2 : tord u B ≤ tord z B := (hmono u z B huz (hzv.trans hv.2.2.1)) ▸ min_le_right _ _
      rw [hvb] at h1
      rw [hub] at h2
      exact le_antisymm h1 h2
    exact ⟨hu.1, hu.2.1.trans huz, hzv.trans hv.2.2.1, by rw [hza, hzb]⟩
  have hDT_zone : IsZone DT := by
    refine ⟨⟨γ, Or.inl rfl⟩, ?_⟩
    intro x hx y hy z hxz hzy
    rcases hx with hxγ | ⟨a₁, b₁, hc₁, hγ₁, hx₁⟩
    · rcases hy with hyγ | ⟨a₂, b₂, hc₂, hγ₂, hy₂⟩
      · exact Or.inl (le_antisymm (hzy.trans hyγ.le) (hxγ.symm.le.trans hxz))
      · exact Or.inr ⟨a₂, b₂, hc₂, hγ₂, hgen_between hγ₂ hy₂ (hxγ ▸ hxz) hzy⟩
    · rcases hy with hyγ | ⟨a₂, b₂, hc₂, hγ₂, hy₂⟩
      · exact Or.inr ⟨a₁, b₁, hc₁, hγ₁, hgen_between hx₁ hγ₁ hxz (hyγ ▸ hzy)⟩
      · obtain ⟨hc, hγAB, hxAB, hyAB⟩ := hhull hc₁ hγ₁ hx₁ hc₂ hγ₂ hy₂
        exact Or.inr ⟨min a₁ a₂, max b₁ b₂, hc, hγAB, hgen_between hxAB hyAB hxz hzy⟩
  have hDT_perfect : IsPerfectZone tord DT := by
    by_cases hsing : ∃ a : V, DT = {a}
    · exact Or.inl hsing
    · right
      have hex_ne : ∃ u ∈ DT, u ≠ γ := by
        by_contra h
        push Not at h
        apply hsing
        refine ⟨γ, ?_⟩
        ext u
        exact ⟨fun hu => h u hu, fun hu => Or.inl hu⟩
      obtain ⟨u₀, hu₀, hu₀_ne⟩ := hex_ne
      rcases hu₀ with h0 | ⟨a₀, b₀, hc₀, hγ₀, _⟩
      · exact absurd h0 hu₀_ne
      have hcov : ∀ u ∈ DT, ∃ a b : V,
          (∀ t ∈ Set.Icc a b, ordF t = ordF γ) ∧ IsGenericIn tord a b γ ∧ IsGenericIn tord a b u := by
        intro u hu
        rcases hu with huγ | ⟨a, b, hc, hγg, hug⟩
        · exact ⟨a₀, b₀, hc₀, hγ₀, huγ ▸ hγ₀⟩
        · exact ⟨a, b, hc, hγg, hug⟩
      intro x hx y hy
      obtain ⟨a₁, b₁, hc₁, hγ₁, hx₁⟩ := hcov x hx
      obtain ⟨a₂, b₂, hc₂, hγ₂, hy₂⟩ := hcov y hy
      obtain ⟨hc, hγAB, hxAB, hyAB⟩ := hhull hc₁ hγ₁ hx₁ hc₂ hγ₂ hy₂
      set A := min a₁ a₂
      set B := max b₁ b₂
      set q := tord A B
      have hq_lt : q < ⊤ := lt_top_iff_ne_top.mpr fun h => (ne_of_lt hγAB.1) (heq A B h)
      set m1 := min x y
      set m2 := max x y
      obtain ⟨hxa, hxb⟩ := hgen_eq hxAB
      obtain ⟨hya, hyb⟩ := hgen_eq hyAB
      have hm1A : tord m1 A = q := by
        rcases le_total x y with hxy | hyx
        · simpa [m1, min_eq_left hxy] using hxa
        · simpa [m1, min_eq_right hyx] using hya
      have hm1B : tord m1 B = q := by
        rcases le_total x y with hxy | hyx
        · simpa [m1, min_eq_left hxy] using hxb
        · simpa [m1, min_eq_right hyx] using hyb
      have hm2A : tord m2 A = q := by
        rcases le_total x y with hxy | hyx
        · simpa [m2, max_eq_right hxy] using hya
        · simpa [m2, max_eq_left hyx] using hxa
      have hm2B : tord m2 B = q := by
        rcases le_total x y with hxy | hyx
        · simpa [m2, max_eq_right hxy] using hyb
        · simpa [m2, max_eq_left hyx] using hxb
      have hA_lt_m1 : A < m1 := lt_of_le_of_ne (le_min hxAB.2.1 hyAB.2.1) fun h => by
        rw [← h, hself] at hm1A; exact (ne_of_lt hq_lt) hm1A.symm
      have hm2_lt_B : m2 < B := lt_of_le_of_ne (max_le hxAB.2.2.1 hyAB.2.2.1) fun h => by
        rw [h, hself] at hm2B; exact (ne_of_lt hq_lt) hm2B.symm
      have hAm1_ord : tord A m1 = q := by rw [hsymm A m1, hm1A]
      obtain ⟨c, hAc, hcm1, hAc_ord, hcm1_ord⟩ := hsplit A m1 hA_lt_m1 (hAm1_ord ▸ hq_lt)
      obtain ⟨d, hm2d, hdB, hm2d_ord, hdB_ord⟩ := hsplit m2 B hm2_lt_B (hm2B ▸ hq_lt)
      have hc_in : c ∈ DT := by
        refine hG_sub_DT hc hγAB c ⟨hγAB.1, hAc.le,
          hcm1.le.trans ((min_le_left x y).trans hxAB.2.2.1), ?_⟩
        have hcB : tord c B = q := by
          rw [hmono c m1 B hcm1.le ((min_le_left x y).trans hxAB.2.2.1),
            hcm1_ord, hAm1_ord, hm1B, min_self]
        rw [hsymm c A, hAc_ord, hAm1_ord, hcB]
      have hd_in : d ∈ DT := by
        refine hG_sub_DT hc hγAB d ⟨hγAB.1,
          (hxAB.2.1.trans (le_max_left x y)).trans hm2d.le, hdB.le, ?_⟩
        have hdA : tord d A = q := by
          rw [hsymm d A, hmono A m2 d (hxAB.2.1.trans (le_max_left x y)) hm2d.le,
            hsymm A m2, hm2A, hm2d_ord, hm2B, min_self]
        rw [hdA, hdB_ord, hm2B]
      have hgen_cd : ∀ u : V, m1 ≤ u → u ≤ m2 → tord u A = q → tord u B = q →
          IsGenericIn tord c d u := by
        intro u hmu hum huA huB
        have hcd_lt : c < d := lt_of_lt_of_le hcm1 (hmu.trans (hum.trans hm2d.le))
        have huc : tord u c = q := by
          have hm1u_ge : q ≤ tord m1 u :=
            (le_min hm1A.ge (hsymm A u ▸ huA.ge)).trans (hultra m1 A u)
          rw [hsymm u c, hmono c m1 u hcm1.le hmu, hcm1_ord, hAm1_ord, min_eq_left hm1u_ge]
        have hud : tord u d = q := by
          have hum2_ge : q ≤ tord u m2 :=
            (le_min huB.ge (hsymm B m2 ▸ hm2B.ge)).trans (hultra u B m2)
          rw [hmono u m2 d hum hm2d.le, hm2d_ord, hm2B, min_eq_right hum2_ge]
        exact ⟨hcd_lt, hcm1.le.trans hmu, hum.trans hm2d.le, by rw [huc, hud]⟩
      exact ⟨c, d, fun t ht => hDT_zone.2 c hc_in d hd_in t ht.1 ht.2,
        hgen_cd x (min_le_left _ _) (le_max_left _ _) hxa hxb,
        hgen_cd y (min_le_right _ _) (le_max_right _ _) hya hyb⟩
  have hex_left : muL < ⊤ → ∃ gL ∈ WL, gL < γ ∧ tord gL γ = muL := by
    intro hlt
    rcases hclL with ⟨a, hWL_eq⟩ | ⟨a, ha, b, hb, hab⟩
    · exfalso
      have h2 : muL = ⊤ := by
        dsimp [muL, zoneOrder]
        rw [hWL_eq]
        have : {r : EReal | ∃ x ∈ ({a} : Set V), ∃ y ∈ ({a} : Set V), r = tord x y} = {⊤} := by
          ext r; simp [hself]
        rw [this, sInf_singleton]
      exact (ne_of_lt hlt) h2
    · rcases le_total a b with hle | hle
      · have h1 : tord a γ ≤ muL := (hleft_mono hle hb.1).1.trans_eq hab
        have h2 : muL ≤ tord a γ := hmuL_le_pair a ha γ hγ_WL
        have heq_m : tord a γ = muL := le_antisymm h1 h2
        have hlt_γ : a < γ := lt_of_le_of_ne ha.1 fun h => by
          rw [h, hself] at heq_m; exact (ne_of_lt hlt) heq_m.symm
        exact ⟨a, ha, hlt_γ, heq_m⟩
      · have h1 : tord b γ ≤ muL :=
          (hleft_mono hle ha.1).1.trans_eq (by rw [hsymm b a]; exact hab)
        have h2 : muL ≤ tord b γ := hmuL_le_pair b hb γ hγ_WL
        have heq_m : tord b γ = muL := le_antisymm h1 h2
        have hlt_γ : b < γ := lt_of_le_of_ne hb.1 fun h => by
          rw [h, hself] at heq_m; exact (ne_of_lt hlt) heq_m.symm
        exact ⟨b, hb, hlt_γ, heq_m⟩
  have hex_right : muR < ⊤ → ∃ gR ∈ WR, γ < gR ∧ tord γ gR = muR := by
    intro hlt
    rcases hclR with ⟨a, hWR_eq⟩ | ⟨a, ha, b, hb, hab⟩
    · exfalso
      have h2 : muR = ⊤ := by
        dsimp [muR, zoneOrder]
        rw [hWR_eq]
        have : {r : EReal | ∃ x ∈ ({a} : Set V), ∃ y ∈ ({a} : Set V), r = tord x y} = {⊤} := by
          ext r; simp [hself]
        rw [this, sInf_singleton]
      exact (ne_of_lt hlt) h2
    · rcases le_total a b with hle | hle
      · have h1 : tord γ b ≤ muR := (hright_mono ha.1 hle).2.trans_eq hab
        have h2 : muR ≤ tord γ b := hmuR_le_pair γ hγ_WR b hb
        have heq_m : tord γ b = muR := le_antisymm h1 h2
        have hlt_γ : γ < b := lt_of_le_of_ne hb.1 fun h => by
          rw [← h, hself] at heq_m; exact (ne_of_lt hlt) heq_m.symm
        exact ⟨b, hb, hlt_γ, heq_m⟩
      · have h1 : tord γ a ≤ muR :=
          (hright_mono hb.1 hle).2.trans_eq (by rw [hsymm b a]; exact hab)
        have h2 : muR ≤ tord γ a := hmuR_le_pair γ hγ_WR a ha
        have heq_m : tord γ a = muR := le_antisymm h1 h2
        have hlt_γ : γ < a := lt_of_le_of_ne ha.1 fun h => by
          rw [← h, hself] at heq_m; exact (ne_of_lt hlt) heq_m.symm
        exact ⟨a, ha, hlt_γ, heq_m⟩
  by_cases htop : max muL muR = ⊤
  · have hnu_top : nuT = ⊤ := le_antisymm le_top (htop ▸ hmax_le_nuT)
    have hDT_sing : DT = {γ} := by
      ext u
      constructor
      · intro hu
        rcases hu with huγ | ⟨a, b, hc, hγg, hug⟩
        · exact huγ
        · have hge : max muL muR ≤ tord u γ := hgen_ge_max hc hγg hug
          rw [htop] at hge
          exact heq u γ (top_le_iff.mp hge)
      · intro hu; exact Or.inl hu
    have hdich : (muL = muR ∧ nuT = muT) ∨ (nuT = max muL muR ∧ muT < nuT) := by
      by_cases heqLR : muL = muR
      · left
        have hmuT_top : muT = ⊤ := by
          rw [hmuT_eq, heqLR, min_self]
          rwa [heqLR, max_self] at htop
        exact ⟨heqLR, by rw [hnu_top, hmuT_top]⟩
      · right
        have hmin_lt : min muL muR < ⊤ := by
          rcases lt_or_gt_of_ne heqLR with hlt | hgt
          · have hRtop : muR = ⊤ := (max_eq_right hlt.le).symm.trans htop
            exact min_lt_of_left_lt (hRtop ▸ hlt)
          · have hLtop : muL = ⊤ := (max_eq_left hgt.le).symm.trans htop
            exact min_lt_of_right_lt (hLtop ▸ hgt)
        exact ⟨by rw [hnu_top, htop], by rw [hmuT_eq, hnu_top]; exact hmin_lt⟩
    exact ⟨hdich, hDT_zone, Or.inl ⟨γ, hDT_sing⟩, Or.inl ⟨γ, hDT_sing⟩⟩
  · have hmax_lt : max muL muR < ⊤ := lt_top_iff_ne_top.mpr htop
    have hmax_ne_bot : max muL muR ≠ ⊥ := by
      have h0L : (0 : EReal) ≤ muL := by
        refine le_sInf ?_
        rintro _ ⟨a, _, b, _, rfl⟩
        exact hnn a b
      have h0 : (0 : EReal) ≤ max muL muR := h0L.trans (le_max_left _ _)
      intro hbot
      rw [hbot] at h0
      exact not_le_of_gt (by simp : (⊥ : EReal) < 0) h0
    obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, max muL muR = (r : EReal) :=
      ⟨(max muL muR).toReal, (EReal.coe_toReal htop hmax_ne_bot).symm⟩
    have hL_lt : muL < ⊤ := (le_max_left _ _).trans_lt hmax_lt
    have hR_lt : muR < ⊤ := (le_max_right _ _).trans_lt hmax_lt
    obtain ⟨gL, hgL_WL, hgL_lt, hgL_ord⟩ := hex_left hL_lt
    obtain ⟨gR, hgR_WR, hgR_gt, hgR_ord⟩ := hex_right hR_lt
    have hex_a : ∃ a ∈ WL, a < γ ∧ tord a γ = (r : EReal) := by
      rcases eq_or_lt_of_le (hr_eq ▸ le_max_left muL muR) with hEq | hLt
      · exact ⟨gL, hgL_WL, hgL_lt, hgL_ord.trans hEq⟩
      · obtain ⟨_, d, had, hdγ, hdord⟩ := hivt gL γ r hgL_lt (hgL_ord.symm ▸ hLt)
        refine ⟨d, ⟨hdγ.le, ?_⟩, hdγ, hdord⟩
        intro x hx
        have h1 : gL ≤ x := had.le.trans (by simpa [min_eq_right hdγ.le] using hx.1)
        have h2 : x ≤ γ := by simpa [max_eq_left hdγ.le] using hx.2
        exact hgL_WL.2 x ⟨by simpa [min_eq_right hgL_lt.le] using h1,
          by simpa [max_eq_left hgL_lt.le] using h2⟩
    have hex_b : ∃ b ∈ WR, γ < b ∧ tord γ b = (r : EReal) := by
      rcases eq_or_lt_of_le (hr_eq ▸ le_max_right muL muR) with hEq | hLt
      · exact ⟨gR, hgR_WR, hgR_gt, hgR_ord.trans hEq⟩
      · obtain ⟨c, hγc, hcb, hcord⟩ := (hivt γ gR r hgR_gt (hgR_ord.symm ▸ hLt)).1
        refine ⟨c, ⟨hγc.le, ?_⟩, hγc, hcord⟩
        intro x hx
        have h1 : γ ≤ x := by simpa [min_eq_left hγc.le] using hx.1
        have h2 : x ≤ gR := le_trans (by simpa [max_eq_right hγc.le] using hx.2) hcb.le
        exact hgR_WR.2 x ⟨by simpa [min_eq_left hgR_gt.le] using h1,
          by simpa [max_eq_right hgR_gt.le] using h2⟩
    obtain ⟨a, ha_WL, ha_lt, ha_ord⟩ := hex_a
    obtain ⟨b, hb_WR, hb_gt, hb_ord⟩ := hex_b
    have hconst_ab : ∀ x ∈ Set.Icc a b, ordF x = ordF γ := by
      intro x hx
      rcases le_or_gt x γ with hxg | hgx
      · exact ha_WL.2 x ⟨by simpa [min_eq_right ha_lt.le] using hx.1,
          by simpa [max_eq_left ha_lt.le] using hxg⟩
      · exact hb_WR.2 x ⟨by simpa [min_eq_left hb_gt.le] using hgx.le,
          by simpa [max_eq_right hb_gt.le] using hx.2⟩
    have hγ_gen_ab : IsGenericIn tord a b γ :=
      ⟨lt_trans ha_lt hb_gt, ha_lt.le, hb_gt.le, by rw [hsymm γ a, ha_ord, hb_ord]⟩
    obtain ⟨lamL, halL, hlLγ, hlLa, hlLγ_ord⟩ := hsplit a γ ha_lt (ha_ord ▸ EReal.coe_lt_top r)
    obtain ⟨lamR, hγlR, hlRb, hγlR_ord, hlRb_ord⟩ := hsplit γ b hb_gt (hb_ord ▸ EReal.coe_lt_top r)
    have hlamL_in : lamL ∈ DT := by
      refine hG_sub_DT hconst_ab hγ_gen_ab lamL ⟨lt_trans ha_lt hb_gt, halL.le, hlLγ.le.trans hb_gt.le, ?_⟩
      have hlLb : tord lamL b = (r : EReal) := by
        rw [hmono lamL γ b hlLγ.le hb_gt.le, hlLγ_ord, ha_ord, hb_ord, min_self]
      rw [hsymm lamL a, hlLa, ha_ord, hlLb]
    have hlamR_in : lamR ∈ DT := by
      refine hG_sub_DT hconst_ab hγ_gen_ab lamR ⟨lt_trans ha_lt hb_gt, ha_lt.le.trans hγlR.le, hlRb.le, ?_⟩
      have hlRa : tord lamR a = (r : EReal) := by
        rw [hsymm lamR a, hmono a γ lamR ha_lt.le hγlR.le, hγlR_ord, ha_ord, hb_ord, min_self]
      rw [hlRa, hlRb_ord, hb_ord]
    have hlLR_ord : tord lamL lamR = max muL muR := by
      rw [hmono lamL γ lamR hlLγ.le hγlR.le, hlLγ_ord, hγlR_ord, ha_ord, hb_ord, min_self, ← hr_eq]
    have hnu_eq : nuT = max muL muR := by
      apply le_antisymm _ hmax_le_nuT
      exact (sInf_le (s := {r : EReal | ∃ x ∈ DT, ∃ y ∈ DT, r = tord x y})
        ⟨lamL, hlamL_in, lamR, hlamR_in, rfl⟩).trans_eq hlLR_ord
    have hcl_DT : IsClosedZone tord DT :=
      Or.inr ⟨lamL, hlamL_in, lamR, hlamR_in, hlLR_ord.trans hnu_eq.symm⟩
    have hdich : (muL = muR ∧ nuT = muT) ∨ (nuT = max muL muR ∧ muT < nuT) := by
      by_cases heqLR : muL = muR
      · left
        exact ⟨heqLR, by rw [hnu_eq, hmuT_eq, heqLR, max_self, min_self]⟩
      · right
        refine ⟨hnu_eq, ?_⟩
        rw [hmuT_eq, hnu_eq]
        rcases lt_or_gt_of_ne heqLR with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    exact ⟨hdich, hDT_zone, hcl_DT, hDT_perfect⟩
