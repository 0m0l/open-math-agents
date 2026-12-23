import OMAStatements.S_mo_436206

open OMA.S_mo_436206 Cardinal

namespace OMA.P_mo_436206

private lemma covering_set_nonempty (c μ : Cardinal.{0}) :
    {k : Cardinal.{0} | ∃ F : Set (Set c.out),
      #F = k ∧ (∀ s ∈ F, #s < μ) ∧ (∀ a : Set c.out, #a < μ → ∃ s ∈ F, a ⊆ s)}.Nonempty :=
  ⟨#{a : Set c.out | #a < μ}, {a : Set c.out | #a < μ}, rfl, fun _ hs => hs,
    fun a ha => ⟨a, ha, subset_rfl⟩⟩

private lemma coveringNumber_le {c μ : Cardinal.{0}} {F : Set (Set c.out)}
    (h1 : ∀ s ∈ F, #s < μ) (h2 : ∀ a : Set c.out, #a < μ → ∃ s ∈ F, a ⊆ s) :
    coveringNumber c μ ≤ #F :=
  csInf_le (OrderBot.bddBelow _) ⟨F, rfl, h1, h2⟩

private lemma exists_cofinal_family (c μ : Cardinal.{0}) :
    ∃ F : Set (Set c.out), #F = coveringNumber c μ ∧
      (∀ s ∈ F, #s < μ) ∧ (∀ a : Set c.out, #a < μ → ∃ s ∈ F, a ⊆ s) :=
  csInf_mem (covering_set_nonempty c μ)

private lemma two_le_aleph0 : (2 : Cardinal.{0}) ≤ ℵ₀ :=
  le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))

private lemma one_le_two : (1 : Cardinal.{0}) ≤ 2 := by
  exact_mod_cast (by decide : (1 : ℕ) ≤ 2)

private lemma aleph0_pow_aleph0_eq : (ℵ₀ : Cardinal.{0}) ^ ℵ₀ = 2 ^ ℵ₀ := by
  apply le_antisymm
  · calc (ℵ₀ : Cardinal.{0}) ^ ℵ₀
        ≤ ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ :=
          Cardinal.power_le_power_right (Cardinal.cantor ℵ₀).le
      _ = (2 : Cardinal.{0}) ^ (ℵ₀ * ℵ₀) := by rw [← Cardinal.power_mul]
      _ = (2 : Cardinal.{0}) ^ ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
  · exact Cardinal.power_le_power_right two_le_aleph0

private lemma coveringNumber_ge_self {c μ : Cardinal.{0}}
    (hμ : μ.IsRegular) (hμc : μ ≤ c) : c ≤ coveringNumber c μ := by
  obtain ⟨F, hFcard, h1, h2⟩ := exists_cofinal_family c μ
  rw [← hFcard]
  by_contra hlt
  push Not at hlt
  have hc_inf : ℵ₀ ≤ c := le_trans hμ.aleph0_le hμc
  have hunion_lt : #(⋃₀ F) < c := by
    have hle : #(⋃₀ F) ≤ Cardinal.sum (fun s : F => #(s.1 : Set c.out)) := by
      rw [Set.sUnion_eq_iUnion]
      exact Cardinal.mk_iUnion_le_sum_mk
    rcases lt_or_eq_of_le hμc with hμ_lt | hμ_eq
    · have hsum_le : Cardinal.sum (fun s : F => #(s.1 : Set c.out)) ≤ #F * μ := by
        calc Cardinal.sum (fun s : F => #(s.1 : Set c.out))
            ≤ Cardinal.sum (fun _ : F => μ) :=
              Cardinal.sum_le_sum _ _ (fun s => (h1 s.1 s.2).le)
          _ = #F * μ := by simp [Cardinal.sum_const]
      exact lt_of_le_of_lt (le_trans hle hsum_le) (Cardinal.mul_lt_of_lt hc_inf hlt hμ_lt)
    · subst hμ_eq
      have hsum_lt : Cardinal.sum (fun s : F => #(s.1 : Set μ.out)) < μ :=
        Cardinal.sum_lt_lift_of_isRegular.{0, 0} hμ (by simpa using hlt) (fun s => h1 s.1 s.2)
      exact lt_of_le_of_lt hle hsum_lt
  have hne : ⋃₀ F ≠ Set.univ := by
    intro heq
    rw [heq, Cardinal.mk_univ, Cardinal.mk_out] at hunion_lt
    exact lt_irrefl c hunion_lt
  obtain ⟨x, hx⟩ : ∃ x : c.out, x ∉ ⋃₀ F := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  have hsing : #({x} : Set c.out) < μ := by
    rw [Cardinal.mk_singleton]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hμ.aleph0_le
  obtain ⟨s, hsF, hxs⟩ := h2 {x} hsing
  exact hx (Set.mem_sUnion.mpr ⟨s, hsF, hxs (Set.mem_singleton x)⟩)

private lemma coveringNumber_ge_succ {c μ : Cardinal.{0}}
    (hμ : μ.IsRegular) (hμc : μ ≤ c) (hcof : c.ord.cof < μ) :
    Order.succ c ≤ coveringNumber c μ := by
  rw [Order.succ_le_iff]
  obtain ⟨F, hFcard, h1, h2⟩ := exists_cofinal_family c μ
  rw [← hFcard]
  by_contra hle
  push Not at hle
  have hμ_lt : μ < c := by
    rcases lt_or_eq_of_le hμc with h | rfl
    · exact h
    · rw [hμ.cof_ord] at hcof; exact absurd hcof (lt_irrefl _)
  have hc_inf : ℵ₀ ≤ c := le_trans hμ.aleph0_le hμc
  have hcard_tt : #(c.ord.ToType) = c := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hF_le : #F ≤ #(c.ord.ToType) := by rw [hcard_tt]; exact hle
  obtain ⟨e⟩ := hF_le
  obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq (α := c.ord.ToType)
  have hS_eq : #S = c.ord.cof := by rw [hS_card, Ordinal.cof_toType]
  have hnoMax : NoMaxOrder c.ord.ToType := Cardinal.noMaxOrder hc_inf
  have hf_cof : ∀ x : c.ord.ToType, ∃ y : S, x < y.1 := by
    intro x
    obtain ⟨x', hx'⟩ := exists_gt x
    obtain ⟨y, hyS, hxy⟩ := hS_cof x'
    exact ⟨⟨y, hyS⟩, lt_of_lt_of_le hx' hxy⟩
  have hex : ∀ y : S, ∃ x : c.out, ∀ s : F, e s < y.1 → x ∉ s.1 := by
    intro y
    let Fy : Set (Set c.out) := {t | ∃ s : F, t = s.1 ∧ e s < y.1}
    have hFy_card : #Fy < c := by
      have hinj : #Fy ≤ #(y.1.toOrd.1.ToType) := by
        refine Cardinal.mk_le_of_injective
          (f := fun t : Fy => Ordinal.ToType.mk ⟨(e t.2.choose).toOrd.1,
            Set.mem_Iio.mpr ((Ordinal.ToType.mk.symm.lt_iff_lt).mpr t.2.choose_spec.2)⟩) ?_
        intro t₁ t₂ h
        dsimp only at h
        have h1' := (Ordinal.ToType.mk (o := y.1.toOrd.1)).injective h
        have hord : (e t₁.2.choose).toOrd.1 = (e t₂.2.choose).toOrd.1 :=
          congrArg (Subtype.val : Set.Iio y.1.toOrd.1 → Ordinal.{0}) h1'
        have hto : (e t₁.2.choose).toOrd = (e t₂.2.choose).toOrd := Subtype.ext hord
        have heq : e t₁.2.choose = e t₂.2.choose := Ordinal.ToType.mk.symm.injective hto
        have hs : t₁.2.choose = t₂.2.choose := e.injective heq
        exact Subtype.ext (by rw [t₁.2.choose_spec.1, t₂.2.choose_spec.1, hs])
      have hcard_y : #(y.1.toOrd.1.ToType) < c := by
        rw [Cardinal.mk_toType]
        exact Cardinal.lt_ord.mp (Set.mem_Iio.mp y.1.toOrd.2)
      exact lt_of_le_of_lt hinj hcard_y
    have hunion_lt : #(⋃₀ Fy) < c := by
      have hle' : #(⋃₀ Fy) ≤ Cardinal.sum (fun t : Fy => #(t.1 : Set c.out)) := by
        rw [Set.sUnion_eq_iUnion]
        exact Cardinal.mk_iUnion_le_sum_mk
      have hsum_le : Cardinal.sum (fun t : Fy => #(t.1 : Set c.out)) ≤ #Fy * μ := by
        calc Cardinal.sum (fun t : Fy => #(t.1 : Set c.out))
            ≤ Cardinal.sum (fun _ : Fy => μ) :=
              Cardinal.sum_le_sum _ _ (fun t => by
                rcases t.2 with ⟨s, hts, _⟩
                rw [hts]; exact (h1 s.1 s.2).le)
          _ = #Fy * μ := by simp [Cardinal.sum_const]
      exact lt_of_le_of_lt (le_trans hle' hsum_le) (Cardinal.mul_lt_of_lt hc_inf hFy_card hμ_lt)
    have hne : ⋃₀ Fy ≠ Set.univ := by
      intro heq
      rw [heq, Cardinal.mk_univ, Cardinal.mk_out] at hunion_lt
      exact lt_irrefl c hunion_lt
    obtain ⟨x, hx⟩ : ∃ x : c.out, x ∉ ⋃₀ Fy := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_of_forall hall)
    exact ⟨x, fun s hs hxs => hx (Set.mem_sUnion.mpr ⟨s.1, ⟨s, rfl, hs⟩, hxs⟩)⟩
  choose x hx using hex
  let A : Set c.out := Set.range x
  have hA : #A < μ := by
    calc #A ≤ #S := Cardinal.mk_range_le
      _ = c.ord.cof := hS_eq
      _ < μ := hcof
  obtain ⟨s, hsF, hAs⟩ := h2 A hA
  obtain ⟨y, hy⟩ := hf_cof (e ⟨s, hsF⟩)
  exact hx y ⟨s, hsF⟩ hy (hAs ⟨y, rfl⟩)

private lemma coveringNumber_le_succ_pow {c μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) :
    coveringNumber c μ ≤ (c + 1) ^ μ := by
  let F : Set (Set c.out) := {a : Set c.out | #a < μ}
  have hle : coveringNumber c μ ≤ #F :=
    coveringNumber_le (fun _ ha => ha) (fun a ha => ⟨a, ha, subset_rfl⟩)
  refine le_trans hle ?_
  let φ : (μ.out → Option c.out) → Set c.out := fun g => {x : c.out | some x ∈ Set.range g}
  have hsurj : ∀ a ∈ F, ∃ g : μ.out → Option c.out, φ g = a := by
    intro a ha
    have ha_le : #a ≤ #(μ.out) := by rw [Cardinal.mk_out]; exact ha.le
    by_cases hne : a.Nonempty
    · have : Nonempty a := hne.to_subtype
      obtain ⟨g⟩ := ha_le
      have hh : Function.Surjective (Function.invFun g) := by
        intro y; exact ⟨g y, Function.leftInverse_invFun g.injective y⟩
      refine ⟨fun i => some (Function.invFun g i).1, ?_⟩
      ext x
      change (∃ i, some (Function.invFun g i).1 = some x) ↔ x ∈ a
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨i, rfl⟩; exact (Function.invFun g i).2
      · intro hx; obtain ⟨i, hi⟩ := hh ⟨x, hx⟩; exact ⟨i, congrArg Subtype.val hi⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fun _ => none, ?_⟩
      ext x
      simp [φ]
  have hF_le : #F ≤ #(μ.out → Option c.out) := by
    refine Cardinal.mk_le_of_surjective (f := fun g =>
      if h : φ g ∈ F then ⟨φ g, h⟩ else ⟨∅, by
        show #(∅ : Set c.out) < μ
        simp only [Cardinal.mk_eq_zero]
        exact lt_of_lt_of_le Cardinal.aleph0_pos hμ⟩) ?_
    rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := hsurj a ha
    exact ⟨g, by simp [hg, ha]⟩
  calc #F ≤ #(μ.out → Option c.out) := hF_le
    _ = (c + 1) ^ μ := by
        simp [Cardinal.mk_option]

private lemma coveringNumber_le_max_pow {a c μ : Cardinal.{0}}
    (hac : a ≤ c) (hμ : ℵ₀ ≤ μ) : coveringNumber a μ ≤ (max c 2) ^ μ := by
  have h1 : a + 1 ≤ max c 2 * max c 2 := by
    have h2 : (2 : Cardinal.{0}) ≤ max c 2 := le_max_right c 2
    have ha : a ≤ max c 2 := le_trans hac (le_max_left c 2)
    calc a + 1 ≤ max c 2 + max c 2 := add_le_add ha (le_trans one_le_two h2)
      _ = 2 * max c 2 := by rw [two_mul]
      _ ≤ max c 2 * max c 2 := mul_le_mul' h2 le_rfl
  have hpow_inf : ℵ₀ ≤ (max c 2) ^ μ := by
    calc ℵ₀ ≤ μ := hμ
      _ ≤ (2 : Cardinal.{0}) ^ μ := (Cardinal.cantor μ).le
      _ ≤ (max c 2) ^ μ := Cardinal.power_le_power_right (le_max_right c 2)
  calc coveringNumber a μ
      ≤ (a + 1) ^ μ := coveringNumber_le_succ_pow hμ
    _ ≤ (max c 2 * max c 2) ^ μ := Cardinal.power_le_power_right h1
    _ = (max c 2) ^ μ * (max c 2) ^ μ := Cardinal.mul_power
    _ = (max c 2) ^ μ := Cardinal.mul_eq_self hpow_inf

private lemma coveringNumber_aleph1_le_succ_pow (c : Cardinal.{0}) :
    coveringNumber c (aleph 1) ≤ (c + 1) ^ ℵ₀ := by
  have h_al1 : aleph 1 = Order.succ ℵ₀ := by
    rw [← zero_add (1 : Ordinal.{0}), ← Cardinal.succ_aleph, Cardinal.aleph_zero]
  have h_al1_reg : (aleph 1).IsRegular := by
    rw [h_al1]; exact Cardinal.isRegular_succ le_rfl
  let F : Set (Set c.out) := {a : Set c.out | #a < aleph 1}
  have hle : coveringNumber c (aleph 1) ≤ #F :=
    coveringNumber_le (fun _ ha => ha) (fun a ha => ⟨a, ha, subset_rfl⟩)
  refine le_trans hle ?_
  let φ : (ℕ → Option c.out) → Set c.out := fun g => {x : c.out | some x ∈ Set.range g}
  have hsurj : ∀ a ∈ F, ∃ g : ℕ → Option c.out, φ g = a := by
    intro a ha
    have ha_le : #a ≤ #ℕ := by
      rw [Cardinal.mk_nat]
      exact Order.lt_succ_iff.mp (h_al1 ▸ ha)
    by_cases hne : a.Nonempty
    · have : Nonempty a := hne.to_subtype
      obtain ⟨g⟩ := ha_le
      have hh : Function.Surjective (Function.invFun g) := by
        intro y; exact ⟨g y, Function.leftInverse_invFun g.injective y⟩
      refine ⟨fun n => some (Function.invFun g n).1, ?_⟩
      ext x
      change (∃ n, some (Function.invFun g n).1 = some x) ↔ x ∈ a
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨n, rfl⟩; exact (Function.invFun g n).2
      · intro hx; obtain ⟨n, hn⟩ := hh ⟨x, hx⟩; exact ⟨n, congrArg Subtype.val hn⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => none, by ext x; simp [φ]⟩
  have hF_le : #F ≤ #(ℕ → Option c.out) := by
    refine Cardinal.mk_le_of_surjective (f := fun g =>
      if h : φ g ∈ F then ⟨φ g, h⟩ else ⟨∅, by
        show #(∅ : Set c.out) < aleph 1
        simp only [Cardinal.mk_eq_zero]
        exact lt_of_lt_of_le Cardinal.aleph0_pos h_al1_reg.aleph0_le⟩) ?_
    rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := hsurj a ha
    exact ⟨g, by simp [hg, ha]⟩
  calc #F ≤ #(ℕ → Option c.out) := hF_le
    _ = (c + 1) ^ ℵ₀ := by simp [Cardinal.mk_option]

private lemma coveringNumber_aleph1_eq_pow {c : Cardinal.{0}}
    (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ c) :
    coveringNumber c (aleph 1) = c ^ ℵ₀ := by
  have h_al1 : aleph 1 = Order.succ ℵ₀ := by
    rw [← zero_add (1 : Ordinal.{0}), ← Cardinal.succ_aleph, Cardinal.aleph_zero]
  have h_al1_le_cont : aleph 1 ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    rw [h_al1, Order.succ_le_iff]
    exact Cardinal.cantor ℵ₀
  have hc_inf : ℵ₀ ≤ c := le_trans (le_trans (Order.le_succ ℵ₀) (h_al1 ▸ h_al1_le_cont)) hc
  have h_al1_reg : (aleph 1).IsRegular := by
    rw [h_al1]
    exact Cardinal.isRegular_succ le_rfl
  apply le_antisymm
  · calc coveringNumber c (aleph 1)
        ≤ (c + 1) ^ ℵ₀ := coveringNumber_aleph1_le_succ_pow c
      _ = c ^ ℵ₀ := by rw [Cardinal.add_eq_left hc_inf (le_trans Cardinal.one_le_aleph0 hc_inf)]
  · obtain ⟨F, hFcard, h1, h2⟩ := exists_cofinal_family c (aleph 1)
    rw [← hFcard]
    have hF_ge_c : c ≤ #F := by
      rw [hFcard]
      exact coveringNumber_ge_self h_al1_reg (le_trans h_al1_le_cont hc)
    have hF_ge_cont : (2 : Cardinal.{0}) ^ ℵ₀ ≤ #F := le_trans hc hF_ge_c
    have hF_inf : ℵ₀ ≤ #F := le_trans hc_inf hF_ge_c
    have hpow_le : c ^ ℵ₀ ≤ Cardinal.sum (fun s : F => #(ℕ → (s.1 : Set c.out))) := by
      have heq : c ^ ℵ₀ = #(ℕ → c.out) := by simp
      rw [heq]
      have hsur : Function.Surjective
          (fun p : Σ s : F, (ℕ → (s.1 : Set c.out)) => fun n => (p.2 n).1) := by
        intro f
        have hrange : #(Set.range f) < aleph 1 := by
          rw [h_al1, Order.lt_succ_iff]
          exact le_trans Cardinal.mk_range_le (by rw [Cardinal.mk_nat])
        obtain ⟨s, hsF, hsub⟩ := h2 (Set.range f) hrange
        exact ⟨⟨⟨s, hsF⟩, fun n => ⟨f n, hsub ⟨n, rfl⟩⟩⟩, rfl⟩
      calc #(ℕ → c.out) ≤ #(Σ s : F, (ℕ → (s.1 : Set c.out))) :=
            Cardinal.mk_le_of_surjective hsur
        _ = Cardinal.sum (fun s : F => #(ℕ → (s.1 : Set c.out))) := Cardinal.mk_sigma _
    have hterm : ∀ s : F, #(ℕ → (s.1 : Set c.out)) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
      intro s
      have hs_arr : #(ℕ → (s.1 : Set c.out)) = #(s.1 : Set c.out) ^ ℵ₀ := by
        simp
      rw [hs_arr]
      have hs_le : #(s.1 : Set c.out) ≤ ℵ₀ :=
        Order.lt_succ_iff.mp (h_al1 ▸ h1 s.1 s.2)
      calc #(s.1 : Set c.out) ^ ℵ₀ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right hs_le
        _ = (2 : Cardinal.{0}) ^ ℵ₀ := aleph0_pow_aleph0_eq
    calc c ^ ℵ₀
        ≤ Cardinal.sum (fun s : F => #(ℕ → (s.1 : Set c.out))) := hpow_le
      _ ≤ Cardinal.sum (fun _ : F => (2 : Cardinal.{0}) ^ ℵ₀) :=
          Cardinal.sum_le_sum _ _ hterm
      _ = #F * (2 : Cardinal.{0}) ^ ℵ₀ := by simp [Cardinal.sum_const]
      _ = #F := Cardinal.mul_eq_left hF_inf hF_ge_cont
          (lt_of_lt_of_le Cardinal.aleph0_pos
            (le_trans (Order.le_succ ℵ₀) (h_al1 ▸ h_al1_le_cont))).ne'

private lemma coveringNumber_eq_self_of_cof_ge {c μ : Cardinal.{0}}
    (hμ : μ.IsRegular) (hμc : μ ≤ c) (hcof : μ ≤ c.ord.cof)
    (hprev : ∀ a < c, coveringNumber a μ ≤ c) :
    coveringNumber c μ = c := by
  apply le_antisymm _ (coveringNumber_ge_self hμ hμc)
  have hc_inf : ℵ₀ ≤ c := le_trans hμ.aleph0_le hμc
  have hcard_tt : #(c.ord.ToType) = c := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have heq : Nonempty (c.out ≃ c.ord.ToType) := by
    rw [← Cardinal.eq, Cardinal.mk_out, hcard_tt]
  obtain ⟨e⟩ := heq
  have hstep : ∀ x₀ : c.ord.ToType,
      ∃ G : Set (Set c.out), #G ≤ c ∧ (∀ s ∈ G, #s < μ) ∧
        (∀ A : Set c.out, #A < μ → (∀ x ∈ A, (e x).toOrd.1 < x₀.toOrd.1) → ∃ s ∈ G, A ⊆ s) := by
    intro x₀
    let a : Cardinal.{0} := x₀.toOrd.1.card
    have ha_lt : a < c := Cardinal.lt_ord.mp (Set.mem_Iio.mp x₀.toOrd.2)
    have hcard_o : #(x₀.toOrd.1.ToType) = a := Cardinal.mk_toType x₀.toOrd.1
    have heo : Nonempty (a.out ≃ x₀.toOrd.1.ToType) := by
      rw [← Cardinal.eq, Cardinal.mk_out, hcard_o]
    obtain ⟨eo⟩ := heo
    obtain ⟨F, hFcard, h1, h2⟩ := exists_cofinal_family a μ
    let emb : a.out → c.out := fun y =>
      e.symm (Ordinal.ToType.mk ⟨(eo y).toOrd.1,
        Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp (eo y).toOrd.2)
          (Set.mem_Iio.mp x₀.toOrd.2))⟩)
    have hemb_inj : Function.Injective emb := by
      intro y₁ y₂ h
      have h1' := (Ordinal.ToType.mk (o := c.ord)).injective (e.symm.injective h)
      have h2' : (eo y₁).toOrd = (eo y₂).toOrd :=
        Subtype.ext (congrArg (Subtype.val : Set.Iio c.ord → Ordinal.{0}) h1')
      exact eo.injective (Ordinal.ToType.mk.symm.injective h2')
    let G : Set (Set c.out) := (fun s => emb '' s) '' F
    refine ⟨G, ?_, ?_, ?_⟩
    · calc #G ≤ #F := Cardinal.mk_image_le
        _ = coveringNumber a μ := hFcard
        _ ≤ c := hprev a ha_lt
    · rintro _ ⟨s, hsF, rfl⟩
      rw [Cardinal.mk_image_eq hemb_inj]
      exact h1 s hsF
    · intro A hA hAbnd
      let B : Set a.out := {y | emb y ∈ A}
      have hB_le : #B ≤ #A :=
        Cardinal.mk_le_of_injective (f := fun y : B => (⟨emb y.1, y.2⟩ : A)) (fun y₁ y₂ h =>
          Subtype.ext (hemb_inj (congrArg Subtype.val h)))
      obtain ⟨s, hsF, hBs⟩ := h2 B (lt_of_le_of_lt hB_le hA)
      refine ⟨emb '' s, ⟨s, hsF, rfl⟩, ?_⟩
      intro x hxA
      let y : a.out := eo.symm (Ordinal.ToType.mk ⟨(e x).toOrd.1, Set.mem_Iio.mpr (hAbnd x hxA)⟩)
      have hy_emb : emb y = x := by
        dsimp [emb, y]
        have hmk : Ordinal.ToType.mk
            ⟨(eo (eo.symm (Ordinal.ToType.mk ⟨(e x).toOrd.1,
                Set.mem_Iio.mpr (hAbnd x hxA)⟩))).toOrd.1,
              Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp (eo (eo.symm (Ordinal.ToType.mk
                ⟨(e x).toOrd.1, Set.mem_Iio.mpr (hAbnd x hxA)⟩))).toOrd.2)
                (Set.mem_Iio.mp x₀.toOrd.2))⟩ = e x := by
          apply Ordinal.ToType.mk.symm.injective
          apply Subtype.ext
          simp
        rw [hmk, Equiv.symm_apply_apply]
      have hyB : y ∈ B := by show emb y ∈ A; rw [hy_emb]; exact hxA
      exact ⟨y, hBs hyB, hy_emb⟩
  choose G hGcard hGlt hGcov using hstep
  let F : Set (Set c.out) := ⋃ x₀ : c.ord.ToType, G x₀
  have hFcard : #F ≤ c := by
    calc #F ≤ Cardinal.sum (fun x₀ : c.ord.ToType => #(G x₀)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : c.ord.ToType => c) := Cardinal.sum_le_sum _ _ hGcard
      _ = #(c.ord.ToType) * c := by simp [Cardinal.sum_const]
      _ = c * c := by rw [hcard_tt]
      _ = c := Cardinal.mul_eq_self hc_inf
  refine le_trans (coveringNumber_le ?_ ?_) hFcard
  · intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨x₀, hx₀⟩
    exact hGlt x₀ s hx₀
  · intro A hA
    have hlt_cof : #A < c.ord.cof := lt_of_lt_of_le hA hcof
    let o : Ordinal.{0} := ⨆ x : A, (e x.1).toOrd.1 + 1
    have ho_lt : o < c.ord :=
      Ordinal.iSup_add_one_lt_of_lt_cof hlt_cof (fun x => Set.mem_Iio.mp (e x.1).toOrd.2)
    let x₀ : c.ord.ToType := Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr ho_lt⟩
    have hAbnd : ∀ x ∈ A, (e x).toOrd.1 < x₀.toOrd.1 := by
      intro x hx
      have : x₀.toOrd.1 = o := by simp [x₀]
      rw [this]
      exact Ordinal.lt_iSup_add_one (fun y : A => (e y.1).toOrd.1) ⟨x, hx⟩
    obtain ⟨s, hsGo, hAs⟩ := hGcov x₀ A hA hAbnd
    exact ⟨s, Set.mem_iUnion.mpr ⟨x₀, hsGo⟩, hAs⟩

private lemma general_regular_equiv (κ μ : Cardinal.{0}) (hμ : μ.IsRegular) :
    let θ₁ : Cardinal.{0} := (max (max κ μ) 2) ^ μ
    (∀ c : Cardinal.{0}, θ₁ ≤ c → c.ord.cof < μ →
      coveringNumber c μ ≤ Order.succ c) ↔
    (∀ c : Cardinal.{0}, θ₁ ≤ c →
      coveringNumber c μ = if μ ≤ c.ord.cof then c else Order.succ c) := by
  intro θ₁
  have h2_le_base : (2 : Cardinal.{0}) ≤ max (max κ μ) 2 := le_max_right _ 2
  have hμ_le_θ₁ : μ ≤ θ₁ := by
    calc μ ≤ (2 : Cardinal.{0}) ^ μ := (Cardinal.cantor μ).le
      _ ≤ (max (max κ μ) 2) ^ μ := Cardinal.power_le_power_right h2_le_base
  have hθ₁_pow : θ₁ ^ μ = θ₁ := by
    dsimp [θ₁]
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hμ.aleph0_le]
  constructor
  · intro hlow c
    refine WellFoundedLT.induction
      (motive := fun c => θ₁ ≤ c → coveringNumber c μ = if μ ≤ c.ord.cof then c else Order.succ c)
      c (fun c ih hc => ?_)
    have hμc : μ ≤ c := le_trans hμ_le_θ₁ hc
    by_cases hcof : μ ≤ c.ord.cof
    · rw [if_pos hcof]
      refine coveringNumber_eq_self_of_cof_ge hμ hμc hcof (fun a ha => ?_)
      by_cases haθ : θ₁ ≤ a
      · have hiha := ih a ha haθ
        rw [hiha]
        split_ifs
        · exact ha.le
        · exact Order.succ_le_of_lt ha
      · push Not at haθ
        calc coveringNumber a μ
            ≤ (max θ₁ 2) ^ μ := coveringNumber_le_max_pow haθ.le hμ.aleph0_le
          _ = θ₁ ^ μ := by
              rw [max_eq_left (le_trans two_le_aleph0 (le_trans hμ.aleph0_le hμ_le_θ₁))]
          _ = θ₁ := hθ₁_pow
          _ ≤ c := hc
    · rw [if_neg hcof]
      have hlt : c.ord.cof < μ := lt_of_not_ge hcof
      exact le_antisymm (hlow c hc hlt) (coveringNumber_ge_succ hμ hμc hlt)
  · intro hfull c hc hcof
    have h := hfull c hc
    rw [if_neg (not_le_of_gt hcof)] at h
    exact h.le

private lemma sch_countable_equiv (κ : Cardinal.{0}) :
    let θ₀ : Cardinal.{0} := (max κ 2) ^ ℵ₀
    ((∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ → c ^ ℵ₀ = Order.succ c) ↔
      (∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ →
        coveringNumber c (aleph 1) ≤ Order.succ c)) ∧
    ((∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ →
        coveringNumber c (aleph 1) ≤ Order.succ c) ↔
      (∀ c : Cardinal.{0}, θ₀ ≤ c →
        coveringNumber c (aleph 1) =
          if aleph 1 ≤ c.ord.cof then c else Order.succ c)) := by
  intro θ₀
  have h_al1 : aleph 1 = Order.succ ℵ₀ := by
    rw [← zero_add (1 : Ordinal.{0}), ← Cardinal.succ_aleph, Cardinal.aleph_zero]
  have h_al1_reg : (aleph 1).IsRegular := by
    rw [h_al1]; exact Cardinal.isRegular_succ le_rfl
  have hcont_le_θ₀ : (2 : Cardinal.{0}) ^ ℵ₀ ≤ θ₀ :=
    Cardinal.power_le_power_right (le_max_right κ 2)
  have h_al1_le_θ₀ : aleph 1 ≤ θ₀ := by
    have : aleph 1 ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
      rw [h_al1, Order.succ_le_iff]; exact Cardinal.cantor ℵ₀
    exact le_trans this hcont_le_θ₀
  have hθ₀_inf : ℵ₀ ≤ θ₀ := le_trans h_al1_reg.aleph0_le h_al1_le_θ₀
  have hθ₀_pow : θ₀ ^ ℵ₀ = θ₀ := by
    dsimp [θ₀]
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
  have hcof_iff : ∀ c : Cardinal.{0}, θ₀ ≤ c → (c.ord.cof < aleph 1 ↔ c.ord.cof = ℵ₀) := by
    intro c hc
    have hc_inf : ℵ₀ ≤ c := le_trans hθ₀_inf hc
    have hcof_ge : ℵ₀ ≤ c.ord.cof :=
      Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hc_inf))
    rw [h_al1, Order.lt_succ_iff]
    exact ⟨fun h => le_antisymm h hcof_ge, fun h => h.le⟩
  constructor
  · constructor
    · intro hsch c hc hcof
      rw [coveringNumber_aleph1_eq_pow (le_trans hcont_le_θ₀ hc)]
      exact (hsch c hc hcof).le
    · intro hcov c hc hcof
      rw [← coveringNumber_aleph1_eq_pow (le_trans hcont_le_θ₀ hc)]
      exact le_antisymm (hcov c hc hcof)
        (coveringNumber_ge_succ h_al1_reg (le_trans h_al1_le_θ₀ hc) ((hcof_iff c hc).mpr hcof))
  · constructor
    · intro hlow c
      refine WellFoundedLT.induction
        (motive := fun c => θ₀ ≤ c →
          coveringNumber c (aleph 1) = if aleph 1 ≤ c.ord.cof then c else Order.succ c)
        c (fun c ih hc => ?_)
      have hμc : aleph 1 ≤ c := le_trans h_al1_le_θ₀ hc
      by_cases hcof : aleph 1 ≤ c.ord.cof
      · rw [if_pos hcof]
        refine coveringNumber_eq_self_of_cof_ge h_al1_reg hμc hcof (fun a ha => ?_)
        by_cases haθ : θ₀ ≤ a
        · have hiha := ih a ha haθ
          rw [hiha]
          split_ifs
          · exact ha.le
          · exact Order.succ_le_of_lt ha
        · push Not at haθ
          have h1 : a + 1 ≤ θ₀ := by
            rcases lt_or_ge a ℵ₀ with hfin | hinf
            · exact le_trans (add_le_add hfin.le Cardinal.one_le_aleph0)
                (by rw [Cardinal.add_eq_self le_rfl]; exact hθ₀_inf)
            · rw [Cardinal.add_eq_left hinf (le_trans Cardinal.one_le_aleph0 hinf)]
              exact haθ.le
          calc coveringNumber a (aleph 1)
              ≤ (a + 1) ^ ℵ₀ := coveringNumber_aleph1_le_succ_pow a
            _ ≤ θ₀ ^ ℵ₀ := Cardinal.power_le_power_right h1
            _ = θ₀ := hθ₀_pow
            _ ≤ c := hc
      · rw [if_neg hcof]
        have hlt : c.ord.cof < aleph 1 := lt_of_not_ge hcof
        have heq : c.ord.cof = ℵ₀ := (hcof_iff c hc).mp hlt
        exact le_antisymm (hlow c hc heq) (coveringNumber_ge_succ h_al1_reg hμc hlt)
    · intro hfull c hc hcof
      have h := hfull c hc
      have hlt : c.ord.cof < aleph 1 := (hcof_iff c hc).mpr hcof
      rw [if_neg (not_le_of_gt hlt)] at h
      exact h.le

end OMA.P_mo_436206

open OMA.P_mo_436206 in
theorem OMA.solution : type_of% @OMA.S_mo_436206.main := by
  refine ⟨?_, fun c hc => coveringNumber_aleph1_eq_pow hc,
    fun κ => sch_countable_equiv κ,
    fun κ μ hμ => general_regular_equiv κ μ hμ⟩
  intro c μ hμ hμc
  exact ⟨coveringNumber_ge_self hμ hμc, fun hcof => coveringNumber_ge_succ hμ hμc hcof⟩
