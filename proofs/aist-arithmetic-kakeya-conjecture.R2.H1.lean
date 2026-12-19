import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2

open OMA.S_aist_arithmetic_kakeya_conjecture

namespace OMA_ArithKakeya_R2_H1

private noncomputable def ent {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) : ℝ :=
  -∑ z ∈ Finset.univ.image f,
    let m := ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i
    m * Real.log m

private noncomputable def mass {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) (z : α) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i

private lemma ent_eq_neg_sum_mass {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) :
    ent w f = -∑ z ∈ Finset.univ.image f, mass w f z * Real.log (mass w f z) := rfl

private lemma ent_eq_of_superset {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) (f : Fin n → α) (S : Finset α) (hsub : Finset.univ.image f ⊆ S) :
    ent w f = -∑ z ∈ S, mass w f z * Real.log (mass w f z) := by
  rw [ent_eq_neg_sum_mass]
  congr 1
  refine Finset.sum_subset hsub fun z _ hz => ?_
  have hemp : Finset.univ.filter (fun i => f i = z) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hfi
    exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfi⟩)
  simp [mass, hemp]

private lemma mass_nonneg {n : ℕ} {α : Type*} [DecidableEq α]
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (f : Fin n → α) (z : α) :
    0 ≤ mass w f z :=
  Finset.sum_nonneg fun i _ => hw i

private lemma ent_eq_of_iff {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (f : Fin n → α) (g : Fin n → β)
    (hiff : ∀ i j : Fin n, f i = f j ↔ g i = g j) :
    ent w f = ent w g := by
  rw [ent_eq_neg_sum_mass, ent_eq_neg_sum_mass]
  congr 1
  have hex : ∀ z ∈ Finset.univ.image f, ∃ i : Fin n, f i = z := fun z hz => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact ⟨i, hi⟩
  choose idx hidx using hex
  refine Finset.sum_bij (fun z hz => g (idx z hz)) ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_image.mpr ⟨idx z hz, Finset.mem_univ _, rfl⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [← hidx z₁ hz₁, ← hidx z₂ hz₂]
    exact (hiff _ _).mpr heq
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hfj : f j ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    refine ⟨f j, hfj, ?_⟩
    exact (hiff _ _).mp (hidx (f j) hfj)
  · intro z hz
    have hfilt : Finset.univ.filter (fun i => f i = z) =
        Finset.univ.filter (fun i => g i = g (idx z hz)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        exact (hiff i (idx z hz)).mp (hi.trans (hidx z hz).symm)
      · intro hg
        exact ((hiff i (idx z hz)).mpr hg).trans (hidx z hz)
    simp only [mass, hfilt]

private lemma sum_mass_pair_snd {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Fin n → ℝ) (A : Fin n → α) (B : Fin n → β) (SB : Finset β)
    (hSB : Finset.univ.image B ⊆ SB) (a : α) :
    ∑ b ∈ SB, mass w (fun i => (A i, B i)) (a, b) = mass w A a := by
  unfold mass
  rw [← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha
      exact ⟨B i, hSB (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), ha, rfl⟩
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).2
    have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).2
    exact hne (e1.symm.trans e2)

private lemma ent_le_ent_pair {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Fin n → α) (B : Fin n → β) :
    ent w A ≤ ent w (fun i => (A i, B i)) := by
  set SA := Finset.univ.image A
  set SB := Finset.univ.image B
  have hsub : Finset.univ.image (fun i => (A i, B i)) ⊆ SA ×ˢ SB := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  rw [ent_eq_neg_sum_mass w A, ent_eq_of_superset w _ (SA ×ˢ SB) hsub, Finset.sum_product]
  rw [neg_le_neg_iff]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : ∑ b ∈ SB, mass w (fun i => (A i, B i)) (a, b) = mass w A a :=
    sum_mass_pair_snd w A B SB (Finset.Subset.refl _) a
  calc ∑ b ∈ SB, mass w (fun i => (A i, B i)) (a, b) * Real.log (mass w (fun i => (A i, B i)) (a, b))
      ≤ ∑ b ∈ SB, mass w (fun i => (A i, B i)) (a, b) * Real.log (mass w A a) := by
        refine Finset.sum_le_sum fun b hb => ?_
        set mab := mass w (fun i => (A i, B i)) (a, b)
        have hmab_nn : 0 ≤ mab := mass_nonneg hw _ _
        rcases eq_or_lt_of_le hmab_nn with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have hle : mab ≤ mass w A a := by
            rw [← hsum]
            exact Finset.single_le_sum (fun b' _ => mass_nonneg hw _ _) hb
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hmab_nn
    _ = mass w A a * Real.log (mass w A a) := by
        rw [← Finset.sum_mul, hsum]

private lemma ent_submodular {n : ℕ} {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Fin n → α) (B : Fin n → β) (C : Fin n → γ) :
    ent w (fun i => ((A i, B i), C i)) + ent w C ≤
      ent w (fun i => (A i, C i)) + ent w (fun i => (B i, C i)) := by
  set SA := Finset.univ.image A
  set SB := Finset.univ.image B
  set SC := Finset.univ.image C
  have hsubABC : Finset.univ.image (fun i => ((A i, B i), C i)) ⊆ (SA ×ˢ SB) ×ˢ SC := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hsubAC : Finset.univ.image (fun i => (A i, C i)) ⊆ SA ×ˢ SC := by
    intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hsubBC : Finset.univ.image (fun i => (B i, C i)) ⊆ SB ×ˢ SC := by
    intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let p : α → β → γ → ℝ := fun a b c => mass w (fun i => ((A i, B i), C i)) ((a, b), c)
  let pAC : α → γ → ℝ := fun a c => mass w (fun i => (A i, C i)) (a, c)
  let pBC : β → γ → ℝ := fun b c => mass w (fun i => (B i, C i)) (b, c)
  let pC : γ → ℝ := fun c => mass w C c
  have hsum_b : ∀ a c, ∑ b ∈ SB, p a b c = pAC a c := by
    intro a c
    have h1 := sum_mass_pair_snd w (fun i => (A i, C i)) B SB (Finset.Subset.refl _) (a, c)
    dsimp only [pAC]
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold p mass
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  have hsum_a : ∀ b c, ∑ a ∈ SA, p a b c = pBC b c := by
    intro b c
    have h1 := sum_mass_pair_snd w (fun i => (B i, C i)) A SA (Finset.Subset.refl _) (b, c)
    dsimp only [pBC]
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold p mass
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  have hsum_AC : ∀ c, ∑ a ∈ SA, pAC a c = pC c := by
    intro c
    have h1 := sum_mass_pair_snd w C A SA (Finset.Subset.refl _) c
    dsimp only [pC]
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold pAC mass
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  have hsum_BC : ∀ c, ∑ b ∈ SB, pBC b c = pC c := by
    intro c
    have h1 := sum_mass_pair_snd w C B SB (Finset.Subset.refl _) c
    dsimp only [pC]
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold pBC mass
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  have hcore : ∀ c ∈ SC,
      ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pAC a c) +
      ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pBC b c) ≤
      ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (p a b c) +
      ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pC c) := by
    intro c _
    have hpC_nn : 0 ≤ pC c := mass_nonneg hw C c
    rcases eq_or_lt_of_le hpC_nn with hpC0 | hpC_pos
    · have hp0 : ∀ a ∈ SA, ∀ b ∈ SB, p a b c = 0 := by
        intro a ha b hb
        have hle1 : p a b c ≤ pAC a c := by
          rw [← hsum_b a c]
          exact Finset.single_le_sum (f := fun b' => p a b' c) (fun b' _ => mass_nonneg hw _ _) hb
        have hle2 : pAC a c ≤ pC c := by
          rw [← hsum_AC c]
          exact Finset.single_le_sum (f := fun a' => pAC a' c) (fun a' _ => mass_nonneg hw _ _) ha
        linarith [mass_nonneg hw (fun i => ((A i, B i), C i)) ((a, b), c)]
      have h0 : ∀ f : α → β → ℝ, ∑ a ∈ SA, ∑ b ∈ SB, p a b c * f a b = 0 := by
        intro f
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        rw [hp0 a ha b hb, zero_mul]
      rw [h0, h0, h0, h0]
    · have hterm : ∀ a ∈ SA, ∀ b ∈ SB,
          p a b c * Real.log (pAC a c) + p a b c * Real.log (pBC b c) -
          (p a b c * Real.log (p a b c) + p a b c * Real.log (pC c)) ≤
          pAC a c * pBC b c / pC c - p a b c := by
        intro a ha b hb
        have hp_nn : 0 ≤ p a b c := mass_nonneg hw _ _
        have hpAC_nn : 0 ≤ pAC a c := mass_nonneg hw _ _
        have hpBC_nn : 0 ≤ pBC b c := mass_nonneg hw _ _
        rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
        · rw [← hp0]
          have hq : 0 ≤ pAC a c * pBC b c / pC c := div_nonneg (mul_nonneg hpAC_nn hpBC_nn) hpC_pos.le
          linarith
        · have hpAC_pos : 0 < pAC a c := lt_of_lt_of_le hp_pos
            (by rw [← hsum_b a c]; exact Finset.single_le_sum (f := fun b' => p a b' c) (fun b' _ => mass_nonneg hw _ _) hb)
          have hpBC_pos : 0 < pBC b c := lt_of_lt_of_le hp_pos
            (by rw [← hsum_a b c]; exact Finset.single_le_sum (f := fun a' => p a' b c) (fun a' _ => mass_nonneg hw _ _) ha)
          have hratio_pos : 0 < pAC a c * pBC b c / (p a b c * pC c) := by positivity
          have hlog_eq : Real.log (pAC a c * pBC b c / (p a b c * pC c)) =
              Real.log (pAC a c) + Real.log (pBC b c) - (Real.log (p a b c) + Real.log (pC c)) := by
            rw [Real.log_div (mul_pos hpAC_pos hpBC_pos).ne' (mul_pos hp_pos hpC_pos).ne',
              Real.log_mul hpAC_pos.ne' hpBC_pos.ne', Real.log_mul hp_pos.ne' hpC_pos.ne']
          have hgibbs := Real.log_le_sub_one_of_pos hratio_pos
          have hmul := mul_le_mul_of_nonneg_left hgibbs hp_pos.le
          have hrhs : p a b c * (pAC a c * pBC b c / (p a b c * pC c) - 1) =
              pAC a c * pBC b c / pC c - p a b c := by
            field_simp [hp_pos.ne', hpC_pos.ne']
          rw [hlog_eq] at hmul
          linarith
      have hsum_le :
          ∑ a ∈ SA, ∑ b ∈ SB,
            (p a b c * Real.log (pAC a c) + p a b c * Real.log (pBC b c) -
              (p a b c * Real.log (p a b c) + p a b c * Real.log (pC c))) ≤
          ∑ a ∈ SA, ∑ b ∈ SB, (pAC a c * pBC b c / pC c - p a b c) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
      have hrhs_zero : ∑ a ∈ SA, ∑ b ∈ SB, (pAC a c * pBC b c / pC c - p a b c) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        have h1 : ∑ a ∈ SA, ∑ b ∈ SB, pAC a c * pBC b c / pC c = pC c := by
          have : ∀ a, ∑ b ∈ SB, pAC a c * pBC b c / pC c = pAC a c * (∑ b ∈ SB, pBC b c) / pC c := by
            intro a; rw [Finset.mul_sum, Finset.sum_div]
          simp_rw [this, hsum_BC c, ← Finset.sum_div, ← Finset.sum_mul, hsum_AC c]
          field_simp [hpC_pos.ne']
        have h2 : ∑ a ∈ SA, ∑ b ∈ SB, p a b c = pC c := by
          simp_rw [hsum_b _ c, hsum_AC c]
        rw [h1, h2, sub_self]
      rw [hrhs_zero] at hsum_le
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
      linarith
  have hsum_all := Finset.sum_le_sum hcore
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have hAC_eq : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pAC a c) =
      ∑ x ∈ SA ×ˢ SC, pAC x.1 x.2 * Real.log (pAC x.1 x.2) := by
    symm
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hsum_b a c]
  have hBC_eq : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pBC b c) =
      ∑ x ∈ SB ×ˢ SC, pBC x.1 x.2 * Real.log (pBC x.1 x.2) := by
    symm
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hsum_a b c]
  have hABC_eq : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (p a b c) =
      ∑ x ∈ (SA ×ˢ SB) ×ˢ SC, mass w (fun i => ((A i, B i), C i)) x *
        Real.log (mass w (fun i => ((A i, B i), C i)) x) := by
    symm
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_product]
  have hC_eq : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, p a b c * Real.log (pC c) =
      ∑ c ∈ SC, pC c * Real.log (pC c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => by rw [hsum_b a c], hsum_AC c]
  rw [ent_eq_of_superset w _ ((SA ×ˢ SB) ×ˢ SC) hsubABC, ent_eq_neg_sum_mass w C,
    ent_eq_of_superset w _ (SA ×ˢ SC) hsubAC, ent_eq_of_superset w _ (SB ×ˢ SC) hsubBC]
  change -(∑ x ∈ (SA ×ˢ SB) ×ˢ SC, mass w (fun i => ((A i, B i), C i)) x *
      Real.log (mass w (fun i => ((A i, B i), C i)) x)) +
    -(∑ c ∈ SC, pC c * Real.log (pC c)) ≤
    -(∑ x ∈ SA ×ˢ SC, pAC x.1 x.2 * Real.log (pAC x.1 x.2)) +
    -(∑ x ∈ SB ×ˢ SC, pBC x.1 x.2 * Real.log (pBC x.1 x.2))
  linarith [hsum_all, hAC_eq, hBC_eq, hABC_eq, hC_eq]

private lemma ent_subadd {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum1 : ∑ i, w i = 1)
    (A : Fin n → α) (B : Fin n → β) :
    ent w (fun i => (A i, B i)) ≤ ent w A + ent w B := by
  have hsub := ent_submodular hw A B (fun _ : Fin n => ())
  have hunit : ent w (fun _ : Fin n => ()) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsum1
    · have himg : Finset.univ.image (fun _ : Fin n => ()) = {()} := by
        ext ⟨⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
        exact ⟨⟨0, hn⟩, trivial⟩
      rw [ent_eq_neg_sum_mass, himg, Finset.sum_singleton]
      have hm : mass w (fun _ : Fin n => ()) () = 1 := by
        unfold mass
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun _ => () = ()) = Finset.univ := by
          ext i; simp
        rw [hfilt]
        exact hsum1
      rw [hm, Real.log_one, mul_zero, neg_zero]
  have h1 : ent w (fun i => ((A i, B i), ())) = ent w (fun i => (A i, B i)) :=
    ent_eq_of_iff w _ _ (fun i j => by simp)
  have h2 : ent w (fun i => (A i, ())) = ent w A :=
    ent_eq_of_iff w _ _ (fun i j => by simp)
  have h3 : ent w (fun i => (B i, ())) = ent w B :=
    ent_eq_of_iff w _ _ (fun i j => by simp)
  linarith

private lemma han_cond {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {γ : Type*} [DecidableEq γ] (X : Fin m → Fin n → ℝ) (R : Fin n → γ),
      ((m : ℝ) - 1) * (ent w (fun j => (fun l : Fin m => X l j, R j)) - ent w R) ≤
        ∑ i : Fin m,
          (ent w (fun j => (fun l : {l : Fin m // l ≠ i} => X l.1 j, R j)) - ent w R)
  | 0, h, _, _, _, _ => by omega
  | 1, _, γ, _, X, R => by
    have h0 : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
    rw [h0, zero_mul, Fin.sum_univ_one]
    have heq : ent w (fun j => (fun l : {l : Fin 1 // l ≠ 0} => X l.1 j, R j)) = ent w R := by
      refine ent_eq_of_iff w _ _ fun a b => ?_
      simp only [Prod.mk.injEq, and_iff_right_iff_imp]
      intro _; funext ⟨l, hl⟩
      exact absurd (Subsingleton.elim l 0) hl
    rw [heq, sub_self]
  | m + 2, _, γ, _, X, R => by
    let X' : Fin (m + 1) → Fin n → ℝ := fun l => X l.castSucc
    let Y : Fin n → ℝ := X (Fin.last (m + 1))
    let RY : Fin n → γ × ℝ := fun j => (R j, Y j)
    have ih := han_cond hw (m + 1) (by omega) X' RY
    rw [Fin.sum_univ_castSucc]
    have hterm_cast : ∀ i : Fin (m + 1),
        ent w (fun j => (fun l : {l : Fin (m + 2) // l ≠ i.castSucc} => X l.1 j, R j)) =
        ent w (fun j => (fun l : {l : Fin (m + 1) // l ≠ i} => X' l.1 j, RY j)) := by
      intro i
      refine ent_eq_of_iff w _ _ fun a b => ?_
      simp only [Prod.mk.injEq, funext_iff, Subtype.forall, RY, X', Y]
      constructor
      · rintro ⟨h1, hR⟩
        refine ⟨fun l hl => h1 l.castSucc (fun he => hl (Fin.castSucc_injective _ he)),
          hR, h1 (Fin.last (m + 1)) (Fin.castSucc_lt_last i).ne'⟩
      · rintro ⟨h1, hR, hY⟩
        refine ⟨fun l hl => ?_, hR⟩
        exact Fin.lastCases (fun _ => hY) (fun l' hl' => h1 l' (fun he => hl' (congrArg Fin.castSucc he))) l hl
    have hterm_last :
        ent w (fun j => (fun l : {l : Fin (m + 2) // l ≠ Fin.last (m + 1)} => X l.1 j, R j)) =
        ent w (fun j => (fun l : Fin (m + 1) => X' l j, R j)) := by
      refine ent_eq_of_iff w _ _ fun a b => ?_
      simp only [Prod.mk.injEq, funext_iff, Subtype.forall, X']
      constructor
      · rintro ⟨h1, hR⟩
        exact ⟨fun l => h1 l.castSucc (Fin.castSucc_lt_last l).ne, hR⟩
      · rintro ⟨h1, hR⟩
        refine ⟨fun l hl => ?_, hR⟩
        exact Fin.lastCases (fun h => absurd rfl h) (fun l' _ => h1 l') l hl
    have hfull_eq :
        ent w (fun j => (fun l : Fin (m + 2) => X l j, R j)) =
        ent w (fun j => (fun l : Fin (m + 1) => X' l j, RY j)) := by
      refine ent_eq_of_iff w _ _ fun a b => ?_
      simp only [Prod.mk.injEq, funext_iff, RY, X', Y]
      constructor
      · rintro ⟨h1, hR⟩
        exact ⟨fun l => h1 l.castSucc, hR, h1 (Fin.last (m + 1))⟩
      · rintro ⟨h1, hR, hY⟩
        exact ⟨fun l => Fin.lastCases hY h1 l, hR⟩
    have hsub := ent_submodular hw (fun j => fun l : Fin (m + 1) => X' l j) Y R
    have hsub_lhs :
        ent w (fun j => ((fun l : Fin (m + 1) => X' l j, Y j), R j)) =
        ent w (fun j => (fun l : Fin (m + 1) => X' l j, RY j)) :=
      ent_eq_of_iff w _ _ fun a b => by simp [RY, Prod.ext_iff, and_assoc, and_comm, and_left_comm]
    have hsub_rhs2 : ent w (fun j => (Y j, R j)) = ent w RY :=
      ent_eq_of_iff w _ _ fun a b => by simp [RY, Prod.ext_iff, and_comm]
    rw [hsub_lhs, hsub_rhs2] at hsub
    simp_rw [hterm_cast, hterm_last]
    rw [hfull_eq]
    have hsum_shift :
        ∑ i : Fin (m + 1),
          (ent w (fun j => (fun l : {l : Fin (m + 1) // l ≠ i} => X' l.1 j, RY j)) - ent w R) =
        (∑ i : Fin (m + 1),
          (ent w (fun j => (fun l : {l : Fin (m + 1) // l ≠ i} => X' l.1 j, RY j)) - ent w RY)) +
        ((m + 1 : ℕ) : ℝ) * (ent w RY - ent w R) := by
      have : ∀ i : Fin (m + 1),
          ent w (fun j => (fun l : {l : Fin (m + 1) // l ≠ i} => X' l.1 j, RY j)) - ent w R =
          (ent w (fun j => (fun l : {l : Fin (m + 1) // l ≠ i} => X' l.1 j, RY j)) - ent w RY) +
          (ent w RY - ent w R) := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_shift]
    push_cast at ih ⊢
    linarith

private lemma eigenspaces_indep {k : ℕ} (T : ℝ →ₗ[ℚ] ℝ) (μ : Fin k → ℚ)
    (hμ : Function.Injective μ) :
    ∀ (S : Finset (Fin k)) (u : Fin k → ℝ),
      (∀ i ∈ S, T (u i) = μ i • u i) →
      (∑ i ∈ S, u i = 0) →
      ∀ i ∈ S, u i = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ hi; exact False.elim (Finset.notMem_empty _ hi)
  | @insert a s ha ih =>
    intro u heig hsum
    have hsum_ins : u a + ∑ i ∈ s, u i = 0 := by rwa [Finset.sum_insert ha] at hsum
    have hTsum : T (u a + ∑ i ∈ s, u i) = 0 := by rw [hsum_ins, map_zero]
    rw [map_add, map_sum] at hTsum
    have hTsum' : μ a • u a + ∑ i ∈ s, μ i • u i = 0 := by
      rw [← heig a (Finset.mem_insert_self a s)]
      have hcongr : ∑ i ∈ s, μ i • u i = ∑ i ∈ s, T (u i) :=
        Finset.sum_congr rfl fun i hi => (heig i (Finset.mem_insert_of_mem hi)).symm
      rw [hcongr]
      exact hTsum
    have hdiff : ∑ i ∈ s, (μ i - μ a) • u i = 0 := by
      have h1 : μ a • (u a + ∑ i ∈ s, u i) = 0 := by rw [hsum_ins, smul_zero]
      rw [smul_add, Finset.smul_sum] at h1
      have h2 : (μ a • u a + ∑ i ∈ s, μ i • u i) - (μ a • u a + ∑ i ∈ s, μ a • u i) = 0 := by
        rw [hTsum', h1, sub_self]
      have h3 : ∑ i ∈ s, (μ i - μ a) • u i =
          (μ a • u a + ∑ i ∈ s, μ i • u i) - (μ a • u a + ∑ i ∈ s, μ a • u i) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_smul]
      rw [h3, h2]
    have hs_zero : ∀ i ∈ s, (μ i - μ a) • u i = 0 := by
      refine ih (fun i => (μ i - μ a) • u i) (fun i hi => ?_) hdiff
      rw [map_smul, heig i (Finset.mem_insert_of_mem hi), smul_comm]
    have hu_s : ∀ i ∈ s, u i = 0 := by
      intro i hi
      have hne : μ i - μ a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (hμ heq ▸ hi))
      rcases smul_eq_zero.mp (hs_zero i hi) with h0 | hu0
      · exact absurd h0 hne
      · exact hu0
    have hua : u a = 0 := by
      have hsz : ∑ i ∈ s, u i = 0 := Finset.sum_eq_zero hu_s
      rw [hsz, add_zero] at hsum_ins
      exact hsum_ins
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hua
    · exact hu_s i his

end OMA_ArithKakeya_R2_H1

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2.H1 := by
  classical
  open OMA_ArithKakeya_R2_H1 in
  intro n k hk r hr_inj hr_ne w x y hw hsum1 T
  let D : Fin n → ℝ := fun j => x j - y j
  let Z : Fin n → ℝ := fun j => y j - T (D j)
  let S : Fin k → Fin n → ℝ := fun i j => x j + (r i : ℝ) * y j
  let f : Fin k → (ℝ →ₗ[ℚ] ℝ) := fun i => LinearMap.id + ((1 + r i : ℚ) • T)
  have hS_decomp : ∀ i j, S i j = f i (D j) + (1 + (r i : ℝ)) * Z j := by
    intro i j
    simp only [S, f, D, Z, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      Rat.smul_def]
    push_cast
    ring
  let K : Fin k → Submodule ℚ ℝ := fun i => LinearMap.ker (f i)
  have hK_eig : ∀ i : Fin k, ∀ u ∈ K i, T u = (-(1 + r i)⁻¹ : ℚ) • u := by
    intro i u hu
    have hf0 : u + (1 + r i : ℚ) • T u = 0 := hu
    have h1r : (1 + r i : ℚ) ≠ 0 := by
      intro h0
      apply hr_ne i
      linarith
    have h2 : (1 + r i : ℚ) • T u = -u := eq_neg_of_add_eq_zero_right hf0
    have h3 := congrArg (fun v : ℝ => (1 + r i : ℚ)⁻¹ • v) h2
    simpa [smul_smul, inv_mul_cancel₀ h1r, neg_smul] using h3
  have hμ_inj : Function.Injective (fun i : Fin k => (-(1 + r i)⁻¹ : ℚ)) := by
    intro i j heq
    have h1 : (1 + r i : ℚ)⁻¹ = (1 + r j : ℚ)⁻¹ := neg_inj.mp heq
    have h2 : 1 + r i = 1 + r j := inv_inj.mp h1
    exact hr_inj (by linarith)
  let M : Submodule ℚ ℝ := ⨆ i : Fin k, K i
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl M
  have hdecomp : ∀ v : ℝ, ∃ (w_v : ℝ) (u_v : Fin k → ℝ),
      w_v ∈ W ∧ (∀ i, u_v i ∈ K i) ∧ v = w_v + ∑ i : Fin k, u_v i := by
    intro v
    have htop : v ∈ M ⊔ W := by rw [hW_compl.sup_eq_top]; trivial
    obtain ⟨m, hm, wv, hwv, hmv⟩ := Submodule.mem_sup.mp htop
    let S : Submodule ℚ ℝ :=
      { carrier := {x : ℝ | ∃ u : Fin k → ℝ, (∀ i, u i ∈ K i) ∧ ∑ i, u i = x}
        add_mem' := by
          rintro _ _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, rfl⟩
          exact ⟨fun i => u1 i + u2 i, fun i => (K i).add_mem (hu1 i) (hu2 i),
            by rw [Finset.sum_add_distrib]⟩
        zero_mem' := ⟨fun _ => 0, fun i => (K i).zero_mem, by simp⟩
        smul_mem' := by
          rintro c _ ⟨u, hu, rfl⟩
          exact ⟨fun i => c • u i, fun i => (K i).smul_mem c (hu i), by rw [Finset.smul_sum]⟩ }
    have hMS : M ≤ S := iSup_le fun i x hx =>
      ⟨fun j => if j = i then x else 0,
        fun j => by
          dsimp only
          split_ifs with h
          · subst h; exact hx
          · exact (K j).zero_mem,
        by dsimp only; simp⟩
    obtain ⟨u_v, hu_mem, hu_sum⟩ := hMS hm
    exact ⟨wv, u_v, hwv, hu_mem, by rw [← hmv, ← hu_sum, add_comm]⟩
  choose w_of u_of hw_mem hu_mem hv_eq using hdecomp
  have huniq : ∀ (w1 : ℝ) (u1 : Fin k → ℝ), w1 ∈ W → (∀ i, u1 i ∈ K i) →
      w1 + ∑ i : Fin k, u1 i = 0 → w1 = 0 ∧ ∀ i, u1 i = 0 := by
    intro w1 u1 hw1 hu1 hsum0
    have hsumM : ∑ i : Fin k, u1 i ∈ M := Submodule.sum_mem_iSup hu1
    have hw1_in_M : w1 ∈ M := by
      have : w1 = -(∑ i : Fin k, u1 i) := eq_neg_of_add_eq_zero_left hsum0
      rw [this]
      exact M.neg_mem hsumM
    have hw1_zero : w1 = 0 := by
      have hmem : w1 ∈ M ⊓ W := ⟨hw1_in_M, hw1⟩
      rw [hW_compl.inf_eq_bot] at hmem
      exact hmem
    rw [hw1_zero, zero_add] at hsum0
    have hu_zero : ∀ i, u1 i = 0 := fun i =>
      eigenspaces_indep T (fun l => (-(1 + r l)⁻¹ : ℚ)) hμ_inj Finset.univ u1
        (fun l _ => hK_eig l (u1 l) (hu1 l)) hsum0 i (Finset.mem_univ i)
    exact ⟨hw1_zero, hu_zero⟩
  have hfi_iff : ∀ (i : Fin k) (a b : Fin n),
      f i (D a) = f i (D b) ↔
        (w_of (D a) = w_of (D b) ∧ ∀ l : {l : Fin k // l ≠ i}, u_of (D a) l.1 = u_of (D b) l.1) := by
    intro i a b
    constructor
    · intro hfeq
      have hker : D a - D b ∈ K i := by
        change f i (D a - D b) = 0
        rw [map_sub, hfeq, sub_self]
      let udiff : Fin k → ℝ := fun l =>
        if l = i then u_of (D a) i - u_of (D b) i - (D a - D b)
        else u_of (D a) l - u_of (D b) l
      have hudiff_mem : ∀ l, udiff l ∈ K l := by
        intro l
        dsimp only [udiff]
        split_ifs with hli
        · subst hli
          exact (K l).sub_mem ((K l).sub_mem (hu_mem (D a) l) (hu_mem (D b) l)) hker
        · exact (K l).sub_mem (hu_mem (D a) l) (hu_mem (D b) l)
      have hsum_udiff : (w_of (D a) - w_of (D b)) + ∑ l : Fin k, udiff l = 0 := by
        have h1 : ∑ l : Fin k, udiff l = (∑ l : Fin k, (u_of (D a) l - u_of (D b) l)) - (D a - D b) := by
          have hs1 := Finset.add_sum_erase Finset.univ udiff (Finset.mem_univ i)
          have hs2 := Finset.add_sum_erase Finset.univ (fun l => u_of (D a) l - u_of (D b) l) (Finset.mem_univ i)
          have hcongr : ∑ l ∈ Finset.univ.erase i, udiff l =
              ∑ l ∈ Finset.univ.erase i, (u_of (D a) l - u_of (D b) l) :=
            Finset.sum_congr rfl fun l hl => by
              have hne : l ≠ i := (Finset.mem_erase.mp hl).1
              simp [udiff, hne]
          rw [← hs1, ← hs2, hcongr]
          simp [udiff]
          ring
        rw [h1, Finset.sum_sub_distrib]
        have ha := hv_eq (D a)
        have hb := hv_eq (D b)
        linarith
      have ⟨hw0, hu0⟩ := huniq (w_of (D a) - w_of (D b)) udiff
        (W.sub_mem (hw_mem (D a)) (hw_mem (D b))) hudiff_mem hsum_udiff
      refine ⟨sub_eq_zero.mp hw0, fun ⟨l, hli⟩ => ?_⟩
      have hl0 := hu0 l
      simp only [udiff, hli, ↓reduceIte] at hl0
      exact sub_eq_zero.mp hl0
    · rintro ⟨hw_eq, hu_eq⟩
      have hdiff : D a - D b = u_of (D a) i - u_of (D b) i := by
        have ha := hv_eq (D a)
        have hb := hv_eq (D b)
        have hsum_diff : (∑ l : Fin k, u_of (D a) l) - (∑ l : Fin k, u_of (D b) l) =
            u_of (D a) i - u_of (D b) i := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · intro l _ hne
            exact sub_eq_zero.mpr (hu_eq ⟨l, hne⟩)
          · intro h; exact absurd (Finset.mem_univ i) h
        linarith
      have hker : D a - D b ∈ K i := by
        rw [hdiff]
        exact (K i).sub_mem (hu_mem (D a) i) (hu_mem (D b) i)
      have hf0 : f i (D a - D b) = 0 := hker
      rw [map_sub] at hf0
      exact sub_eq_zero.mp hf0
  let R : Fin n → ℝ × ℝ := fun j => (w_of (D j), Z j)
  let X : Fin k → Fin n → ℝ := fun l j => u_of (D j) l
  have hhan := han_cond hw k hk X R
  have hDZ_eq : ent w (fun j => (fun l : Fin k => X l j, R j)) = ent w (fun j => (D j, Z j)) := by
    refine ent_eq_of_iff w _ _ fun a b => ?_
    simp only [Prod.mk.injEq, funext_iff, R, X]
    constructor
    · rintro ⟨hu, hw_eq, hZ⟩
      refine ⟨?_, hZ⟩
      rw [hv_eq (D a), hv_eq (D b), hw_eq]
      congr 1
      exact Finset.sum_congr rfl fun l _ => hu l
    · rintro ⟨hD, hZ⟩
      rw [hD]
      exact ⟨fun _ => rfl, rfl, hZ⟩
  have hterm_eq : ∀ i : Fin k,
      ent w (fun j => (fun l : {l : Fin k // l ≠ i} => X l.1 j, R j)) =
      ent w (fun j => (S i j, Z j)) := by
    intro i
    refine ent_eq_of_iff w _ _ fun a b => ?_
    simp only [Prod.mk.injEq, funext_iff, Subtype.forall, R, X]
    constructor
    · rintro ⟨hu, hw_eq, hZ⟩
      have hfeq : f i (D a) = f i (D b) :=
        (hfi_iff i a b).mpr ⟨hw_eq, fun ⟨l, hli⟩ => hu l hli⟩
      refine ⟨?_, hZ⟩
      rw [hS_decomp i a, hS_decomp i b, hfeq, hZ]
    · rintro ⟨hS, hZ⟩
      have hfeq : f i (D a) = f i (D b) := by
        have ha := hS_decomp i a
        have hb := hS_decomp i b
        rw [hZ] at ha
        linarith
      obtain ⟨hw_eq, hu⟩ := (hfi_iff i a b).mp hfeq
      exact ⟨fun l hli => hu ⟨l, hli⟩, hw_eq, hZ⟩
  rw [hDZ_eq] at hhan
  simp_rw [hterm_eq] at hhan
  have hR_ge_Z : ent w Z ≤ ent w R := by
    have h1 : ent w R = ent w (fun j => (Z j, w_of (D j))) :=
      ent_eq_of_iff w _ _ fun a b => by simp [R, Prod.ext_iff, and_comm]
    rw [h1]
    exact ent_le_ent_pair hw Z (fun j => w_of (D j))
  have hDZ_ge_D : ent w D ≤ ent w (fun j => (D j, Z j)) := ent_le_ent_pair hw D Z
  have hSZ_le : ∀ i : Fin k, ent w (fun j => (S i j, Z j)) ≤ ent w (S i) + ent w Z :=
    fun i => ent_subadd hw hsum1 (S i) Z
  have hsum_SZ : ∑ i : Fin k, (ent w (fun j => (S i j, Z j)) - ent w R) =
      (∑ i : Fin k, ent w (fun j => (S i j, Z j))) - (k : ℝ) * ent w R := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_SZ] at hhan
  have hsum_bound : ∑ i : Fin k, ent w (fun j => (S i j, Z j)) ≤
      (∑ i : Fin k, ent w (S i)) + (k : ℝ) * ent w Z := by
    calc ∑ i : Fin k, ent w (fun j => (S i j, Z j))
        ≤ ∑ i : Fin k, (ent w (S i) + ent w Z) := Finset.sum_le_sum fun i _ => hSZ_le i
      _ = (∑ i : Fin k, ent w (S i)) + (k : ℝ) * ent w Z := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hfinal : ((k : ℝ) - 1) * (ent w D - ent w Z) ≤ ∑ i : Fin k, ent w (S i) := by
    have h1 : ((k : ℝ) - 1) * ent w D ≤ ((k : ℝ) - 1) * ent w (fun j => (D j, Z j)) :=
      mul_le_mul_of_nonneg_left hDZ_ge_D hk1_nn
    linarith
  have ent_eq_entropy : ∀ (g : Fin n → ℝ), ent w g = entropy w g := fun g => by
    unfold ent entropy
    convert rfl
  simpa only [ent_eq_entropy, D, Z, S] using hfinal
